//! A client of the PCG's results that follows which lifetime projections hold
//! contents: the predicates that an encoding into Viper would hold.
//!
//! It has three parts:
//!
//! - [`transfer`] maps each action of the PCG to the transfers of contents
//!   it would make (renames, and moves from some nodes to others), given the
//!   graph before the action. It records nothing about which nodes hold
//!   contents.
//! - [`encoder`] keeps what an encoder needs to know (which nodes hold
//!   contents, and which passed them on in the current phase) and turns the
//!   transfers into operations on predicates: a transfer is made only from
//!   nodes that hold contents. These two parts are what an encoder needs.
//! - [`oracle`] checks the operations: it executes them as Viper would,
//!   reporting the predicates given up but not held, and compares the
//!   predicates held with the leaves of the PCG's graph ([`graph`]) after
//!   every phase and on every edge of the control-flow graph.
//!
//! Only the lifetime projections that carry a mutable loan hold contents:
//! a shared reference's predicate is `true`, and what a raw pointer points to
//! has none.
//!
//! The leaves of a graph are the tracked lifetime projections that appear in
//! an edge, that are not future nodes and not nodes of the caller, whose base
//! is not a place without a value, that are not a current projection that is
//! only the source of future edges (it stands for the value its place gets
//! next), and that no edge into a non-future node blocks. An `outlives` edge
//! into untracked projections (a shared reborrow) does not block.
//!
//! Each phase starts from the PCG's graph before it, which then changes only
//! by the phase's actions. A block starts with the full nodes of the edges
//! into it if they agree, and with the leaves of its graph otherwise.
//!
//! The check is enabled in `pcg_bin` with `PCG_HOLDERS_REPLAY=<file>`; it
//! appends one JSON line per function to the file.

mod encoder;
mod graph;
mod oracle;
mod transfer;

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

use crate::{PcgOutput, pcg::EvalStmtPhase, rustc_interface::middle::mir::BasicBlock};

use encoder::Encoder;
use graph::{Edge, Graph, strip_loop_labels, without_value};
use oracle::{Holders, Oracle};

/// Follows the actions of the PCG of a function and checks the holders of
/// contents against the leaves of the graph; see the module documentation.
pub fn replay<'tcx>(output: &mut PcgOutput<'_, 'tcx>) -> Value {
    let ctxt = output.ctxt();
    let body = ctxt.body();
    let function = ctxt.body_def_path_str();
    let mut oracle = Oracle::new(ctxt);
    // The holders on each edge of the control-flow graph, after the edge's
    // actions.
    let mut on_edge: BTreeMap<(BasicBlock, BasicBlock), Holders<'_>> = BTreeMap::new();
    let rpo = body.basic_blocks.reverse_postorder().to_vec();
    let loop_heads = rpo
        .iter()
        .copied()
        .filter(|b| output.analysis().loop_analysis().loop_head_of(*b).is_some())
        .collect::<BTreeSet<_>>();
    // The places without a value on entry to each block, for the comparison
    // on the edges into it.
    let mut entry_without_value = BTreeMap::new();
    for block in &rpo {
        if let Ok(Some(pcg_block)) = output.get_all_for_bb(*block)
            && let Some(first) = pcg_block.statements.first()
        {
            entry_without_value.insert(*block, without_value(&first.entry_state));
        }
    }
    for block in rpo {
        let Ok(Some(pcg_block)) = output.get_all_for_bb(block) else {
            continue;
        };
        let Some(first) = pcg_block.statements.first() else {
            continue;
        };
        let entry = Graph::of_state(&first.entry_state, ctxt);
        let preds = &body.basic_blocks.predecessors()[block];
        let incoming = preds
            .iter()
            .map(|p| on_edge.get(&(*p, block)))
            .collect::<Vec<_>>();
        let mut holders = match incoming.first() {
            Some(Some(first))
                if incoming
                    .iter()
                    .all(|h| h.is_some_and(|h| h.full == first.full)) =>
            {
                Holders {
                    full: first.full.clone(),
                    lost: first.lost.clone(),
                    ..Holders::default()
                }
            }
            _ => Holders {
                full: entry.leaves(&|n| oracle.tracking.is_tracked(n)),
                ..Holders::default()
            },
        };
        // The nodes that gave to a future node on some path into the block.
        holders.gave_to_future = incoming
            .iter()
            .flatten()
            .flat_map(|h| h.gave_to_future.iter().copied())
            .collect();
        // The encoder starts each block with the predicates the check holds.
        let mut encoder = Encoder::new(holders.full.clone());
        for (index, stmt) in pcg_block.statements.iter().enumerate() {
            oracle.set_stmt(body, block, index);
            for phase in EvalStmtPhase::phases() {
                oracle.report.phases += 1;
                encoder.start_phase();
                holders.filled_now.clear();
                // Each phase starts from the PCG's state before it; within
                // the phase, the graph changes only by the phase's actions.
                let mut graph = Graph::of_state(
                    match phase.prev() {
                        None => &stmt.entry_state,
                        Some(prev) => &stmt.states[prev],
                    },
                    ctxt,
                );
                let start_leaves = graph.leaves(&|n| oracle.tracking.is_tracked(n));
                for action in stmt.actions(phase).iter() {
                    oracle.trace(action);
                    let step = transfer::step(&mut graph, &oracle.tracking, action);
                    let ops = encoder.encode(&step.transfers, |n| oracle.tracking.is_tracked(n));
                    oracle.execute(&mut holders, &step, &ops);
                }
                let actual = Graph::of_state(&stmt.states[phase], ctxt);
                oracle.compare(
                    &mut holders,
                    &actual,
                    Some(&start_leaves),
                    &phase.to_string(),
                );
                // After a mismatch, the check resynchronises; so does the
                // encoder, so that one mismatch does not cause later ones.
                encoder.full.clone_from(&holders.full);
            }
        }
        let Some(last) = pcg_block.statements.last() else {
            continue;
        };
        let end = Graph::of_state(&last.states[EvalStmtPhase::last()], ctxt);
        let path_conditions = last.states[EvalStmtPhase::last()]
            .borrow_pcg()
            .validity_conditions;
        for succ in &pcg_block.terminator.succs {
            let mut holders = holders.clone();
            let mut encoder = Encoder::new(holders.full.clone());
            holders.filled_now.clear();
            let mut graph = end.clone();
            oracle.at = format!("{block:?} -> {:?}", succ.block());
            for action in succ.actions().iter() {
                oracle.trace(action);
                let step = transfer::step(&mut graph, &oracle.tracking, action);
                let ops = encoder.encode(&step.transfers, |n| oracle.tracking.is_tracked(n));
                oracle.execute(&mut holders, &step, &ops);
            }
            let mut actual = Graph::on_cfg_edge(
                succ.entry_graph(),
                entry_without_value
                    .get(&succ.block())
                    .cloned()
                    .unwrap_or_default(),
                path_conditions,
                block,
                succ.block(),
                ctxt,
            );
            // On an edge entering a loop head from outside the loop, a node
            // labelled before the join or at the loop head stands for its
            // place's value in the same state as the current node: the value
            // at the loop head, when the loop is entered.
            if loop_heads.contains(&succ.block()) && !ctxt.is_back_edge(block, succ.block()) {
                let strip = |n| strip_loop_labels(n, succ.block(), ctxt);
                for set in [
                    &mut holders.full,
                    &mut holders.gave_to_future,
                    &mut holders.lost,
                ] {
                    *set = set.iter().map(|n| strip(*n)).collect();
                }
                actual.edges = actual
                    .edges
                    .iter()
                    .map(|e| Edge {
                        class: e.class,
                        sources: e.sources.iter().map(|n| strip(*n)).collect(),
                        targets: e.targets.iter().map(|n| strip(*n)).collect(),
                    })
                    .collect();
            }
            oracle.report.edges_checked += 1;
            if oracle.compare(&mut holders, &actual, None, "edge") {
                oracle.report.edges_matched += 1;
            }
            on_edge.insert((block, succ.block()), holders);
        }
    }
    oracle.report_json(function)
}
