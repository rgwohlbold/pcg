//! A check of the transfers: it applies them to a set of *full* nodes and
//! compares that set with the leaves of the PCG's graph, after every phase
//! and on every edge of the control-flow graph.
//!
//! A leaf that is not full is *missing* (nothing gave it contents: a
//! predicate an encoder would lack) and a full node that is not a leaf is
//! *extra* (it holds contents, but is blocked: a predicate that is lost).
//! Each phase with a missing or an extra node is a *mismatch*.

use std::collections::{BTreeSet, HashSet};

use serde_json::{Value, json};

use crate::{
    action::PcgAction,
    rustc_interface::middle::mir::{self, BasicBlock},
    utils::{CompilerCtxt, display::DisplayWithCtxt},
};

use super::{
    graph::{Graph, Node, Tracking, is_future, is_labelled},
    transfer::{Step, Transfer, Why},
};

/// What the check knows about the contents of the nodes.
#[derive(Clone, Default)]
pub(crate) struct Holders<'tcx> {
    pub(crate) full: HashSet<Node<'tcx>>,
    /// Nodes that gave their contents to a future node that became current
    /// and have been empty since: a call output that did stays a leaf of the
    /// call's edge, which the call's other outputs still need, but holds
    /// nothing.
    pub(crate) gave_to_future: HashSet<Node<'tcx>>,
    /// Full nodes that the graph's shape says are blocked, reported once.
    pub(crate) lost: HashSet<Node<'tcx>>,
    /// Nodes that passed their contents on earlier in the current phase.
    pub(crate) gave_now: HashSet<Node<'tcx>>,
}

/// A move that takes from nodes that hold nothing: an encoder would exhale
/// predicates it does not have.
pub(crate) struct EmptyMove<'tcx> {
    pub(crate) why: Why,
    /// Whether every empty source passed its contents on earlier in the
    /// phase (one transfer split into several actions).
    pub(crate) spent_in_phase: bool,
    pub(crate) empty: Vec<Node<'tcx>>,
    pub(crate) from: Vec<Node<'tcx>>,
}

impl<'tcx> Holders<'tcx> {
    /// Applies the transfers and returns the moves from nodes that hold
    /// nothing.
    pub(crate) fn apply(
        &mut self,
        transfers: &[Transfer<'tcx>],
        tracked: impl Fn(Node<'tcx>) -> bool,
    ) -> Vec<EmptyMove<'tcx>> {
        let mut empty_moves = Vec::new();
        // The renames of an action happen at once.
        let renames = transfers
            .iter()
            .filter_map(|t| match t {
                Transfer::Rename { from, to } => Some((*from, *to)),
                Transfer::Move { .. } => None,
            })
            .collect::<Vec<_>>();
        for set in [
            &mut self.full,
            &mut self.gave_to_future,
            &mut self.lost,
            &mut self.gave_now,
        ] {
            let renamed = renames
                .iter()
                .filter(|(from, _)| set.remove(from))
                .map(|(_, to)| *to)
                .collect::<Vec<_>>();
            set.extend(renamed);
        }
        for t in transfers {
            if let Transfer::Move { from, to, why } = t {
                let from_tracked = from
                    .iter()
                    .copied()
                    .filter(|f| tracked(*f))
                    .collect::<Vec<_>>();
                let empty = from_tracked
                    .iter()
                    .copied()
                    .filter(|f| !self.full.contains(f))
                    .collect::<Vec<_>>();
                if !empty.is_empty() {
                    empty_moves.push(EmptyMove {
                        why: *why,
                        spent_in_phase: empty.iter().all(|f| self.gave_now.contains(f)),
                        empty,
                        from: from_tracked,
                    });
                }
                for f in from {
                    if self.full.remove(f) {
                        self.gave_now.insert(*f);
                        if *why == Why::BecameCurrent {
                            self.gave_to_future.insert(*f);
                        }
                    }
                }
                self.full.extend(to.iter().copied());
            }
        }
        empty_moves
    }
}

/// Counters and findings of the check of one function.
#[derive(Default)]
pub(crate) struct Report {
    pub(crate) phases: usize,
    pub(crate) changed: usize,
    pub(crate) matched: usize,
    pub(crate) edges_checked: usize,
    pub(crate) edges_matched: usize,
    pub(crate) mismatches: Vec<Value>,
    /// Removals of edges that the graph does not have.
    pub(crate) unknown_removals: Vec<Value>,
    /// Moves that take from nodes that hold nothing.
    pub(crate) empty_moves: Vec<Value>,
}

pub(crate) struct Oracle<'a, 'tcx> {
    pub(crate) tracking: Tracking<'a, 'tcx>,
    pub(crate) report: Report,
    /// The location being checked, for the report.
    pub(crate) at: String,
    stmt: String,
    stmt_kind: String,
}

impl<'a, 'tcx> Oracle<'a, 'tcx> {
    pub(crate) fn new(ctxt: CompilerCtxt<'a, 'tcx>) -> Self {
        Oracle {
            tracking: Tracking::new(ctxt),
            report: Report::default(),
            at: String::new(),
            stmt: String::new(),
            stmt_kind: String::new(),
        }
    }

    fn ctxt(&self) -> CompilerCtxt<'a, 'tcx> {
        self.tracking.ctxt
    }

    fn show(&self, n: Node<'tcx>) -> String {
        n.display_string(self.ctxt())
    }

    pub(crate) fn trace(&self, action: &PcgAction<'tcx>) {
        tracing::debug!(
            target: "pcg::holders",
            "{} action: {}",
            self.at,
            action.debug_line(self.ctxt())
        );
    }

    /// Records a step's findings and applies its transfers.
    pub(crate) fn apply(&mut self, holders: &mut Holders<'tcx>, step: &Step<'tcx>) {
        if let Some(edge) = &step.unknown_removal {
            self.report.unknown_removals.push(json!({
                "at": self.at,
                "stmt": self.stmt,
                "edge": edge.display(self.ctxt()),
            }));
        }
        let before = holders.full.clone();
        let tracking = &self.tracking;
        let empty_moves = holders.apply(&step.transfers, |n| tracking.is_tracked(n));
        for m in empty_moves {
            let entry = json!({
                "at": self.at,
                "stmt": self.stmt,
                "why": format!("{:?}", m.why),
                "empty": m.empty.iter().map(|n| self.show(*n)).collect::<Vec<_>>(),
                "all_empty": m.empty.len() == m.from.len(),
                "spent_in_phase": m.spent_in_phase,
                "from": m.from.iter().map(|n| self.show(*n)).collect::<Vec<_>>(),
            });
            self.report.empty_moves.push(entry);
        }
        if tracing::enabled!(target: "pcg::holders", tracing::Level::DEBUG) {
            for n in holders.full.difference(&before) {
                tracing::debug!(target: "pcg::holders", "  +full {}", self.show(*n));
            }
            for n in before.difference(&holders.full) {
                tracing::debug!(target: "pcg::holders", "  -full {}", self.show(*n));
            }
        }
    }

    /// Compares the full nodes with the leaves of `actual` and resynchronises
    /// on a mismatch. Returns whether they matched.
    pub(crate) fn compare(
        &mut self,
        holders: &mut Holders<'tcx>,
        actual: &Graph<'tcx>,
        start_leaves: Option<&HashSet<Node<'tcx>>>,
        phase: &str,
    ) -> bool {
        // A place without a value holds nothing in its lifetime projections:
        // what they held left with the value (e.g. the result's, to the
        // caller at the return). An encoder drops them where the place loses
        // its value.
        holders.full.retain(|n| !actual.has_no_value(*n));
        let mut leaves = actual.leaves(&|n| self.tracking.is_tracked(n));
        // A call output that gave its contents back through a future edge
        // holds nothing.
        holders.gave_to_future.retain(|n| !holders.full.contains(n));
        let emptied_outputs = leaves
            .iter()
            .copied()
            .filter(|n| holders.gave_to_future.contains(n) && actual.is_call_output(*n))
            .collect::<Vec<_>>();
        for n in &emptied_outputs {
            leaves.remove(n);
        }
        let start_leaves = start_leaves.map(|start| {
            start
                .iter()
                .copied()
                .filter(|n| !emptied_outputs.contains(n))
                .collect::<HashSet<_>>()
        });
        let nodes = actual.nodes();
        // A lost predicate that is still blocked was reported already.
        holders
            .lost
            .retain(|n| holders.full.contains(n) && nodes.contains(n) && !leaves.contains(n));
        let in_graph = holders
            .full
            .iter()
            .copied()
            .filter(|n| nodes.contains(n) && !holders.lost.contains(n))
            .collect::<HashSet<_>>();
        let start_leaves = start_leaves.as_ref();
        if start_leaves.is_some_and(|s| *s == leaves) && in_graph == leaves {
            return true;
        }
        if start_leaves.is_some() {
            self.report.changed += 1;
        }
        let missing = leaves.difference(&in_graph).copied().collect::<Vec<_>>();
        let extra = in_graph.difference(&leaves).copied().collect::<Vec<_>>();
        if missing.is_empty() && extra.is_empty() {
            if start_leaves.is_some() {
                self.report.matched += 1;
            }
            return true;
        }
        let missing_tags = missing
            .iter()
            .map(|n| {
                let tag = self.tag_missing(actual, *n);
                let tag = if holders.gave_to_future.contains(n) {
                    format!("gave to future, {tag}")
                } else {
                    tag
                };
                (self.show(*n), tag)
            })
            .collect::<Vec<_>>();
        let extra_tags = extra
            .iter()
            .map(|n| (self.show(*n), self.tag_extra(actual, *n)))
            .collect::<Vec<_>>();
        let tags = |tags: &[(String, String)]| {
            tags.iter()
                .map(|(_, t)| t.as_str())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>()
                .join("; ")
        };
        let signature = format!(
            "{} {} | missing: {} | extra: {}",
            self.stmt_kind,
            phase,
            tags(&missing_tags),
            tags(&extra_tags),
        );
        if tracing::enabled!(target: "pcg::holders", tracing::Level::DEBUG) {
            for e in &actual.edges {
                tracing::debug!(target: "pcg::holders", "  mismatch graph: {}", e.display(self.ctxt()));
            }
            for n in &holders.full {
                tracing::debug!(target: "pcg::holders", "  mismatch full: {}", self.show(*n));
            }
        }
        let near = actual
            .edges
            .iter()
            .filter(|e| {
                e.nodes()
                    .any(|n| missing.contains(&n) || extra.contains(&n))
            })
            .map(|e| e.display(self.ctxt()))
            .collect::<Vec<_>>();
        self.report.mismatches.push(json!({
            "at": self.at,
            "phase": phase,
            "stmt": self.stmt,
            "signature": signature,
            "missing": missing_tags,
            "extra": extra_tags,
            "edges": near,
        }));
        // Resynchronise, so that one mismatch does not cause later ones: the
        // missing leaves are taken as full, and the lost predicates stay full
        // and are not reported again while they stay blocked.
        holders.full.extend(missing);
        holders.lost.extend(extra);
        false
    }

    fn tag_missing(&self, g: &Graph<'tcx>, n: Node<'tcx>) -> String {
        let ins = g
            .edges
            .iter()
            .filter(|e| e.targets.contains(&n))
            .map(|e| {
                let from_place = if e.sources.iter().any(|s| self.tracking.is_owned(*s)) {
                    "(from place)"
                } else {
                    ""
                };
                format!("{}{from_place}", e.class.name())
            })
            .collect::<BTreeSet<_>>();
        let outs = g
            .edges
            .iter()
            .filter(|e| e.sources.contains(&n) && !e.class.is_future())
            .map(|e| format!("{}->FUTURE", e.class.name()))
            .collect::<BTreeSet<_>>();
        let mut tag = String::new();
        if is_labelled(n) {
            tag.push_str("labelled ");
        }
        if !outs.is_empty() {
            tag.push_str(&format!(
                "out:{} ",
                outs.into_iter().collect::<Vec<_>>().join(",")
            ));
        }
        let ins = ins.into_iter().collect::<Vec<_>>();
        tag.push_str(&format!(
            "in:{}",
            if ins.is_empty() {
                "-".into()
            } else {
                ins.join(",")
            }
        ));
        tag
    }

    fn tag_extra(&self, g: &Graph<'tcx>, n: Node<'tcx>) -> String {
        let outs = g
            .edges
            .iter()
            .filter(|e| e.sources.contains(&n) && e.blocks())
            .map(|e| {
                let to_place = if e
                    .targets
                    .iter()
                    .any(|t| !is_future(*t) && self.tracking.is_owned(*t))
                {
                    "(to place)"
                } else {
                    ""
                };
                format!("{}{to_place}", e.class.name())
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        format!(
            "{}{}blocked by:{}",
            if is_labelled(n) { "labelled " } else { "" },
            if is_future(n) { "future " } else { "" },
            if outs.is_empty() {
                "-".into()
            } else {
                outs.join(",")
            }
        )
    }

    pub(crate) fn set_stmt(&mut self, body: &mir::Body<'tcx>, block: BasicBlock, index: usize) {
        let data = &body[block];
        if let Some(stmt) = data.statements.get(index) {
            self.stmt = format!("{stmt:?}");
            self.stmt_kind = match &stmt.kind {
                mir::StatementKind::Assign(box (place, rvalue)) => {
                    let rvalue_kind = match rvalue {
                        mir::Rvalue::Use(mir::Operand::Move(_), ..) => "Move",
                        mir::Rvalue::Use(mir::Operand::Copy(_), ..) => "Copy",
                        mir::Rvalue::Use(..) => "Const",
                        mir::Rvalue::Ref(_, kind, _) if kind.mutability().is_mut() => "RefMut",
                        mir::Rvalue::Ref(..) => "Ref",
                        mir::Rvalue::Aggregate(..) => "Aggregate",
                        mir::Rvalue::Cast(..) => "Cast",
                        mir::Rvalue::RawPtr(..) => "RawPtr",
                        mir::Rvalue::Discriminant(..) => "Discriminant",
                        _ => "Other",
                    };
                    let target = if place.is_indirect() { "(*_)" } else { "_" };
                    format!("{target} = {rvalue_kind}")
                }
                other => format!("{other:?}")
                    .split(['(', ' '])
                    .next()
                    .unwrap_or_default()
                    .to_owned(),
            };
        } else {
            let kind = &data.terminator().kind;
            self.stmt = format!("{kind:?}");
            self.stmt_kind = format!("TERM {}", kind.name());
        }
        self.at = format!("{block:?}[{index}]");
    }

    pub(crate) fn report_json(self, function: String) -> Value {
        let r = self.report;
        json!({
            "fn": function,
            "phases": r.phases,
            "changed": r.changed,
            "match": r.matched,
            "edges_checked": r.edges_checked,
            "edges_matched": r.edges_matched,
            "rule_p_failures": [],
            "mismatches": r.mismatches,
            "unknown_removals": r.unknown_removals,
            "empty_moves": r.empty_moves,
        })
    }
}
