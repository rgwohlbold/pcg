//! A check of the encoder's operations: it executes them the way Viper
//! would, on a set of *full* nodes (the predicates held), and compares that
//! set with the leaves of the PCG's graph, after every phase and on every
//! edge of the control-flow graph.
//!
//! - Giving up a predicate that is not held is a *permission error*: Viper
//!   would fail to exhale it.
//! - Getting a predicate that is already held is a *duplicate*.
//! - A leaf that is not full is *missing* (nothing gave it contents: a
//!   predicate the encoder would lack) and a full node that is not a leaf is
//!   *extra* (it holds contents, but is blocked: a predicate that is lost).
//!   Each phase with a missing or an extra node is a *mismatch*.

use std::collections::{BTreeSet, HashMap, HashSet};

use serde_json::{Value, json};

use crate::{
    action::PcgAction,
    rustc_interface::middle::mir::{self, BasicBlock},
    utils::{CompilerCtxt, display::DisplayWithCtxt},
};

use super::{
    encoder::{Op, Source},
    graph::{Graph, Node, Tracking, is_future, is_labelled},
    transfer::{Step, Why},
};

/// The predicates held, as far as the check knows.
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
    /// The nodes given a predicate in the current phase, with the number of
    /// the action that first did.
    pub(crate) filled_now: HashMap<Node<'tcx>, usize>,
    /// The number of actions executed.
    pub(crate) action: usize,
}

/// What executing an operation found wrong.
pub(crate) struct Fault<'tcx> {
    pub(crate) kind: &'static str,
    /// For a split, the nodes the earlier transfer gave to.
    pub(crate) earlier: Vec<Node<'tcx>>,
    pub(crate) node: Node<'tcx>,
    pub(crate) why: Why,
}

impl<'tcx> Holders<'tcx> {
    /// Executes the operations of one action.
    pub(crate) fn execute(&mut self, ops: &[Op<'tcx>]) -> Vec<Fault<'tcx>> {
        let mut faults = Vec::new();
        self.action += 1;
        let renames = ops
            .iter()
            .filter_map(|op| match op {
                Op::Rename { from, to } => Some((*from, *to)),
                Op::Move { .. } => None,
            })
            .collect::<Vec<_>>();
        let renamed = renames
            .iter()
            .filter_map(|(from, to)| self.filled_now.remove(from).map(|a| (*to, a)))
            .collect::<Vec<_>>();
        self.filled_now.extend(renamed);
        for set in [&mut self.full, &mut self.gave_to_future, &mut self.lost] {
            let renamed = renames
                .iter()
                .filter(|(from, _)| set.remove(from))
                .map(|(_, to)| *to)
                .collect::<Vec<_>>();
            set.extend(renamed);
        }
        for op in ops {
            let Op::Move {
                from,
                to,
                source,
                why,
            } = op
            else {
                continue;
            };
            for f in from {
                if self.full.remove(f) {
                    if *why == Why::BecameCurrent {
                        self.gave_to_future.insert(*f);
                    }
                } else {
                    faults.push(Fault {
                        kind: "permission error",
                        earlier: Vec::new(),
                        node: *f,
                        why: *why,
                    });
                }
            }
            for t in to {
                let first_filled = self.filled_now.get(t).copied();
                self.filled_now.entry(*t).or_insert(self.action);
                let kind = match (self.full.insert(*t), first_filled) {
                    (false, None) => Some("duplicate"),
                    (false, Some(a)) if a == self.action => Some("fan-in, same action"),
                    (false, Some(_)) => Some("fan-in, later action"),
                    // The node was given away since it was filled: it left
                    // with only the parts it had then.
                    (true, Some(_)) => Some("refilled after use"),
                    (true, None) => None,
                };
                if let Some(kind) = kind {
                    faults.push(Fault {
                        kind,
                        earlier: Vec::new(),
                        node: *t,
                        why: *why,
                    });
                } else if let Source::Split(earlier) = source {
                    faults.push(Fault {
                        kind: "split",
                        earlier: earlier.clone(),
                        node: *t,
                        why: *why,
                    });
                }
            }
        }
        faults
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
    /// Permission errors, duplicates and continued split transfers.
    pub(crate) faults: Vec<Value>,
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

    /// Records a step's findings and executes the encoder's operations.
    pub(crate) fn execute(
        &mut self,
        holders: &mut Holders<'tcx>,
        step: &Step<'tcx>,
        ops: &[Op<'tcx>],
    ) {
        if let Some(edge) = &step.unknown_removal {
            self.report.unknown_removals.push(json!({
                "at": self.at,
                "stmt": self.stmt,
                "edge": edge.display(self.ctxt()),
            }));
        }
        let before = holders.full.clone();
        for fault in holders.execute(ops) {
            let entry = json!({
                "at": self.at,
                "stmt": self.stmt,
                "kind": fault.kind,
                "why": format!("{:?}", fault.why),
                "node": self.show(fault.node),
                "earlier": fault.earlier.iter().map(|n| self.show(*n)).collect::<Vec<_>>(),
            });
            self.report.faults.push(entry);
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
            "faults": r.faults,
        })
    }
}
