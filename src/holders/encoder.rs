//! The state an encoder keeps to turn the transfers of the PCG's actions
//! into operations on predicates: which nodes hold contents, and which passed
//! them on earlier in the current phase.
//!
//! A transfer is made only from the nodes that hold contents:
//!
//! - If some of its sources hold contents, they pass them to its targets.
//! - A transfer from outside the tracked graph (no sources) gives its
//!   targets contents from there (a place, the caller, a constant).
//! - The PCG splits one transfer into several actions, e.g. one edge for
//!   each lifetime projection a reborrow flows into, or one removal for each
//!   edge of a reborrow that ends. A transfer whose sources passed their
//!   contents on earlier in the phase continues that transfer: its targets
//!   get what the earlier one moved.
//! - Otherwise the sources hold nothing, and nothing is moved: e.g. the
//!   removal of an edge whose targets gave their contents to a lender that
//!   became current earlier.

use std::collections::{HashMap, HashSet};

use super::{
    graph::Node,
    transfer::{Transfer, Why},
};

/// Where the contents of a move's targets come from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Source<'tcx> {
    /// From the move's sources, which give them up.
    Moved,
    /// From outside the tracked graph.
    Outside,
    /// From a transfer earlier in the phase, which this one continues: the
    /// nodes that transfer gave to.
    Split(Vec<Node<'tcx>>),
}

/// An operation on predicates.
#[derive(Clone, Debug)]
pub(crate) enum Op<'tcx> {
    /// The predicate of `from` is now that of `to`.
    Rename { from: Node<'tcx>, to: Node<'tcx> },
    /// The predicates of `from` are given up, and `to` get theirs from
    /// `source`.
    Move {
        from: Vec<Node<'tcx>>,
        to: Vec<Node<'tcx>>,
        source: Source<'tcx>,
        why: Why,
    },
}

#[derive(Clone, Default)]
pub(crate) struct Encoder<'tcx> {
    /// The nodes that hold contents.
    pub(crate) full: HashSet<Node<'tcx>>,
    /// The nodes that passed their contents on earlier in the current phase,
    /// and to which nodes.
    gave_now: HashMap<Node<'tcx>, Vec<Node<'tcx>>>,
}

impl<'tcx> Encoder<'tcx> {
    pub(crate) fn new(full: HashSet<Node<'tcx>>) -> Self {
        Encoder {
            full,
            gave_now: HashMap::new(),
        }
    }

    pub(crate) fn start_phase(&mut self) {
        self.gave_now.clear();
    }

    /// The operations that make the transfers of one action.
    pub(crate) fn encode(
        &mut self,
        transfers: &[Transfer<'tcx>],
        tracked: impl Fn(Node<'tcx>) -> bool,
    ) -> Vec<Op<'tcx>> {
        let mut ops = Vec::new();
        // The renames of an action happen at once.
        let renames = transfers
            .iter()
            .filter_map(|t| match t {
                Transfer::Rename { from, to } => Some((*from, *to)),
                Transfer::Move { .. } => None,
            })
            .collect::<Vec<_>>();
        let renamed = renames
            .iter()
            .filter(|(from, _)| self.full.remove(from))
            .map(|(_, to)| *to)
            .collect::<Vec<_>>();
        self.full.extend(renamed);
        let renamed = renames
            .iter()
            .filter_map(|(from, to)| self.gave_now.remove(from).map(|gave| (*to, gave)))
            .collect::<Vec<_>>();
        self.gave_now.extend(renamed);
        ops.extend(
            renames
                .into_iter()
                .map(|(from, to)| Op::Rename { from, to }),
        );
        for t in transfers {
            let Transfer::Move { from, to, why } = t else {
                continue;
            };
            let from = from
                .iter()
                .copied()
                .filter(|f| tracked(*f))
                .collect::<Vec<_>>();
            let held = from
                .iter()
                .copied()
                .filter(|f| self.full.contains(f))
                .collect::<Vec<_>>();
            let source = if !held.is_empty() {
                Source::Moved
            } else if from.is_empty() {
                Source::Outside
            } else if from.iter().any(|f| self.gave_now.contains_key(f)) {
                Source::Split(
                    from.iter()
                        .filter_map(|f| self.gave_now.get(f))
                        .flatten()
                        .copied()
                        .collect(),
                )
            } else {
                continue;
            };
            for f in &held {
                self.full.remove(f);
                self.gave_now
                    .entry(*f)
                    .or_default()
                    .extend(to.iter().copied());
            }
            self.full.extend(to.iter().copied());
            ops.push(Op::Move {
                from: held,
                to: to.clone(),
                source,
                why: *why,
            });
        }
        ops
    }
}
