//! What each action of the PCG does to the contents (the predicates) of the
//! lifetime projections: a function from an action and the graph before it
//! to the transfers it makes. It keeps no record of which nodes hold
//! contents; an encoder would emit one Viper operation per transfer.
//!
//! The rules, by action:
//!
//! - **A rename** (labelling a place or a lifetime projection, unlabelling, a
//!   restore) gives a node another name: its contents follow it.
//! - **A future node becomes current** (a rename from a future node to a
//!   current one): it takes the contents of the sources of the `FromBorrow`
//!   and `FromExpansion` future edges into it. A source that is the future
//!   node of an earlier version of a place, which no restore makes current,
//!   passes on what flows into it: its own sources are taken from instead.
//!   Without such sources, it takes the contents of its earlier version (the
//!   source of a `ToFutureSelf` edge).
//! - **An added edge** (not a future edge) passes the contents of its sources
//!   on to its targets, or out of the tracked graph if no target is tracked
//!   (e.g. into a place). An `outlives` edge into untracked projections only
//!   (a shared reborrow) passes nothing: it freezes its sources.
//! - **A removed edge** (not a future edge, not the assignment of a
//!   constant) gives its targets' contents back to its sources, or the
//!   contents of the places it leads into. An `outlives` edge whose sources
//!   another edge still blocks gives nothing back: the other edge (e.g. a
//!   mutable borrow) returns the contents.
//! - **A node entering the graph** with no edge into it, unlabelled, not a
//!   future node and in an edge other than a future edge holds contents from
//!   outside (e.g. the result of a call that borrows from nothing).

use std::collections::{HashMap, HashSet};

use crate::{
    action::PcgAction,
    borrow_pcg::{action::BorrowPcgActionKind, edge_data::NodeReplacement},
};

use super::graph::{
    Edge, EdgeClass, FutureClass, Graph, Node, Tracking, has_labelled_base, is_future, is_labelled,
};

/// Why contents move.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Why {
    Added(EdgeClass),
    Removed(EdgeClass),
    BecameCurrent,
    Entered,
}

/// A transfer of contents.
#[derive(Clone, Debug)]
pub(crate) enum Transfer<'tcx> {
    /// `from` is now called `to`: the same contents under another name.
    Rename { from: Node<'tcx>, to: Node<'tcx> },
    /// The contents of `from` pass to `to`. An empty `from` gives contents
    /// from outside the tracked graph (a place, the caller, a constant); an
    /// empty `to` passes them out of it.
    Move {
        from: Vec<Node<'tcx>>,
        to: Vec<Node<'tcx>>,
        why: Why,
    },
}

/// The transfers of one action, and the graph after it.
pub(crate) struct Step<'tcx> {
    pub(crate) transfers: Vec<Transfer<'tcx>>,
    /// A removed edge that the graph does not have.
    pub(crate) unknown_removal: Option<Edge<'tcx>>,
}

/// Applies `action` to `graph` and returns the transfers it makes.
pub(crate) fn step<'tcx>(
    graph: &mut Graph<'tcx>,
    tracking: &Tracking<'_, 'tcx>,
    action: &PcgAction<'tcx>,
) -> Step<'tcx> {
    let mut step = Step {
        transfers: Vec::new(),
        unknown_removal: None,
    };
    // Owned actions do not change the borrow graph; the regain of a loaned
    // capability reports its renames in a label action after it.
    let PcgAction::Borrow(action) = action else {
        return step;
    };
    let before = graph.nodes();
    // Nodes that do not enter the graph from outside: the renamed nodes and
    // the sources of an added edge, which hold what they held before.
    let mut not_entering = HashSet::new();
    match &action.kind {
        BorrowPcgActionKind::LabelLifetimeProjection(label) => {
            step.transfers = renames(graph, tracking, label.renamed_nodes());
        }
        BorrowPcgActionKind::LabelPlace(label) => {
            step.transfers = renames(graph, tracking, label.renamed_nodes());
        }
        BorrowPcgActionKind::Restore(restore) => {
            step.transfers = renames(graph, tracking, restore.renamed_nodes());
        }
        BorrowPcgActionKind::Weaken(_) => {}
        BorrowPcgActionKind::AddEdge { edge } => {
            let edge = Edge::new(edge.kind(), tracking.ctxt);
            // A lifetime projection outside the graph holds its contents as
            // part of its place: an edge that brings it in as a source brings
            // them along.
            if !edge.class.is_future() {
                let entering = edge
                    .sources
                    .iter()
                    .copied()
                    .filter(|s| tracking.is_tracked(*s) && !is_future(*s) && !before.contains(s))
                    .collect::<Vec<_>>();
                if !entering.is_empty() {
                    step.transfers.push(Transfer::Move {
                        from: Vec::new(),
                        to: entering,
                        why: Why::Entered,
                    });
                }
            }
            not_entering.extend(edge.sources.iter().copied());
            graph.edges.insert(edge.clone());
            step.transfers.extend(added(&edge, tracking));
        }
        BorrowPcgActionKind::RemoveEdge(edge) => {
            let edge = Edge::new(edge.kind(), tracking.ctxt);
            if !graph.edges.remove(&edge) {
                step.unknown_removal = Some(edge.clone());
            }
            step.transfers.extend(removed(graph, &edge, tracking));
        }
    }
    for t in &step.transfers {
        if let Transfer::Rename { to, .. } = t {
            not_entering.insert(*to);
        }
    }
    for n in graph.nodes() {
        if !before.contains(&n)
            && !not_entering.contains(&n)
            && tracking.is_tracked(n)
            && !is_future(n)
            && !is_labelled(n)
            && !graph.has_incoming(n)
            && graph.in_non_future_edge(n)
        {
            step.transfers.push(Transfer::Move {
                from: Vec::new(),
                to: vec![n],
                why: Why::Entered,
            });
        }
    }
    // A lifetime projection of a reference that is dereferenced into a place
    // holds nothing: what it is given is in the dereferenced place.
    let dereferenced = graph.dereferenced_into_place();
    for t in &mut step.transfers {
        if let Transfer::Move { to, .. } = t {
            to.retain(|n| !dereferenced.contains(n));
        }
    }
    step
}

fn renames<'tcx>(
    graph: &mut Graph<'tcx>,
    tracking: &Tracking<'_, 'tcx>,
    renamed: &[NodeReplacement<'tcx>],
) -> Vec<Transfer<'tcx>> {
    let renames: HashMap<Node<'tcx>, Node<'tcx>> =
        renamed.iter().map(|r| (r.from(), r.to())).collect();
    if renames.is_empty() {
        return Vec::new();
    }
    let old = graph.clone();
    graph.rename(&renames);
    let becomes_current = |from: Node<'tcx>, to: Node<'tcx>| is_future(from) && !is_future(to);
    let mut transfers = renames
        .iter()
        .filter(|(from, to)| !becomes_current(**from, **to))
        .map(|(from, to)| Transfer::Rename {
            from: *from,
            to: *to,
        })
        .collect::<Vec<_>>();
    let from_borrow_or_expansion = |e: &Edge<'tcx>| {
        matches!(
            e.class,
            EdgeClass::Future(FutureClass::FromBorrow | FutureClass::FromExpansion)
        )
    };
    for (from, to) in &renames {
        if !becomes_current(*from, *to) || !tracking.is_tracked(*to) {
            continue;
        }
        let into_from = old
            .edges
            .iter()
            .filter(|e| e.targets.contains(from))
            .map(|e| e.renamed(&renames))
            .collect::<Vec<_>>();
        // The sources of the future edges into the node, through the future
        // nodes of earlier versions of places (transit).
        let mut givers = Vec::new();
        let mut visited = HashSet::new();
        let mut todo = into_from
            .iter()
            .filter(|e| from_borrow_or_expansion(e))
            .flat_map(|e| e.sources.iter().copied())
            .collect::<Vec<_>>();
        while let Some(g) = todo.pop() {
            if !visited.insert(g) {
                continue;
            }
            if is_future(g) && has_labelled_base(g) {
                todo.extend(
                    graph
                        .edges
                        .iter()
                        .filter(|e| from_borrow_or_expansion(e) && e.targets.contains(&g))
                        .flat_map(|e| e.sources.iter().copied()),
                );
            } else {
                givers.push(g);
            }
        }
        if givers.is_empty() {
            givers = into_from
                .iter()
                .filter(|e| e.class == EdgeClass::Future(FutureClass::ToFutureSelf))
                .flat_map(|e| e.sources.iter().copied())
                .collect();
        }
        if !givers.is_empty() {
            transfers.push(Transfer::Move {
                from: givers,
                to: vec![*to],
                why: Why::BecameCurrent,
            });
        }
    }
    transfers
}

fn added<'tcx>(edge: &Edge<'tcx>, tracking: &Tracking<'_, 'tcx>) -> Option<Transfer<'tcx>> {
    // A future edge records where contents will flow; adding one moves
    // nothing.
    if edge.class.is_future()
        || !edge.blocks()
        || edge.only_into_untracked(&|n| tracking.is_tracked(n))
    {
        return None;
    }
    let to = edge
        .targets
        .iter()
        .copied()
        .filter(|t| !is_future(*t) && tracking.is_tracked(*t))
        .collect::<Vec<_>>();
    let from = edge
        .sources
        .iter()
        .copied()
        .filter(|s| tracking.is_tracked(*s) && !is_future(*s) && !to.contains(s))
        .collect::<Vec<_>>();
    Some(Transfer::Move {
        from,
        to,
        why: Why::Added(edge.class),
    })
}

fn removed<'tcx>(
    graph: &Graph<'tcx>,
    edge: &Edge<'tcx>,
    tracking: &Tracking<'_, 'tcx>,
) -> Option<Transfer<'tcx>> {
    if edge.class.is_future() || edge.class == EdgeClass::Const || !edge.blocks() {
        return None;
    }
    if matches!(edge.class, EdgeClass::Outlives { equal: false }) {
        let blocked = graph.blocked();
        if edge.sources.iter().all(|s| blocked.contains(s)) {
            return None;
        }
    }
    let to = edge
        .sources
        .iter()
        .copied()
        .filter(|s| tracking.is_tracked(*s) && !is_future(*s))
        .collect::<Vec<_>>();
    let from = edge
        .targets
        .iter()
        .copied()
        .filter(|t| !is_future(*t) && tracking.is_tracked(*t))
        .collect::<Vec<_>>();
    Some(Transfer::Move {
        from,
        to,
        why: Why::Removed(edge.class),
    })
}
