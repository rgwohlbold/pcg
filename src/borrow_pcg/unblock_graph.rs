//! Data structures and algorithms related to [`UnblockGraph`].
use std::marker::PhantomData;

use crate::pcg::PcgNode;

use crate::{
    borrow_pcg::{
        borrow_pcg_expansion::internal::BorrowPcgExpansionData,
        region_projection::{LocalLifetimeProjection, PlaceOrConst},
    },
    utils::place::maybe_remote::MaybeRemotePlace,
};

use crate::{
    borrow_pcg::{
        borrow_pcg_edge::{BorrowPcgEdge, BorrowPcgEdgeRef},
        borrow_pcg_expansion::BorrowPcgExpansion,
        edge::{
            aggregate::AggregateEdge,
            borrow_flow::{BorrowFlowEdge, BorrowFlowEdgeKind, private::FutureEdgeKind},
            kind::BorrowPcgEdgeKind,
        },
    },
    error::PcgInternalError,
    utils::{HasBorrowCheckerCtxt, data_structures::HashSet},
};

use super::borrow_pcg_edge::{BlockedNode, BorrowPcgEdgeLike};
use crate::{
    borrow_pcg::{edge_data::EdgeData, graph::BorrowsGraph, state::BorrowsState},
    utils::CompilerCtxt,
};

type UnblockEdge<'tcx> = BorrowPcgEdge<'tcx>;

/// A subgraph of the Borrow PCG including the edges that should be removed
/// in order to unblock a given node.
#[derive(Clone, Debug)]
pub struct UnblockGraph<'tcx, Edge = UnblockEdge<'tcx>> {
    edges: HashSet<Edge>,
    _marker: PhantomData<&'tcx ()>,
}

/// An action of unblocking nodes in the Borrow PCG.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BorrowPcgUnblockAction<'tcx, Edge = BorrowPcgEdge<'tcx>> {
    /// Removes the edge from the graph.
    RemoveEdge(Edge),
    /// Adds the edge: the aggregate edge that puts a lifetime projection back
    /// together from the nodes of its expansion once the expansion is
    /// removed, as collapsing an owned place does.
    AddEdge(Edge, PhantomData<&'tcx ()>),
    /// Folds part lifetime projections into a base/target lifetime projection.
    FoldLifetimeProjection(Edge),
    /// Unfolds a base/target lifetime projection into its part lifetime
    /// projections.
    UnfoldLifetimeProjection(Edge),
}

impl<Edge> BorrowPcgUnblockAction<'_, Edge> {
    pub fn new(edge: Edge) -> Self {
        Self::RemoveEdge(edge)
    }

    /// The edge the action removes, adds, folds, or unfolds.
    pub fn edge(&self) -> &Edge {
        match self {
            Self::RemoveEdge(edge)
            | Self::AddEdge(edge, _)
            | Self::FoldLifetimeProjection(edge)
            | Self::UnfoldLifetimeProjection(edge) => edge,
        }
    }
}

impl<'tcx> UnblockGraph<'tcx> {
    /// Returns an ordered list of actions to unblock the edges in the graph.
    /// This is essentially a topological sort of the edges.
    pub fn actions<'a, Ctxt: HasBorrowCheckerCtxt<'a, 'tcx>>(
        self,
        ctxt: Ctxt,
    ) -> Result<Vec<BorrowPcgUnblockAction<'tcx>>, PcgInternalError>
    where
        'tcx: 'a,
        UnblockEdge<'tcx>: EdgeData<'tcx, Ctxt>,
    {
        let all_edges = self.edges.clone();
        let mut edges = self.edges;
        let mut actions = vec![];
        let mut expanded_again = HashSet::default();
        let mut given_back = HashSet::default();

        while !edges.is_empty() {
            let mut to_keep = edges.clone();

            let should_kill_edge = |edge: &UnblockEdge<'tcx>| {
                edge.blocked_by_nodes(ctxt)
                    .all(|node| edges.iter().all(|e| !e.blocks_node(node.into(), ctxt)))
                    && !edges
                        .iter()
                        .any(|place_expansion| Self::put_back_first(place_expansion, edge))
            };
            // An aggregate edge first, so that the borrows its target holds
            // are redirected before they are removed (see `redirect_held`).
            let mut leaves = edges
                .iter()
                .filter(|edge| should_kill_edge(edge))
                .cloned()
                .collect::<Vec<_>>();
            leaves.sort_by_key(|edge| !matches!(edge.kind(), BorrowPcgEdgeKind::Aggregate(_)));
            let mut redirected = HashSet::default();
            for edge in &leaves {
                if redirected.contains(edge) {
                    continue;
                }
                Self::redirect_held(edge, &mut to_keep, &mut redirected, ctxt)?;
                // An earlier version gets its permissions back by the
                // aggregate edge of `reassembly`.
                let mut fold_on_remove = false;
                let mut unfold_on_remove = false;
                match edge.kind() {
                    BorrowPcgEdgeKind::BorrowPcgExpansion(
                        BorrowPcgExpansion::LifetimeProjection(expansion),
                    ) => {
                        if expansion.base.label().is_none() {
                            fold_on_remove = true;
                        }
                    }
                    BorrowPcgEdgeKind::Aggregate(aggregate) => {
                        let target = aggregate.target();
                        // An operand that the removal of an aggregate edge just
                        // gave its contents back has them, although its place
                        // is labelled, e.g. a value moved into the result.
                        if (target.label().is_none() && target.base().is_current())
                            || given_back.contains(&target)
                        {
                            unfold_on_remove = true;
                            given_back.extend(aggregate.sources().iter().filter_map(|source| {
                                Some(source.with_base(source.base().as_local_place()?))
                            }));
                        }
                    }
                    _ => {}
                }
                // A borrow whose reference is stored in a part of a place is
                // given back by the reference, once the place's projection is
                // expanded down to it (see `expansions_to_stored_reference`).
                let (expansions, removed) = match edge.kind() {
                    BorrowPcgEdgeKind::Borrow(borrow) => {
                        let (expansions, borrow) = BorrowsGraph::expansions_to_stored_reference(
                            borrow,
                            edge.conditions(),
                            ctxt.bc_ctxt(),
                        )
                        .map_err(|err| PcgInternalError::new(format!("{err:?}")))?;
                        (
                            expansions,
                            BorrowPcgEdge::new(borrow.into(), edge.conditions().clone()),
                        )
                    }
                    _ => (vec![], edge.clone()),
                };
                for expansion in &expansions {
                    actions.push(BorrowPcgUnblockAction::AddEdge(
                        expansion.clone(),
                        PhantomData,
                    ));
                    actions.push(BorrowPcgUnblockAction::UnfoldLifetimeProjection(
                        expansion.clone(),
                    ));
                }
                if fold_on_remove {
                    actions.push(BorrowPcgUnblockAction::FoldLifetimeProjection(
                        removed.clone(),
                    ));
                } else if unfold_on_remove {
                    actions.push(BorrowPcgUnblockAction::UnfoldLifetimeProjection(
                        removed.clone(),
                    ));
                }
                actions.push(BorrowPcgUnblockAction::new(removed));
                actions.extend(
                    expansions
                        .into_iter()
                        .rev()
                        .map(BorrowPcgUnblockAction::new),
                );
                for added in Self::reassembly(edge)
                    .into_iter()
                    .chain(Self::reexpansion(edge, &edges, &mut expanded_again))
                    .chain(Self::lender_again(edge))
                    .chain(Self::borrower_again(edge))
                    .chain(
                        Self::earlier_version(edge, &all_edges)
                            .into_iter()
                            .flatten(),
                    )
                {
                    actions.push(BorrowPcgUnblockAction::AddEdge(added.clone(), PhantomData));
                    match added.kind() {
                        BorrowPcgEdgeKind::BorrowPcgExpansion(
                            BorrowPcgExpansion::LifetimeProjection(exp),
                        ) if !exp.base.is_future() => {
                            actions.push(BorrowPcgUnblockAction::UnfoldLifetimeProjection(added));
                        }
                        BorrowPcgEdgeKind::Aggregate(agg) if !agg.target().is_future() => {
                            actions.push(BorrowPcgUnblockAction::FoldLifetimeProjection(added));
                        }
                        _ => {}
                    }
                }
                to_keep.remove(edge);
            }
            if to_keep.len() >= edges.len() {
                return Err(PcgInternalError::new(format!(
                    "Didn't remove any leaves {edges:#?}"
                )));
            }
            edges = to_keep;
        }
        Ok(actions)
    }

    /// Whether `place_expansion`, an expansion of a place, must be removed
    /// before `edge`, an expansion of a lifetime projection of the same place:
    /// putting the projection back together reads the place's own predicates,
    /// e.g. a `&mut`'s for the lifetimes in its referent, which putting the
    /// place back together gives back.
    fn put_back_first(place_expansion: &UnblockEdge<'tcx>, edge: &UnblockEdge<'tcx>) -> bool {
        let BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) = edge.kind() else {
            return false;
        };
        let PcgNode::LifetimeProjection(projection) = expansion.base() else {
            return false;
        };
        let place = match place_expansion.kind() {
            BorrowPcgEdgeKind::Deref(deref) => deref.blocked_place(),
            BorrowPcgEdgeKind::BorrowPcgExpansion(place_expansion) => {
                match place_expansion.base() {
                    PcgNode::Place(place) => place,
                    PcgNode::LifetimeProjection(_) => return false,
                }
            }
            _ => return false,
        };
        projection.base().place() == place.place()
    }

    /// When `edge` is an aggregate edge, moves the borrows its target holds to
    /// the operands they came from, as the body's cleanup does.
    fn redirect_held<'a>(
        edge: &UnblockEdge<'tcx>,
        to_keep: &mut HashSet<UnblockEdge<'tcx>>,
        redirected: &mut HashSet<UnblockEdge<'tcx>>,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> Result<(), PcgInternalError>
    where
        'tcx: 'a,
    {
        let BorrowPcgEdgeKind::Aggregate(aggregate) = edge.kind() else {
            return Ok(());
        };
        let held = to_keep
            .iter()
            .filter_map(|held| {
                let BorrowPcgEdgeKind::Borrow(borrow) = held.kind() else {
                    return None;
                };
                match aggregate.redirected_held_borrow(borrow, ctxt) {
                    Ok(Some(borrow)) => Some(Ok((
                        held.clone(),
                        BorrowPcgEdge::new(borrow.into(), held.conditions().clone()),
                    ))),
                    Ok(None) => None,
                    Err(err) => Some(Err(PcgInternalError::new(format!("{err:?}")))),
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        for (held, borrow) in held {
            to_keep.remove(&held);
            to_keep.insert(borrow);
            redirected.insert(held);
        }
        Ok(())
    }

    /// For the removal of an expansion of an earlier version of a lifetime
    /// projection into the lifetime projections of all parts of its place,
    /// the aggregate edge from those into the expanded one. Removing the
    /// expansion of the latest version puts it back together already. An
    /// expansion into some of the parts (e.g. an element of an array) is left
    /// out: the rest of the place is in none of them.
    pub(crate) fn reassembly(edge: &UnblockEdge<'tcx>) -> Option<UnblockEdge<'tcx>> {
        let BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
            expansion,
        )) = edge.kind()
        else {
            return None;
        };
        expansion.base.label()?;
        if expansion.guide.is_some_and(|guide| guide.is_partial()) {
            return None;
        }
        let sources = expansion
            .expansion
            .iter()
            .map(|node| ((*node).into(), None))
            .collect();
        Some(BorrowPcgEdge::new(
            AggregateEdge::new(sources, None, expansion.base).into(),
            edge.conditions().clone(),
        ))
    }
}

impl<'tcx> UnblockGraph<'tcx> {
    /// For the removal of an edge from the referent of a reborrowed place into
    /// the reborrow of the same lifetime, e.g. `(*x)|'a -> y|'a` for
    /// `y = &mut *x`, the edge from the reborrow into the referent that stands
    /// for the referent getting back what the reborrow holds, as a borrow's
    /// future edge does once the lender becomes current.
    pub(crate) fn lender_again(edge: &UnblockEdge<'tcx>) -> Option<UnblockEdge<'tcx>> {
        let BorrowPcgEdgeKind::BorrowFlow(flow) = edge.kind() else {
            return None;
        };
        if !matches!(
            flow.kind(),
            BorrowFlowEdgeKind::BorrowOutlives {
                regions_equal: true
            }
        ) {
            return None;
        }
        let PlaceOrConst::Place(MaybeRemotePlace::Local(lender)) = flow.long().base() else {
            return None;
        };
        Some(BorrowPcgEdge::new(
            BorrowFlowEdge::new(
                flow.short().into(),
                flow.long().with_base(lender),
                BorrowFlowEdgeKind::Future(FutureEdgeKind::FromBorrow),
            )
            .into(),
            edge.conditions().clone(),
        ))
    }

    /// For the removal of a borrow's future edge into a lender that is no
    /// longer a future node, e.g. `r|'a -> (*x)|'a` once `r = &mut *x` has
    /// expired, the edge that gives the borrower back what the lender took.
    fn borrower_again(edge: &UnblockEdge<'tcx>) -> Option<UnblockEdge<'tcx>> {
        let BorrowPcgEdgeKind::BorrowFlow(flow) = edge.kind() else {
            return None;
        };
        if !flow.kind().is_future_from_borrow() || flow.short().is_future() {
            return None;
        }
        let PlaceOrConst::Place(MaybeRemotePlace::Local(borrower)) = flow.long().base() else {
            return None;
        };
        Some(BorrowPcgEdge::new(
            BorrowFlowEdge::new(
                flow.short().into(),
                flow.long().with_base(borrower),
                BorrowFlowEdgeKind::BorrowOutlives {
                    regions_equal: true,
                },
            )
            .into(),
            edge.conditions().clone(),
        ))
    }

    /// For the removal of an edge from an earlier version of a lifetime
    /// projection into a later one, which holds the same contents once it has
    /// become current, the edges that give them to the earlier version again:
    /// the expansion of the later version into the parts of its expansion in
    /// `edges`, and the aggregate edge from those parts into the earlier one.
    fn earlier_version(
        edge: &UnblockEdge<'tcx>,
        edges: &HashSet<UnblockEdge<'tcx>>,
    ) -> Option<[UnblockEdge<'tcx>; 2]> {
        let BorrowPcgEdgeKind::BorrowFlow(flow) = edge.kind() else {
            return None;
        };
        if !flow.kind().is_future_to_self() || flow.short().is_future() {
            return None;
        }
        let PlaceOrConst::Place(MaybeRemotePlace::Local(earlier)) = flow.long().base() else {
            return None;
        };
        let earlier = flow.long().with_base(earlier);
        let later = flow.short();
        let parts = edges.iter().find_map(|edge| match edge.kind() {
            BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
                expansion,
            )) if expansion.base == later
                && !expansion.guide.is_some_and(|guide| guide.is_partial()) =>
            {
                Some(expansion.expansion.clone())
            }
            _ => None,
        })?;
        let expansion = BorrowPcgExpansion::LifetimeProjection(BorrowPcgExpansionData {
            base: later,
            expansion: parts.clone(),
            guide: None,
        });
        let sources = parts.iter().map(|node| ((*node).into(), None)).collect();
        Some([
            BorrowPcgEdge::new(expansion.into(), edge.conditions().clone()),
            BorrowPcgEdge::new(
                AggregateEdge::new(sources, None, earlier).into(),
                edge.conditions().clone(),
            ),
        ])
    }

    /// For the removal of an edge from a part of a place's lifetime projection
    /// into the projection once it has become current, which stands for the
    /// projection being put back together from its parts, the expansion of
    /// the projection into the parts of all such edges in `edges`. It is added
    /// once per projection, recorded in `expanded_again`.
    fn reexpansion(
        edge: &UnblockEdge<'tcx>,
        edges: &HashSet<UnblockEdge<'tcx>>,
        expanded_again: &mut HashSet<LocalLifetimeProjection<'tcx>>,
    ) -> Option<UnblockEdge<'tcx>> {
        let from_part = |edge: &UnblockEdge<'tcx>| match edge.kind() {
            BorrowPcgEdgeKind::BorrowFlow(flow)
                if flow.kind().is_future_from_expansion() && !flow.short().is_future() =>
            {
                let PlaceOrConst::Place(MaybeRemotePlace::Local(part)) = flow.long().base() else {
                    return None;
                };
                Some((flow.short(), flow.long().with_base(part)))
            }
            _ => None,
        };
        let (projection, _) = from_part(edge)?;
        if !expanded_again.insert(projection) {
            return None;
        }
        let parts = edges
            .iter()
            .filter_map(from_part)
            .filter(|(target, _)| *target == projection)
            .map(|(_, part)| part)
            .collect();
        Some(BorrowPcgEdge::new(
            BorrowPcgExpansion::LifetimeProjection(BorrowPcgExpansionData {
                base: projection,
                expansion: parts,
                guide: None,
            })
            .into(),
            edge.conditions().clone(),
        ))
    }
}

impl<'tcx> UnblockGraph<'tcx> {
    pub(crate) fn new() -> Self {
        Self {
            edges: HashSet::default(),
            _marker: PhantomData,
        }
    }

    pub fn for_node(
        node: impl Into<BlockedNode<'tcx>>,
        state: &BorrowsState<'_, 'tcx>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Self {
        Self::for_nodes(vec![node], state, ctxt)
    }

    pub fn for_nodes(
        nodes: impl IntoIterator<Item = impl Into<BlockedNode<'tcx>>>,
        state: &BorrowsState<'_, 'tcx>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Self {
        let mut ug = Self::new();
        for node in nodes {
            ug.unblock_node(node.into(), state, ctxt);
        }
        ug
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.edges.is_empty()
    }

    pub(crate) fn edges(&self) -> impl Iterator<Item = &UnblockEdge<'tcx>> {
        self.edges.iter()
    }

    fn add_dependency(&mut self, unblock_edge: UnblockEdge<'tcx>) -> bool {
        self.edges.insert(unblock_edge)
    }

    pub(crate) fn kill_edge<
        'a,
        Edge: BorrowPcgEdgeLike<'tcx> + EdgeData<'tcx, Ctxt>,
        Ctxt: Copy + HasBorrowCheckerCtxt<'a, 'tcx>,
    >(
        &mut self,
        edge: &Edge,
        borrows: &BorrowsState<'a, 'tcx>,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        if self.add_dependency(edge.clone().to_owned_edge()) {
            for blocking_node in edge.blocked_by_nodes(ctxt) {
                self.unblock_node(blocking_node.into(), borrows, ctxt.bc_ctxt());
            }
        }
    }

    #[tracing::instrument(skip(self, borrows, ctxt))]
    pub(crate) fn unblock_node<'a: 'slf, 'slf, Ctxt: Copy + HasBorrowCheckerCtxt<'a, 'tcx>>(
        &'slf mut self,
        node: BlockedNode<'tcx>,
        borrows: &'slf BorrowsState<'a, 'tcx>,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
        BorrowPcgEdgeRef<'tcx, 'slf>: EdgeData<'tcx, Ctxt>,
    {
        for edge in borrows.edges_blocking(node, ctxt.bc_ctxt()) {
            self.kill_edge(&edge, borrows, ctxt);
        }
    }
}
