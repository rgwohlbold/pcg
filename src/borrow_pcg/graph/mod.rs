//! Defines the Borrow PCG Graph
pub(crate) mod aliases;
pub(crate) mod frozen;
pub(crate) mod join;
pub(crate) mod loop_abstraction;
pub(crate) mod materialize;
mod mutate;

use std::{borrow::Cow, marker::PhantomData};

use crate::{
    borrow_pcg::{
        GeneralizedLifetime,
        edge_data::{LabelEdgeLifetimeProjections, LabelNodePredicate, NodeReplacement},
        has_pcs_elem::LabelLifetimeProjectionResult,
        region_projection::{LifetimeProjection, LifetimeProjectionLabel, LocalLifetimeProjection},
        validity_conditions::ValidityConditionOps,
    },
    coupling::PcgCoupledEdgeKind,
    error::{PcgError, PcgUnsupportedError},
    owned_pcg::ExpandedPlace,
    pcg::{PcgNode, PcgNodeLike, PcgNodeWithPlace},
    rustc_interface::{
        data_structures::fx::FxHashSet,
        middle::{mir, ty},
    },
    utils::{
        CompilerCtxt, DEBUG_BLOCK, DEBUG_IMGCAT, DebugCtxt, DebugImgcat, HasBorrowCheckerCtxt,
        HasCompilerCtxt, PcgNodeComponent, PcgPlace, Place, PlaceLike,
        data_structures::{HashMap, HashSet},
        display::{
            DebugLines, DisplayOutput, DisplayWithCompilerCtxt, DisplayWithCtxt, OutputMode,
        },
        maybe_old::MaybeLabelledPlace,
        validity::HasValidityCheck,
    },
};
use frozen::{CachedLeafEdges, FrozenGraphRef};
use itertools::Itertools;

use super::{
    borrow_pcg_edge::{BlockedNode, BorrowPcgEdge, BorrowPcgEdgeLike, BorrowPcgEdgeRef, LocalNode},
    edge::borrow::BorrowEdge,
    edge_data::EdgeData,
    validity_conditions::ValidityConditions,
};
use crate::borrow_pcg::{
    action::{BorrowPcgActionKind, PermissionSemantics},
    borrow_pcg_expansion::{BorrowPcgExpansion, internal::BorrowPcgExpansionData},
    edge::{
        abstraction::AbstractionEdge, borrow_flow::BorrowFlowEdgeKind, kind::BorrowPcgEdgeKind,
    },
};

use crate::{
    action::BorrowPcgAction,
    coupling::{MaybeCoupledEdgeKind, MaybeCoupledEdges, PcgCoupledEdges},
};

/// The Borrow PCG Graph.
#[derive(Clone, Debug)]
pub struct BorrowsGraph<'tcx, EdgeKind = BorrowPcgEdgeKind<'tcx>, VC = ValidityConditions> {
    pub(crate) edges: HashMap<EdgeKind, VC>,
    _marker: PhantomData<&'tcx ()>,
}

impl<EdgeKind, VC> Default for BorrowsGraph<'_, EdgeKind, VC> {
    fn default() -> Self {
        Self {
            edges: HashMap::default(),
            _marker: PhantomData,
        }
    }
}

impl<'a, 'tcx: 'a, Ctxt: HasBorrowCheckerCtxt<'a, 'tcx> + DebugCtxt> DebugLines<Ctxt>
    for BorrowsGraph<'tcx>
{
    fn debug_lines(&self, ctxt: Ctxt) -> Vec<Cow<'static, str>> {
        self.edges()
            .map(|edge| edge.test_string(ctxt))
            .sorted()
            .collect()
    }
}

impl<'a, 'tcx: 'a, Ctxt: Copy + DebugCtxt + HasBorrowCheckerCtxt<'a, 'tcx>> HasValidityCheck<Ctxt>
    for BorrowsGraph<'tcx>
where
    BorrowPcgEdgeKind<'tcx>: EdgeData<'tcx, Ctxt, Place<'tcx>> + DisplayWithCtxt<Ctxt>,
{
    fn check_validity(&self, ctxt: Ctxt) -> Result<(), String> {
        let nodes = self.nodes(ctxt);
        for node in &nodes {
            if let Some(PcgNode::LifetimeProjection(rp)) = node.try_to_local_node(ctxt)
                && rp.is_future()
                && rp.base.as_current_place().is_some()
            {
                let current_rp = rp.with_label(None, ctxt);
                // Only a node of the graph can have edges, which saves
                // scanning all edges for each future node.
                if !nodes.contains(&PcgNode::LifetimeProjection(current_rp.rebase())) {
                    continue;
                }
                let conflicting_edges =
                    self.edges_blocking(PcgNode::LifetimeProjection(current_rp.rebase()), ctxt)
                        .chain(self.edges_blocked_by(
                            PcgNode::LifetimeProjection(current_rp.rebase()),
                            ctxt,
                        ))
                        .collect::<HashSet<_>>();
                if !conflicting_edges.is_empty() {
                    return Err(format!(
                        "Placeholder region projection {} has edges blocking or blocked by its current version {}:\n\t{}",
                        rp.display_string(ctxt),
                        current_rp.display_string(ctxt),
                        conflicting_edges
                            .iter()
                            .map(|e| e.display_string(ctxt))
                            .join("\n\t")
                    ));
                }
            }
        }
        for edge in self.edges() {
            if let BorrowPcgEdgeKind::BorrowPcgExpansion(e) = edge.kind()
                && let Some(place) = e.base().as_current_place()
                && place.projects_shared_ref(ctxt)
            {
                edge.check_validity(ctxt)?;
            }
        }
        Ok(())
    }
}

impl<Kind: Eq + std::hash::Hash + PartialEq, VC: Eq> Eq for BorrowsGraph<'_, Kind, VC> {}

impl<Kind: Eq + std::hash::Hash + PartialEq, VC: PartialEq> PartialEq
    for BorrowsGraph<'_, Kind, VC>
{
    fn eq(&self, other: &Self) -> bool {
        self.edges == other.edges
    }
}

pub(crate) fn borrows_imgcat_debug(
    block: mir::BasicBlock,
    debug_imgcat: Option<DebugImgcat>,
) -> bool {
    if let Some(debug_block) = *DEBUG_BLOCK
        && debug_block != block
    {
        return false;
    }
    if let Some(debug_imgcat) = debug_imgcat {
        DEBUG_IMGCAT.contains(&debug_imgcat)
    } else {
        !DEBUG_IMGCAT.is_empty()
    }
}

impl<'tcx, EdgeKind, VC> BorrowsGraph<'tcx, EdgeKind, VC> {
    pub(crate) fn nodes<Ctxt: Copy + DebugCtxt, P: PcgPlace<'tcx, Ctxt>>(
        &self,
        ctxt: Ctxt,
    ) -> FxHashSet<PcgNodeWithPlace<'tcx, P>>
    where
        EdgeKind: std::hash::Hash + Eq + EdgeData<'tcx, Ctxt, P>,
    {
        self.edges()
            .flat_map(|edge| {
                edge.kind
                    .blocked_nodes(ctxt)
                    .chain(edge.kind.blocked_by_nodes(ctxt).map(Into::into))
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    pub(crate) fn edges_blocking<'slf, Ctxt: Copy + DebugCtxt, P: PcgNodeComponent>(
        &'slf self,
        node: BlockedNode<'tcx, P>,
        ctxt: Ctxt,
    ) -> impl Iterator<Item = BorrowPcgEdgeRef<'tcx, 'slf, EdgeKind, VC>>
    where
        EdgeKind: EdgeData<'tcx, Ctxt, P> + std::hash::Hash + Eq,
    {
        self.edges()
            .filter(move |edge| edge.kind.blocks_node(node, ctxt))
    }
}

impl<'tcx, P: PcgNodeComponent, VC> BorrowsGraph<'tcx, BorrowPcgEdgeKind<'tcx, P>, VC> {
    pub(crate) fn abstraction_edge_kinds<'slf>(
        &'slf self,
    ) -> impl Iterator<Item = &'slf AbstractionEdge<'tcx, P>> + 'slf {
        self.edges().filter_map(|edge| match edge.kind {
            BorrowPcgEdgeKind::Abstraction(abstraction) => Some(abstraction),
            _ => None,
        })
    }

    /// Returns true iff `edge` connects two nodes within an abstraction edge
    fn is_encapsulated_by_abstraction<Ctxt: Copy + DebugCtxt, Edge: EdgeData<'tcx, Ctxt, P>>(
        &self,
        edge: &Edge,
        ctxt: Ctxt,
    ) -> bool
    where
        P: PcgPlace<'tcx, Ctxt>,
        BorrowPcgEdgeKind<'tcx, P>: EdgeData<'tcx, Ctxt, P>,
        AbstractionEdge<'tcx, P>: EdgeData<'tcx, Ctxt, P>,
    {
        'outer: for abstraction in self.abstraction_edge_kinds() {
            for blocked in edge.blocked_nodes(ctxt) {
                if !abstraction.blocks_node(blocked, ctxt) {
                    continue 'outer;
                }
            }
            for blocked_by in edge.blocked_by_nodes(ctxt) {
                if !abstraction.is_blocked_by(blocked_by, ctxt) {
                    continue 'outer;
                }
            }
            return true;
        }
        false
    }

    pub(crate) fn places<Ctxt: Copy + DebugCtxt>(&self, ctxt: Ctxt) -> HashSet<P>
    where
        BorrowPcgEdgeKind<'tcx, P>: EdgeData<'tcx, Ctxt, P>,
        P: PcgPlace<'tcx, Ctxt>,
    {
        self.nodes(ctxt)
            .into_iter()
            .filter_map(|node| match node {
                PcgNode::Place(place) => place.as_current_place(),
                _ => None,
            })
            .collect()
    }

    pub(crate) fn contains_borrow_pcg_expansion<Ctxt: Copy + DebugCtxt>(
        &self,
        expanded_place: &ExpandedPlace<'tcx, P>,
        ctxt: Ctxt,
    ) -> Result<bool, PcgUnsupportedError>
    where
        P: PlaceLike<'tcx, Ctxt>,
        BorrowPcgEdgeKind<'tcx, P>: EdgeData<'tcx, Ctxt, P>,
    {
        let expanded_places = expanded_place.expansion_places(ctxt)?;
        let nodes = self.nodes(ctxt);
        Ok(expanded_places
            .into_iter()
            .all(|place| nodes.contains(&place.to_pcg_node(ctxt))))
    }

    pub fn edges_blocked_by<'graph, Ctxt: Copy + DebugCtxt>(
        &'graph self,
        node: LocalNode<'tcx, P>,
        ctxt: Ctxt,
    ) -> impl Iterator<Item = BorrowPcgEdgeRef<'tcx, 'graph, BorrowPcgEdgeKind<'tcx, P>, VC>>
    where
        BorrowPcgEdgeKind<'tcx, P>: EdgeData<'tcx, Ctxt, P>,
    {
        self.edges()
            .filter(move |edge| edge.kind.blocked_by_nodes(ctxt).contains(&node))
    }
}

impl<'tcx> BorrowsGraph<'tcx> {
    /// The replacements that keep each mutable borrow blocked by the lifetime
    /// projection that holds its reference when `action` splits a lifetime
    /// projection into those of the parts of its place, or joins them into it
    /// again: the addition of a lifetime projection's expansion, and the
    /// removal of the expansion of a current one that returns the parts'
    /// contents to it. The replacements are applied before the action.
    pub(crate) fn held_borrow_moves(
        &self,
        action: &BorrowPcgActionKind<'tcx>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Vec<BorrowPcgAction<'tcx>> {
        match action {
            BorrowPcgActionKind::AddEdge { edge } => {
                let BorrowPcgEdgeKind::BorrowPcgExpansion(
                    expansion @ BorrowPcgExpansion::LifetimeProjection(_),
                ) = edge.kind()
                else {
                    return vec![];
                };
                // The part that a held borrow's reference is in holds it.
                // The expansion of a snapshot is added before the base's
                // current projection is labelled as that snapshot, so the
                // borrows the current projection holds move too.
                let parts = expansion.expansion();
                let mut bases = vec![expansion.base()];
                if let PcgNode::LifetimeProjection(base) = expansion.base()
                    && let Some(LifetimeProjectionLabel::Location(_)) = base.label()
                    && !self.contains(base, ctxt)
                {
                    bases.push(PcgNode::LifetimeProjection(base.with_label(None, ctxt)));
                }
                self.held_borrow_moves_from(
                    &bases,
                    |borrow| {
                        parts.iter().find_map(|part| match part {
                            PcgNode::LifetimeProjection(part)
                                if part
                                    .base()
                                    .place()
                                    .is_prefix_of(borrow.assigned_ref().place()) =>
                            {
                                Some((part.base(), part.label()))
                            }
                            _ => None,
                        })
                    },
                    ctxt,
                )
            }
            BorrowPcgActionKind::RemoveEdge {
                edge,
                semantics: PermissionSemantics::Return,
            } => {
                let BorrowPcgEdgeKind::BorrowPcgExpansion(
                    expansion @ BorrowPcgExpansion::LifetimeProjection(projection_expansion),
                ) = edge.kind()
                else {
                    return vec![];
                };
                let base = projection_expansion.base;
                if base.label().is_some() {
                    return vec![];
                }
                self.held_borrow_moves_from(
                    &expansion.expansion(),
                    |_| Some((base.base(), None)),
                    ctxt,
                )
            }
            _ => vec![],
        }
    }

    /// Whether removing the edge of an `expansion` gives its base the contents
    /// of the parts back. An earlier version of a lifetime projection gets them
    /// only if it has not been superseded by a future version becoming current
    /// and its contents are to go back to a call or a loop (see
    /// `holds_output_of_abstraction`).
    pub(crate) fn removal_returns_to_base(
        &self,
        expansion: &BorrowPcgEdgeKind<'tcx>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> bool {
        match expansion {
            BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(data)) => {
                data.base.label().is_none()
                    || (!data.superseded && self.holds_output_of_abstraction(data.base, ctxt))
            }
            _ => true,
        }
    }

    /// Whether `node` holds contents that a call, a loop, or the caller
    /// (`InitialBorrows`) put into it or into a node that it was moved or
    /// expanded from. Such contents go back to that abstraction when its edge
    /// is removed (or at return). An edge from an earlier version of `node`'s
    /// place is not followed, since the contents may have changed in between.
    fn holds_output_of_abstraction(
        &self,
        node: LocalLifetimeProjection<'tcx>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> bool {
        let mut seen = HashSet::default();
        let mut todo = vec![PcgNode::LifetimeProjection(node)];
        while let Some(node) = todo.pop() {
            if !seen.insert(node) {
                continue;
            }
            for edge in self.edges_blocked_by(node, ctxt) {
                match edge.kind() {
                    BorrowPcgEdgeKind::Abstraction(_) | BorrowPcgEdgeKind::Coupled(_) => {
                        return true;
                    }
                    BorrowPcgEdgeKind::BorrowFlow(flow)
                        if matches!(flow.kind(), BorrowFlowEdgeKind::InitialBorrows) =>
                    {
                        return true;
                    }
                    BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) => {
                        todo.push(expansion.base());
                    }
                    BorrowPcgEdgeKind::BorrowFlow(flow)
                        if matches!(flow.kind(), BorrowFlowEdgeKind::Assignment(_)) =>
                    {
                        todo.extend(
                            edge.blocked_nodes(ctxt)
                                .filter_map(|source| source.try_to_local_node(ctxt)),
                        );
                    }
                    _ => {}
                }
            }
        }
        false
    }

    /// For a mutable borrow whose reference is stored in a part of the place
    /// whose lifetime projection blocks it, e.g. in `p.left` with the borrow
    /// blocked by `p↓'a`: the expansions of that projection down to the
    /// reference's, one level each, and the borrow once they are added, then
    /// blocked by the reference's projection (as `held_borrow_moves` moves
    /// it). No expansions for any other borrow.
    pub(crate) fn expansions_to_stored_reference(
        borrow: &BorrowEdge<'tcx>,
        conditions: &ValidityConditions,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Result<(Vec<BorrowPcgEdge<'tcx>>, BorrowEdge<'tcx>), PcgError> {
        let mut borrow = borrow.clone();
        let mut expansions = vec![];
        while borrow.is_mut()
            && let Some(holder) = borrow.holder()
        {
            let reference = borrow.assigned_ref().place();
            let place = holder.place();
            if place.projection.len() >= reference.projection.len()
                || !place.is_prefix_of(reference)
                || matches!(
                    reference.projection[place.projection.len()],
                    mir::ProjectionElem::Deref
                )
            {
                break;
            }
            let node = borrow.assigned_lifetime_projection(ctxt);
            let region: GeneralizedLifetime<'tcx> = node.region(ctxt);
            let Some(place_expansion) = place
                .expand_one_level(reference, ctxt)?
                .place_expansion_for_region(region, ctxt)
            else {
                break;
            };
            let parts = place_expansion
                .elems()
                .into_iter()
                .map(|elem| node.project_deeper(elem, ctxt))
                .collect::<Result<Vec<_>, _>>()?;
            let Some(part) = parts
                .iter()
                .find(|part| part.base().place().is_prefix_of(reference))
                .copied()
            else {
                break;
            };
            expansions.push(BorrowPcgEdge::new(
                BorrowPcgExpansion::LifetimeProjection(BorrowPcgExpansionData {
                    base: node,
                    expansion: parts,
                    guide: place_expansion.guide(),
                    superseded: false,
                })
                .into(),
                conditions.clone(),
            ));
            borrow = borrow.held_by(part.base(), part.label());
        }
        Ok((expansions, borrow))
    }

    /// The replacements that make the held mutable borrows blocked by `nodes`
    /// held by `holder(borrow)`, for the borrows that it gives a holder: a
    /// place and the version of its lifetime projection.
    pub(crate) fn held_borrow_moves_from(
        &self,
        nodes: &[LocalNode<'tcx>],
        holder: impl Fn(
            &BorrowEdge<'tcx>,
        ) -> Option<(MaybeLabelledPlace<'tcx>, Option<LifetimeProjectionLabel>)>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Vec<BorrowPcgAction<'tcx>> {
        nodes
            .iter()
            .flat_map(|node| self.edges_blocked_by(*node, ctxt))
            .filter_map(|edge| {
                let BorrowPcgEdgeKind::Borrow(borrow) = edge.kind else {
                    return None;
                };
                if !borrow.is_mut() {
                    return None;
                }
                // A reference behind a dereference of the place is not part of
                // the place's own value.
                if borrow.holder().is_none()
                    && matches!(
                        borrow.assigned_ref().place().projection.last(),
                        None | Some(mir::ProjectionElem::Deref)
                    )
                {
                    return None;
                }
                let (holder, label) = holder(borrow)?;
                // The type of a field in the MIR can name a lifetime differently
                // than the type of the struct, whose name the struct's lifetime
                // projection uses. The struct has no projection for a lifetime
                // that only a bound on an associated type gives the field.
                let assigned = borrow.assigned_ref().with_inherent_region(ctxt);
                let ty::Ref(region, _, _) = assigned.place().rust_ty(ctxt).kind() else {
                    return None;
                };
                LifetimeProjection::new(holder, GeneralizedLifetime::from(*region), label, ctxt)?;
                let moved = borrow
                    .reassigned(assigned, borrow.holder())
                    .held_by(holder, label);
                Some(BorrowPcgAction::replace_edge(
                    edge.to_owned_edge(),
                    BorrowPcgEdge::new(moved.into(), edge.conditions.clone()),
                    "move a held borrow to the lifetime projection that holds its reference",
                ))
            })
            .collect()
    }

    #[must_use]
    pub fn coupled_edges(&self) -> HashSet<Conditioned<PcgCoupledEdgeKind<'tcx>>> {
        self.edges
            .iter()
            .filter_map(|(kind, conditions)| match kind {
                BorrowPcgEdgeKind::Coupled(coupled) => {
                    Some(Conditioned::new(coupled.clone(), conditions.clone()))
                }
                _ => None,
            })
            .collect()
    }
    #[must_use]
    pub fn into_coupled(
        mut self,
    ) -> BorrowsGraph<'tcx, MaybeCoupledEdgeKind<'tcx, BorrowPcgEdgeKind<'tcx>>> {
        let coupled = PcgCoupledEdges::extract_from_data_source(&mut self);
        let mut edges: HashMap<
            MaybeCoupledEdgeKind<'tcx, BorrowPcgEdgeKind<'tcx>>,
            ValidityConditions,
        > = self
            .edges
            .into_iter()
            .map(|(kind, conditions)| (MaybeCoupledEdgeKind::NotCoupled(kind), conditions))
            .collect();
        edges.extend(
            coupled
                .into_maybe_coupled_edges()
                .into_iter()
                .flat_map(|edge| match edge {
                    MaybeCoupledEdges::Coupled(coupled) => coupled
                        .edges()
                        .into_iter()
                        .map(|edge| {
                            (
                                MaybeCoupledEdgeKind::Coupled(edge),
                                coupled.conditions().clone(),
                            )
                        })
                        .collect::<Vec<_>>(),
                    MaybeCoupledEdges::NotCoupled(not_coupled) => not_coupled
                        .into_iter()
                        .map(|edge| {
                            let borrow_pcg_edge: BorrowPcgEdge<'tcx> =
                                edge.map(BorrowPcgEdgeKind::Abstraction);
                            (
                                MaybeCoupledEdgeKind::NotCoupled(borrow_pcg_edge.value),
                                borrow_pcg_edge.conditions,
                            )
                        })
                        .collect::<Vec<_>>(),
                }),
        );
        BorrowsGraph {
            edges,
            _marker: PhantomData,
        }
    }

    pub(crate) fn leaf_places<'a>(
        &self,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> HashSet<Place<'tcx>>
    where
        'tcx: 'a,
    {
        self.frozen_graph()
            .leaf_nodes(ctxt.bc_ctxt())
            .into_iter()
            .filter_map(|node| match node {
                PcgNode::Place(place) => place.as_current_place(),
                _ => None,
            })
            .collect()
    }

    pub(crate) fn contains_deref_edge_to(&self, place: Place<'tcx>) -> bool {
        self.edges().any(|edge| {
            if let BorrowPcgEdgeKind::Deref(e) = edge.kind {
                e.deref_place == place.into()
            } else {
                false
            }
        })
    }

    pub(crate) fn owned_places(&self, ctxt: CompilerCtxt<'_, 'tcx>) -> HashSet<Place<'tcx>> {
        let mut result = HashSet::default();
        for edge in self.edges() {
            match edge.kind {
                BorrowPcgEdgeKind::Deref(e) => {
                    if let Some(base) = e.blocked_place.as_current_place()
                        && base.is_owned(ctxt)
                    {
                        result.insert(base);
                    }
                }
                BorrowPcgEdgeKind::Borrow(borrow) => {
                    if let MaybeLabelledPlace::Current(place) = borrow.blocked_place
                        && place.is_owned(ctxt)
                    {
                        result.insert(place);
                    }
                }
                _ => {}
            }
        }
        result
    }

    pub(crate) fn borrow_created_at(&self, location: mir::Location) -> Option<&BorrowEdge<'tcx>> {
        for edge in self.edges() {
            if let BorrowPcgEdgeKind::Borrow(borrow) = edge.kind
                && borrow.reserve_location() == location
            {
                return Some(borrow);
            }
        }
        None
    }

    pub(crate) fn into_edges(self) -> impl Iterator<Item = BorrowPcgEdge<'tcx>> {
        self.edges
            .into_iter()
            .map(|(kind, conditions)| BorrowPcgEdge::new(kind, conditions))
    }

    pub(crate) fn abstraction_edges<'slf>(
        &'slf self,
    ) -> impl Iterator<Item = Conditioned<&'slf AbstractionEdge<'tcx>>> + 'slf {
        self.edges().filter_map(|edge| match edge.kind {
            BorrowPcgEdgeKind::Abstraction(abstraction) => Some(Conditioned {
                conditions: edge.conditions().clone(),
                value: abstraction,
            }),
            _ => None,
        })
    }

    /// All edges that are not blocked by any other edge. The argument
    /// `blocking_map` can be provided to use a shared cache for computation
    /// of blocking calculations. The argument should be used if this function
    /// is to be called multiple times on the same graph.
    pub(crate) fn is_leaf_edge<'a: 'graph, 'graph, Edge, Ctxt: HasBorrowCheckerCtxt<'a, 'tcx>>(
        edge: &Edge,
        ctxt: Ctxt,
        blocking_map: &FrozenGraphRef<'graph, 'tcx>,
    ) -> bool
    where
        Edge: EdgeData<'tcx, Ctxt>,
        'tcx: 'a,
    {
        for n in edge.blocked_by_nodes(ctxt) {
            if blocking_map.has_edge_blocking(n.into(), ctxt) {
                return false;
            }
        }
        true
    }

    pub(crate) fn leaf_edges_set<'slf, 'a: 'slf, 'bc: 'slf>(
        &'slf self,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
        frozen_graph: &FrozenGraphRef<'slf, 'tcx>,
    ) -> CachedLeafEdges<'slf, 'tcx>
    where
        'tcx: 'a,
    {
        self.edges()
            .filter(move |edge| Self::is_leaf_edge(edge, ctxt.bc_ctxt(), frozen_graph))
            .collect()
    }

    pub(crate) fn roots<'a>(
        &self,
        ctxt: impl HasCompilerCtxt<'a, 'tcx> + DebugCtxt,
    ) -> FxHashSet<PcgNode<'tcx>>
    where
        'tcx: 'a,
    {
        let roots: FxHashSet<PcgNode<'tcx>> = self
            .nodes(ctxt)
            .into_iter()
            .filter(|node| self.is_root(*node, ctxt))
            .collect();
        roots
    }

    pub(crate) fn is_root<'a, T: Copy + Into<PcgNode<'tcx>>>(
        &self,
        node: T,
        ctxt: impl HasCompilerCtxt<'a, 'tcx> + DebugCtxt,
    ) -> bool
    where
        'tcx: 'a,
    {
        self.contains(node.into(), ctxt)
            && match node.into().as_local_node() {
                Some(node) => match node {
                    PcgNode::Place(place) if place.place().is_owned(ctxt) => true,
                    _ => !self.has_edge_blocked_by(node, ctxt),
                },
                None => true,
            }
    }

    pub(crate) fn has_edge_blocked_by<'a>(
        &self,
        node: LocalNode<'tcx>,
        ctxt: impl HasCompilerCtxt<'a, 'tcx> + DebugCtxt,
    ) -> bool
    where
        'tcx: 'a,
    {
        self.edges().any(|edge| edge.is_blocked_by(node, ctxt))
    }

    pub(crate) fn nodes_blocked_by<'graph, 'mir: 'graph, 'bc: 'graph>(
        &'graph self,
        node: LocalNode<'tcx>,
        ctxt: impl HasCompilerCtxt<'mir, 'tcx> + DebugCtxt,
    ) -> Vec<PcgNode<'tcx>>
    where
        'tcx: 'mir,
    {
        self.edges_blocked_by(node, ctxt)
            .flat_map(|edge| edge.blocked_nodes(ctxt).collect::<Vec<_>>())
            .collect()
    }
}

impl<'tcx, EdgeKind: Eq + std::hash::Hash, VC> BorrowsGraph<'tcx, EdgeKind, VC> {
    pub(crate) fn remove(&mut self, edge: &EdgeKind) -> Option<VC> {
        self.edges.remove(edge)
    }

    pub fn edges<'slf>(
        &'slf self,
    ) -> impl Iterator<Item = BorrowPcgEdgeRef<'tcx, 'slf, EdgeKind, VC>> + 'slf {
        self.edges
            .iter()
            .map(|(kind, conditions)| BorrowPcgEdgeRef::new(kind, conditions))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
#[cfg_attr(feature = "type-export", derive(ts_rs::TS))]
#[cfg_attr(feature = "type-export", ts(export, concrete(Conditions = String)))]
pub struct Conditioned<T, Conditions = ValidityConditions> {
    pub(crate) conditions: Conditions,
    pub(crate) value: T,
}

impl<'a, 'tcx: 'a, Ctxt: HasCompilerCtxt<'a, 'tcx>, T: DisplayWithCtxt<Ctxt>> DisplayWithCtxt<Ctxt>
    for Conditioned<T>
{
    fn display_output(&self, ctxt: Ctxt, mode: OutputMode) -> DisplayOutput {
        let output = self.value.display_output(ctxt, mode);
        match mode {
            OutputMode::Normal | OutputMode::Test => {
                self.conditions.conditional_string(output, ctxt)
            }
            OutputMode::Short => self.value.display_output(ctxt, mode),
        }
    }
}

impl<T, VC> Conditioned<T, VC> {
    pub(crate) fn new(value: T, conditions: VC) -> Self {
        Self { conditions, value }
    }

    pub fn value(&self) -> &T {
        &self.value
    }

    pub(crate) fn map<U>(self, f: impl FnOnce(T) -> U) -> Conditioned<U, VC> {
        Conditioned {
            value: f(self.value),
            conditions: self.conditions,
        }
    }
}

impl<'tcx, EdgeKind: Eq + std::hash::Hash, VC> BorrowsGraph<'tcx, EdgeKind, VC> {
    pub(crate) fn label_lifetime_projections<P, Ctxt: Copy>(
        &mut self,
        predicate: &LabelNodePredicate<'tcx, P>,
        label: Option<LifetimeProjectionLabel>,
        ctxt: Ctxt,
    ) -> bool
    where
        EdgeKind: LabelEdgeLifetimeProjections<'tcx, Ctxt, P>,
        VC: ValidityConditionOps<Ctxt>,
    {
        let mut result = false;
        self.filter_mut_edges(
            |edge| {
                let changed: LabelLifetimeProjectionResult = edge
                    .value
                    .label_lifetime_projections(predicate, label, ctxt);
                result |= changed != LabelLifetimeProjectionResult::Unchanged;
                changed.to_filter_mut_result()
            },
            ctxt,
        );
        result
    }

    /// Like [`Self::label_lifetime_projections`], and also returns the nodes
    /// renamed by the labelling: in each edge, a lifetime projection whose
    /// label changed.
    pub(crate) fn label_lifetime_projections_and_report<P, Ctxt: Copy>(
        &mut self,
        predicate: &LabelNodePredicate<'tcx, P>,
        label: Option<LifetimeProjectionLabel>,
        ctxt: Ctxt,
    ) -> (bool, HashSet<NodeReplacement<'tcx, P>>)
    where
        P: Copy + Eq + std::hash::Hash,
        EdgeKind: LabelEdgeLifetimeProjections<'tcx, Ctxt, P> + EdgeData<'tcx, Ctxt, P>,
        VC: ValidityConditionOps<Ctxt>,
    {
        fn nodes<'tcx, P, Ctxt, E: EdgeData<'tcx, Ctxt, P>>(
            edge: &E,
            ctxt: Ctxt,
        ) -> HashSet<PcgNodeWithPlace<'tcx, P>>
        where
            P: Copy + Eq + std::hash::Hash,
            Ctxt: Copy,
        {
            edge.blocked_nodes(ctxt)
                .chain(edge.blocked_by_nodes(ctxt).map(Into::into))
                .collect()
        }
        let mut changed = false;
        let mut renamed = HashSet::default();
        self.filter_mut_edges(
            |edge| {
                let before = nodes(&edge.value, ctxt);
                let result: LabelLifetimeProjectionResult = edge
                    .value
                    .label_lifetime_projections(predicate, label, ctxt);
                if result != LabelLifetimeProjectionResult::Unchanged {
                    changed = true;
                    let after = nodes(&edge.value, ctxt);
                    for to in after.difference(&before) {
                        let PcgNode::LifetimeProjection(to_rp) = to else {
                            continue;
                        };
                        for from in before.difference(&after) {
                            if let PcgNode::LifetimeProjection(from_rp) = from
                                && from_rp.base == to_rp.base
                                && from_rp.region_idx == to_rp.region_idx
                            {
                                renamed.insert(NodeReplacement::new(*from, *to));
                            }
                        }
                    }
                }
                result.to_filter_mut_result()
            },
            ctxt,
        );
        (changed, renamed)
    }
}
impl<'tcx, EdgeKind: Eq + std::hash::Hash, VC> BorrowsGraph<'tcx, EdgeKind, VC> {
    pub(crate) fn insert<'a, Ctxt: Copy>(
        &mut self,
        edge: BorrowPcgEdge<'tcx, EdgeKind, VC>,
        ctxt: Ctxt,
    ) -> bool
    where
        'tcx: 'a,
        VC: ValidityConditionOps<Ctxt>,
    {
        if let Some(conditions) = self.edges.get_mut(&edge.value) {
            conditions.join(&edge.conditions, ctxt)
        } else {
            self.edges.insert(edge.value, edge.conditions);
            true
        }
    }

    pub(crate) fn contains<
        'a,
        P: Copy + PartialEq,
        T: Into<PcgNodeWithPlace<'tcx, P>>,
        Ctxt: Copy,
    >(
        &self,
        node: T,
        ctxt: Ctxt,
    ) -> bool
    where
        'tcx: 'a,
        EdgeKind: EdgeData<'tcx, Ctxt, P>,
    {
        let node = node.into();
        self.edges().any(|edge| {
            edge.kind.blocks_node(node, ctxt)
                || node
                    .as_local_node()
                    .is_some_and(|blocking| edge.kind.blocked_by_nodes(ctxt).contains(&blocking))
        })
    }

    #[must_use]
    pub fn frozen_graph(&self) -> FrozenGraphRef<'_, 'tcx, Place<'tcx>, EdgeKind, VC> {
        FrozenGraphRef::new(self)
    }
}
