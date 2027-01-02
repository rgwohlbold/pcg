use std::borrow::Cow;

use super::PcgError;
use crate::{
    action::BorrowPcgAction,
    borrow_pcg::{
        GeneralizedLifetime,
        borrow_pcg_edge::{BorrowPcgEdge, BorrowPcgEdgeLike, LocalNode},
        borrow_pcg_expansion::BorrowPcgExpansion,
        edge::{
            abstraction::FunctionCallOrLoop,
            borrow::BorrowEdge,
            borrow_flow::{BorrowFlowEdge, BorrowFlowEdgeKind, private::FutureEdgeKind},
            deref::DerefEdge,
            kind::BorrowPcgEdgeKind,
        },
        edge_data::EdgeData,
        graph::{
            BorrowsGraph, Conditioned, frozen::FrozenGraphRef, held::is_behind_shared_ref,
            loop_abstraction::MaybeRemoteCurrentPlace,
        },
        region_projection::{
            LifetimeProjectionLabel, LocalLifetimeProjection, PcgRegion, PlaceOrConst,
        },
        unblock_graph::UnblockGraph,
        validity_conditions::ValidityConditions,
    },
    coupling::PcgCoupledEdgeKind,
    owned_pcg::RepackGuide,
    pcg::{
        CapabilityKind, MaybeHasLocation, PcgNode, PcgRefLike,
        obtain::{PlaceCollapser, PlaceObtainer},
    },
    rustc_interface::middle::{mir, ty},
    utils::{
        DataflowCtxt, DebugCtxt, HasPlace, PackStrategy, Place, PlaceLike,
        data_structures::{HashMap, HashSet},
        display::DisplayWithCompilerCtxt,
        maybe_old::MaybeLabelledPlace,
        place::maybe_remote::MaybeRemotePlace,
    },
};

type Reason = Cow<'static, str>;

#[allow(clippy::large_enum_variant)]
enum RemovalAction<'tcx> {
    RemoveDerefEdgesTo(
        MaybeLabelledPlace<'tcx>,
        HashSet<Conditioned<DerefEdge<'tcx>>>,
        Reason,
    ),
    RemoveOtherEdge(BorrowPcgEdge<'tcx>, Reason),
}

impl<'pcg, 'a: 'pcg, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx> + DebugCtxt>
    PlaceObtainer<'pcg, 'a, 'tcx, Ctxt>
{
    /// Removes leaves that are old or dead (based on the borrow checker). This
    /// function should called prior to evaluating the effect of the statement
    /// at `location`.
    ///
    /// Note that the liveness calculation is performed based on what happened
    /// at the end of the *previous* statement.
    ///
    /// For example when evaluating:
    /// ```text
    /// bb0[1]: let x = &mut y;
    /// bb0[2]: *x = 2;
    /// bb0[3]: ... // x is dead
    /// ```
    /// we do not remove the `*x -> y` edge until `bb0[3]`.
    /// This ensures that the edge appears in the graph at the end of `bb0[2]`
    /// (rather than never at all).
    ///
    /// Additional caveat: we do not remove dead places that are function
    /// arguments. At least for now this interferes with the implementation in
    /// the Prusti purified encoding for accessing the final value of a
    /// reference-typed function argument in its postcondition.
    pub(crate) fn pack_old_and_dead_borrow_leaves(
        &mut self,
        for_place: Option<Place<'tcx>>,
    ) -> Result<(), PcgError> {
        let debug_iteration_limit = 10000;
        let mut iteration = 0;
        let ctxt = self.ctxt;
        let block = self.location().block;
        self.restore_capability_to_leaf_places(
            for_place,
            |place| !ctxt.body_analysis().is_read_only_in_loop(block, place),
            ctxt,
        )?;
        let mut removed_edges = Vec::new();
        // The reborrows this cleanup removed (see
        // `redirected_through_expired_reborrow`).
        let mut expired = Vec::new();
        // The nodes that hold what a removed call's wand returned.
        let mut returned_by_wand = HashSet::default();
        // The identified removals not yet done, the next one last.
        let mut round = Vec::new();
        loop {
            iteration += 1;
            // A whole round of identified leaves is removed before they are
            // identified again, which saves a scan of the graph per removal.
            // A removal can label places and lifetime projections, renaming
            // other edges, so the round ends once an identified edge is no
            // longer in the graph as it was. A deref removal, which labels the
            // dereferenced place, is a round of its own.
            if round.is_empty() {
                self.end_values(&mut removed_edges)?;
                round = self.identify_leaf_edges_to_remove(for_place);
                round.reverse();
                // A borrow stored in an ended value is given back by
                // `end_values`, unless nothing else can be removed.
                let (stored, other): (Vec<_>, Vec<_>) = round.into_iter().partition(|action| {
                    matches!(
                        action,
                        RemovalAction::RemoveOtherEdge(edge, _)
                            if self.ended_value_storing(edge.kind()).is_some()
                    )
                });
                round = if other.is_empty() { stored } else { other };
            }
            let Some(action) = self.next_removal(&mut round) else {
                if let Some(edge) = self.held_expansion_of_collapsed_place() {
                    self.collapse_lifetime_projection_expansion(edge, self.ctxt)?;
                    continue;
                }
                self.merge_settled_snapshots()?;
                break self.finish_weakening_places_with_dead_lifetime_projections(&removed_edges);
            };
            if let RemovalAction::RemoveOtherEdge(edge, _) = &action
                && self.pcg.borrow.graph.edges.get(edge.kind()) != Some(edge.conditions())
            {
                round.clear();
                continue;
            }
            match action {
                RemovalAction::RemoveDerefEdgesTo(place, edges, reason) => {
                    self.remove_deref_edges_to(place, edges, &reason)?;
                }
                RemovalAction::RemoveOtherEdge(borrow_pcg_edge, reason) => {
                    let mut borrow_pcg_edge = self.aggregate_into_holder_first(borrow_pcg_edge);
                    // An edge through the referent of a reborrow this cleanup
                    // removed is redirected to the lender before its removal.
                    if let Some(redirected) =
                        self.redirected_through_expired_reborrow(&borrow_pcg_edge, &expired)?
                    {
                        self.record_and_apply_action(
                            BorrowPcgAction::replace_edge(
                                borrow_pcg_edge.clone(),
                                redirected.clone(),
                                "redirect an edge through an expired reborrow to its lender",
                            )
                            .into(),
                        )?;
                        borrow_pcg_edge = redirected;
                    }
                    let folds_returned_parts =
                        self.folds_parts_returned_by_wand(&borrow_pcg_edge, &mut returned_by_wand);
                    let returning = self.returning_edge(&borrow_pcg_edge, &mut returned_by_wand);
                    self.redirect_borrows_held_by_aggregate_target(&borrow_pcg_edge)?;
                    self.remove_edge_and_perform_associated_state_updates(
                        &borrow_pcg_edge,
                        folds_returned_parts,
                        &reason,
                    )?;
                    // Added only to state the move, and forgotten again so that
                    // it cannot form a cycle with an edge kept on another branch.
                    if let Some(returning) = returning {
                        self.record_and_apply_action(
                            BorrowPcgAction::add_edge(
                                returning.clone(),
                                "Return the contents of a removed edge's blocking node",
                            )
                            .into(),
                        )?;
                        self.record_and_apply_action(
                            BorrowPcgAction::remove_edge(
                                returning,
                                "Returned the contents of a removed edge's blocking node"
                                    .to_owned(),
                            )
                            .into(),
                        )?;
                    }
                    if let BorrowPcgEdgeKind::Borrow(borrow) = borrow_pcg_edge.kind()
                        && borrow.is_mut()
                        && borrow.holder().is_none()
                    {
                        expired.push(borrow.clone());
                    }
                    removed_edges.push(borrow_pcg_edge);
                }
            }
            if iteration % 10 == 0 {
                tracing::debug!(
                    "Packing old and dead borrow leaves: iteration {}",
                    iteration
                );
            }
            assert!(
                iteration <= debug_iteration_limit,
                "Packing old and dead borrow leaves took more than {debug_iteration_limit} iterations"
            );
        }
    }

    /// For a mutable borrow whose reference is stored in a part of a value that
    /// has ended: the lifetime projection of that value, which holds the
    /// reference.
    fn ended_value_storing(
        &self,
        edge: &BorrowPcgEdgeKind<'tcx>,
    ) -> Option<LocalLifetimeProjection<'tcx>> {
        let BorrowPcgEdgeKind::Borrow(borrow) = edge else {
            return None;
        };
        if !borrow.is_mut() || borrow.holder()? == borrow.assigned_ref() {
            return None;
        }
        let ctxt = self.ctxt;
        // What a labelled projection held can have been returned to the
        // current one since.
        let labelled = borrow.assigned_lifetime_projection(ctxt);
        let value = [labelled, labelled.with_label(None, ctxt)]
            .into_iter()
            .find(|node| self.pcg.borrow.graph.is_held(*node))?;
        (value.base().is_old()
            || ctxt
                .bc()
                .is_dead(PcgNode::LifetimeProjection(value).into(), self.location()))
        .then_some(value)
    }

    /// The borrows whose references are stored in the ended value `value`, or
    /// `None` if it cannot give them back yet: while it is lent itself, or one
    /// of the references is in use.
    fn borrows_to_give_back(
        &self,
        value: LocalLifetimeProjection<'tcx>,
    ) -> Option<Vec<BorrowPcgEdge<'tcx>>> {
        let ctxt = self.ctxt.bc_ctxt();
        let graph = &self.pcg.borrow.graph;
        let is_lent = graph
            .edges_blocking(PcgNode::LifetimeProjection(value.into()), ctxt)
            .any(|edge| {
                !matches!(
                    edge.kind,
                    BorrowPcgEdgeKind::BorrowFlow(flow) if flow.kind().is_future_from_borrow()
                )
            });
        if is_lent {
            return None;
        }
        graph
            .edges()
            .filter(|edge| self.ended_value_storing(edge.kind) == Some(value))
            .map(|edge| {
                let BorrowPcgEdgeKind::Borrow(borrow) = edge.kind else {
                    unreachable!()
                };
                graph
                    .edges_blocking(borrow.assigned_ref().into(), ctxt)
                    .next()
                    .is_none()
                    .then(|| edge.to_owned_edge())
            })
            .collect()
    }

    /// Gives back the borrows stored in the ended values that can do so.
    fn end_values(&mut self, removed_edges: &mut Vec<BorrowPcgEdge<'tcx>>) -> Result<(), PcgError> {
        loop {
            let next = self.pcg.borrow.graph.edges().find_map(|edge| {
                let value = self.ended_value_storing(edge.kind)?;
                Some((value, self.borrows_to_give_back(value)?))
            });
            let Some((value, borrows)) = next else {
                return Ok(());
            };
            self.end_value(value, borrows, removed_edges)?;
        }
    }

    /// Gives back `borrows`, all those whose references are stored in parts of
    /// the ended value `value`. `value` is expanded down to all the references
    /// once, they give back their borrows, and only then the expansions are
    /// removed: after that `value` holds nothing.
    fn end_value(
        &mut self,
        value: LocalLifetimeProjection<'tcx>,
        borrows: Vec<BorrowPcgEdge<'tcx>>,
        removed_edges: &mut Vec<BorrowPcgEdge<'tcx>>,
    ) -> Result<(), PcgError> {
        let reason = "give back the borrows stored in an ended value";
        // The same borrow can be blocked by a labelled projection of the value
        // on some paths and by the current one on others. These edges become
        // one, for all those paths.
        let mut stored = Vec::new();
        for edge in borrows {
            let BorrowPcgEdgeKind::Borrow(borrow) = edge.kind() else {
                unreachable!()
            };
            let borrow = borrow.held_by(value.base(), value.label());
            let blocked_by_value =
                BorrowPcgEdge::new(borrow.clone().into(), edge.conditions().clone());
            if blocked_by_value != edge {
                self.record_and_apply_action(
                    BorrowPcgAction::replace_edge(edge, blocked_by_value, reason).into(),
                )?;
            }
            if !stored.contains(&borrow) {
                stored.push(borrow);
            }
        }
        let conditions = self.pcg.borrow.graph.held[&value].clone();
        let mut expansions = Vec::new();
        for borrow in &mut stored {
            let to_reference;
            (to_reference, *borrow) = BorrowsGraph::expansions_to_stored_reference(
                borrow,
                &conditions,
                self.ctxt.bc_ctxt(),
            )?;
            self.add_expansions_of_ended_value(to_reference, &mut expansions, reason)?;
            self.redirect_future_edges_to_stored_reference(borrow, &conditions, &mut expansions)?;
        }
        let given_back = stored
            .into_iter()
            .map(|borrow| {
                let kind = borrow.into();
                let conditions = self.pcg.borrow.graph.edges[&kind].clone();
                BorrowPcgEdge::new(kind, conditions)
            })
            .collect::<Vec<_>>();
        for edge in &given_back {
            self.record_and_apply_action(
                BorrowPcgAction::remove_edge(edge.clone(), reason.to_owned()).into(),
            )?;
        }
        self.remove_expansions_to_stored_reference(&expansions, reason)?;
        for edge in &given_back {
            self.update_unblocked_node_capabilities_and_remove_placeholder_projections(
                edge.kind(),
            )?;
            self.weaken_places_with_dead_lifetime_projections(edge.kind())?;
        }
        removed_edges.extend(given_back);
        Ok(())
    }

    /// Adds those of `new` that are not in `expansions` yet to the graph and to
    /// `expansions`.
    fn add_expansions_of_ended_value(
        &mut self,
        new: Vec<BorrowPcgEdge<'tcx>>,
        expansions: &mut Vec<BorrowPcgEdge<'tcx>>,
        reason: &'static str,
    ) -> Result<(), PcgError> {
        for expansion in new {
            if !expansions.contains(&expansion) {
                self.record_and_apply_action(
                    BorrowPcgAction::add_edge(expansion.clone(), reason).into(),
                )?;
                expansions.push(expansion);
            }
        }
        Ok(())
    }

    /// The edges `v -> x|'b at FUTURE`, for a `borrow` of `x` whose reference is
    /// stored in a part of `v`'s place, state that `x` gets its contents back
    /// from `v`. Makes them start at the reference, of which `x` gets them back.
    /// `v` can already be expanded towards the reference: then the ended value
    /// is a part of it. For lifetimes other than the reference's, `v` is another
    /// projection, which is expanded as well if it holds anything.
    fn redirect_future_edges_to_stored_reference(
        &mut self,
        borrow: &BorrowEdge<'tcx>,
        conditions: &ValidityConditions,
        expansions: &mut Vec<BorrowPcgEdge<'tcx>>,
    ) -> Result<(), PcgError> {
        let reason = "the contents of a borrowed place are given back by the stored reference";
        let reference = borrow.assigned_ref();
        let future_edges = self
            .pcg
            .borrow
            .graph
            .edges()
            .filter_map(|edge| {
                let BorrowPcgEdgeKind::BorrowFlow(flow) = edge.kind else {
                    return None;
                };
                let PlaceOrConst::Place(MaybeRemotePlace::Local(base)) = flow.long().base() else {
                    return None;
                };
                let from = flow.long().with_base(base);
                (flow.kind().is_future_from_borrow()
                    && flow.short().base() == borrow.blocked_place()
                    && from.base().location() == borrow.holder()?.location()
                    && from.base().place().is_prefix_of(reference.place()))
                .then(|| (from, *flow, edge.to_owned_edge()))
            })
            .collect::<Vec<_>>();
        for (from, flow, edge) in future_edges {
            let mut node = from;
            while let Some(part) = self.expanded_part_towards(node, reference.place()) {
                node = part;
            }
            if self.pcg.borrow.graph.is_held(node) {
                let to_reference;
                (to_reference, node) = BorrowsGraph::expansions_to_part(
                    node,
                    reference.place(),
                    conditions,
                    self.ctxt.bc_ctxt(),
                )?;
                self.add_expansions_of_ended_value(to_reference, expansions, reason)?;
            }
            if node == from {
                continue;
            }
            let redirected = BorrowPcgEdge::new(
                BorrowFlowEdge::new(node.into(), flow.short(), flow.kind()).into(),
                edge.conditions().clone(),
            );
            self.record_and_apply_action(
                BorrowPcgAction::replace_edge(edge, redirected, reason).into(),
            )?;
        }
        Ok(())
    }

    /// The part of `node` that `part` is a part of, if `node` is expanded.
    fn expanded_part_towards(
        &self,
        node: LocalLifetimeProjection<'tcx>,
        part: Place<'tcx>,
    ) -> Option<LocalLifetimeProjection<'tcx>> {
        self.pcg.borrow.graph.edges().find_map(|edge| {
            let BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
                expansion,
            )) = edge.kind
            else {
                return None;
            };
            expansion
                .expansion()
                .iter()
                .find(|next| expansion.base == node && next.base().place().is_prefix_of(part))
                .copied()
        })
    }

    /// Whether `edge` is an expansion to fold on removal because its parts hold
    /// what a wand returned. Its base then holds it, on its way to the lender.
    fn folds_parts_returned_by_wand(
        &self,
        edge: &BorrowPcgEdge<'tcx>,
        returned_by_wand: &mut HashSet<LocalLifetimeProjection<'tcx>>,
    ) -> bool {
        let BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
            expansion,
        )) = edge.kind()
        else {
            return false;
        };
        let folds = expansion
            .expansion
            .iter()
            .any(|part| returned_by_wand.contains(part))
            && self
                .pcg
                .borrow
                .graph
                .should_fold_on_remove(edge.kind(), true, self.ctxt.bc_ctxt());
        if folds {
            returned_by_wand.insert(expansion.base);
        }
        folds
    }

    /// The edge to add after removing `edge` so that the contents of its
    /// blocking node go back to its blocked node, or `None` if they stay.
    fn returning_edge(
        &self,
        edge: &BorrowPcgEdge<'tcx>,
        returned_by_wand: &mut HashSet<LocalLifetimeProjection<'tcx>>,
    ) -> Option<BorrowPcgEdge<'tcx>> {
        let local = |node: PcgNode<'tcx>| match node.as_local_node() {
            Some(PcgNode::LifetimeProjection(rp)) => Some(rp),
            _ => None,
        };
        let kind = match edge.kind() {
            // A borrow's future edge out of a call's post-state: the call's
            // wand needs the contents there.
            BorrowPcgEdgeKind::BorrowFlow(flow) if flow.kind().is_future_from_borrow() => {
                let PlaceOrConst::Place(MaybeRemotePlace::Local(base)) = flow.long().base() else {
                    return None;
                };
                let blocked = flow.long().with_base(base);
                if flow.short().is_future() || !self.is_wand_post_state(blocked) {
                    return None;
                }
                BorrowFlowEdge::new(
                    flow.short().into(),
                    blocked,
                    BorrowFlowEdgeKind::BorrowOutlives {
                        regions_equal: true,
                    },
                )
                .into()
            }
            // A call with a wand: its inputs hold what the wand returns.
            BorrowPcgEdgeKind::Coupled(PcgCoupledEdgeKind(FunctionCallOrLoop::FunctionCall(_))) => {
                let inputs = edge
                    .blocked_nodes(self.ctxt)
                    .filter_map(local)
                    .collect::<Vec<_>>();
                let outputs = edge
                    .blocked_by_nodes(self.ctxt)
                    .filter_map(|node| local(node.into()))
                    .collect::<Vec<_>>();
                // Something flows between places: into the result, or from one
                // argument into another.
                let has_wand = inputs.iter().any(|input| {
                    outputs
                        .iter()
                        .any(|output| input.base().local() != output.base().local())
                });
                if has_wand {
                    returned_by_wand.extend(inputs);
                }
                return None;
            }
            // A reborrow holding what a wand returned: the
            // contents continue towards the lender. A shared reborrow took
            // nothing from its lender, so it gives nothing back.
            BorrowPcgEdgeKind::BorrowFlow(flow)
                if returned_by_wand.contains(&flow.short())
                    && !is_behind_shared_ref(flow.short(), self.ctxt) =>
            {
                let returning = UnblockGraph::lender_again(edge)?;
                returned_by_wand.extend(
                    returning
                        .blocked_by_nodes(self.ctxt)
                        .filter_map(|n| local(n.into())),
                );
                return Some(returning);
            }
            _ => return None,
        };
        Some(BorrowPcgEdge::new(kind, edge.conditions().clone()))
    }

    /// Whether `node` is on the left side of a call's wand: a post-state that
    /// another argument flows into.
    fn is_wand_post_state(&self, node: LocalLifetimeProjection<'tcx>) -> bool {
        let local = |node: PcgNode<'tcx>| match node.as_local_node() {
            Some(PcgNode::LifetimeProjection(rp)) => Some(rp.base().local()),
            _ => None,
        };
        let post_state = node.base().local();
        self.pcg.borrow.graph.edges().any(|edge| {
            matches!(
                edge.kind(),
                BorrowPcgEdgeKind::Coupled(PcgCoupledEdgeKind(FunctionCallOrLoop::FunctionCall(_)))
            ) && edge
                .blocked_by_nodes(self.ctxt)
                .any(|output| output == PcgNode::LifetimeProjection(node))
                && edge
                    .blocked_nodes(self.ctxt)
                    .any(|input| local(input).is_some_and(|l| l != post_state))
        })
    }

    /// Takes the next removal, the last of `round`, unless it removes a mutable
    /// borrow whose reference is stored in a part of a current lifetime
    /// projection's expansion that `round` also removes: that expansion is
    /// collapsed first, which moves the borrow to its base. Removing the borrow
    /// then expands the base down to the reference again, and the collapse does
    /// not need what the reference held after the borrow gave it back.
    fn next_removal(&self, round: &mut Vec<RemovalAction<'tcx>>) -> Option<RemovalAction<'tcx>> {
        let ctxt = self.ctxt;
        if let Some(RemovalAction::RemoveOtherEdge(edge, _)) = round.last()
            && let BorrowPcgEdgeKind::Borrow(borrow) = edge.kind()
            && borrow.is_mut()
            && borrow.holder().is_some()
        {
            let holder: LocalNode<'tcx> =
                PcgNode::LifetimeProjection(borrow.assigned_lifetime_projection(ctxt));
            if let Some(index) = round.iter().position(|action| {
                let RemovalAction::RemoveOtherEdge(candidate, _) = action else {
                    return false;
                };
                let BorrowPcgEdgeKind::BorrowPcgExpansion(
                    expansion @ BorrowPcgExpansion::LifetimeProjection(projection_expansion),
                ) = candidate.kind()
                else {
                    return false;
                };
                projection_expansion.base.label().is_none()
                    && expansion.expansion().contains(&holder)
            }) {
                return Some(round.remove(index));
            }
        }
        round.pop()
    }

    /// The aggregate edge into the holder of `edge`, if `edge` is a borrow
    /// whose reference is a part of its holder and such an edge exists: it is
    /// removed first, since removing it takes the holder apart into the
    /// aggregate's operands, one of which then holds the reference (see
    /// `redirect_borrows_held_by_aggregate_target`). Otherwise `edge`.
    fn aggregate_into_holder_first(&self, edge: BorrowPcgEdge<'tcx>) -> BorrowPcgEdge<'tcx> {
        let ctxt = self.ctxt;
        let BorrowPcgEdgeKind::Borrow(borrow) = edge.kind() else {
            return edge;
        };
        if borrow.holder().is_none() {
            return edge;
        }
        // The holder's projection may carry the label of an earlier version,
        // e.g. from before the holder was lent, while the aggregate edge leads
        // into its current one: the redirect matches borrows by their holder
        // place too (see `redirect_borrows_held_by_aggregate_target`).
        let holder = borrow.assigned_lifetime_projection(ctxt);
        self.pcg
            .borrows_graph()
            .edges()
            .find(|candidate| {
                matches!(candidate.kind, BorrowPcgEdgeKind::Aggregate(aggregate)
                    if aggregate.target().base() == holder.base()
                        && aggregate.target().region_idx == holder.region_idx
                        && aggregate.target().label().is_none())
            })
            .map(BorrowPcgEdgeLike::to_owned_edge)
            .unwrap_or(edge)
    }

    /// Before `edge`, an aggregate edge into a current lifetime projection,
    /// is removed: moves the mutable borrows held by the target's place,
    /// whose reference is a part of it, to the operand of the aggregate that
    /// the reference is a part of. Removing the edge gives the operands back
    /// what they put into the target, the reference with it, so it is the
    /// operand that gives back what the borrow gave out when it expires.
    /// `edge` with the current version of a node reached through `*r`
    /// replaced by `x`'s, for a borrow `r = &mut x` of `expired` that this
    /// cleanup removed: `*r` is `x` again, and `x` holds what `*r` held. A
    /// borrow whose reference is reached through `*r`, e.g. that of
    /// `*r = &mut y`, is assigned through `x`; a flow edge, e.g. from a call's
    /// post-state into `*r`, leads into `x`'s node. Edges between `r` and its
    /// referent, which say how `r` is made of it, are kept. `None` if `edge`
    /// has no such node.
    fn redirected_through_expired_reborrow(
        &self,
        edge: &BorrowPcgEdge<'tcx>,
        expired: &[BorrowEdge<'tcx>],
    ) -> Result<Option<BorrowPcgEdge<'tcx>>, PcgError> {
        let ctxt = self.ctxt;
        for expired in expired {
            let MaybeLabelledPlace::Current(lender) = expired.blocked_place() else {
                continue;
            };
            let reference = expired.assigned_ref().place();
            // The projection after `*r` of a place reached through `*r`.
            let through = |place: Place<'tcx>| {
                let len = reference.projection.len();
                (place.local == reference.local
                    && place.projection.len() > len
                    && place.projection[..len] == reference.projection[..]
                    && place.projection[len] == mir::ProjectionElem::Deref)
                    .then(|| place.projection[len + 1..].to_vec())
            };
            let under_reference = |place: Place<'tcx>| {
                place.local == reference.local && place.projection.starts_with(reference.projection)
            };
            let rebase = |rest: Vec<mir::PlaceElem<'tcx>>| -> Result<Place<'tcx>, PcgError> {
                let mut place = lender;
                for elem in rest {
                    place = place.project_deeper(elem, ctxt)?;
                }
                Ok(place)
            };
            match edge.kind() {
                BorrowPcgEdgeKind::Borrow(borrow) if borrow.is_mut() => {
                    let Some(rest) = through(borrow.assigned_ref().place()) else {
                        continue;
                    };
                    let assigned = MaybeLabelledPlace::Current(rebase(rest)?);
                    let holder = match borrow.holder() {
                        Some(holder) => match through(holder.place()) {
                            Some(rest) => Some(MaybeLabelledPlace::Current(rebase(rest)?)),
                            None => Some(holder),
                        },
                        None => None,
                    };
                    return Ok(Some(BorrowPcgEdge::new(
                        borrow.reassigned(assigned, holder).into(),
                        edge.conditions().clone(),
                    )));
                }
                BorrowPcgEdgeKind::BorrowFlow(flow) => {
                    let PlaceOrConst::Place(MaybeRemotePlace::Local(long)) = flow.long().base()
                    else {
                        continue;
                    };
                    let long = flow.long().with_base(long);
                    let short = flow.short();
                    // Only the current version moved to `x`.
                    let moved =
                        |end: LocalLifetimeProjection<'tcx>,
                         other_end: LocalLifetimeProjection<'tcx>| {
                            end.label().is_none()
                                && through(end.base().place()).is_some()
                                && !under_reference(other_end.base().place())
                        };
                    if !(moved(long, short) || moved(short, long)) {
                        continue;
                    }
                    let lender_node = |node: LocalLifetimeProjection<'tcx>| -> Result<_, PcgError> {
                        Ok(match through(node.base().place()) {
                            Some(rest) if node.label().is_none() => {
                                node.with_base(MaybeLabelledPlace::Current(rebase(rest)?))
                            }
                            _ => node,
                        })
                    };
                    return Ok(Some(BorrowPcgEdge::new(
                        BorrowFlowEdge::new(
                            lender_node(long)?.into(),
                            lender_node(short)?,
                            flow.kind(),
                        )
                        .into(),
                        edge.conditions().clone(),
                    )));
                }
                _ => {}
            }
        }
        Ok(None)
    }

    fn redirect_borrows_held_by_aggregate_target(
        &mut self,
        edge: &BorrowPcgEdge<'tcx>,
    ) -> Result<(), PcgError> {
        let BorrowPcgEdgeKind::Aggregate(aggregate) = edge.kind() else {
            return Ok(());
        };
        let borrows = self
            .pcg
            .borrows_graph()
            .edges()
            .filter_map(|edge| match edge.kind {
                BorrowPcgEdgeKind::Borrow(borrow) => {
                    Some((borrow.clone(), edge.conditions.clone()))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        for (borrow, conditions) in borrows {
            let Some(redirected) = aggregate.redirected_held_borrow(&borrow, self.ctxt)? else {
                continue;
            };
            self.record_and_apply_action(
                BorrowPcgAction::replace_edge(
                    BorrowPcgEdge::new(borrow.into(), conditions.clone()),
                    BorrowPcgEdge::new(redirected.into(), conditions),
                    "redirect the borrows held by an aggregate's target",
                )
                .into(),
            )?;
        }
        Ok(())
    }

    /// Cuts the delegations that keep a loan of `place` alive.
    ///
    /// A delegation stays alive for as long as its raw pointer is used, which
    /// also keeps alive the borrows leading to it. The borrow checker doesn't
    /// see this: for `let r = &mut x; let p = r as *mut i32; x = 1; *p = 2;` it
    /// accepts the access to `x`, since `r` is dead. Such an access invalidates
    /// the raw pointers derived from the loan, so the delegations are removed
    /// and the raw pointers lose their capability. A delegation of `place`
    /// itself is unaffected, since `place` is not lent out to the raw pointer.
    /// A delegation of a strict projection of `place` is cut, since it keeps
    /// `place` expanded.
    pub(crate) fn cut_delegations_through_loans_of(
        &mut self,
        place: Place<'tcx>,
        obtain_cap: CapabilityKind,
    ) -> Result<(), PcgError> {
        let has_capability = match self.pcg.capability_of(place, self.ctxt) {
            None => false,
            Some(CapabilityKind::Read) => obtain_cap.is_read(),
            Some(_) => true,
        };
        if has_capability {
            return Ok(());
        }
        let delegations = self.delegations_through_loans_of(place);
        if delegations.is_empty() {
            return Ok(());
        }
        let context = format!(
            "Delegation is cut because access to {} is needed",
            place.display_string(self.ctxt)
        );
        for edge in delegations {
            self.record_and_apply_action(
                BorrowPcgAction::remove_edge(edge, context.clone()).into(),
            )?;
        }
        self.pack_old_and_dead_borrow_leaves(None)
    }

    /// The delegation edges that (transitively) block a loan of `place`, or of
    /// a place overlapping with it.
    ///
    /// If `place` is reached through a raw pointer, i.e. it lies below the
    /// raw-pointer side of a delegation, the access also goes to the memory of
    /// the delegation's aliased place. The raw pointer carries the provenance
    /// of that place, so loans of it are treated like loans of `place`: for
    /// `let r = &mut x; let p = r as *mut i32; let r2 = &mut *r;
    /// let p2 = r2 as *mut i32; *p = 1; *p2 = 2;` the write through `p` is a
    /// write to `*r`, which invalidates `p2`.
    ///
    /// The whole aliased place is used rather than the corresponding subplace,
    /// since a pointer cast may have changed the pointee type. This can only
    /// cut more delegations, never fewer.
    ///
    /// The delegations of strict projections of an accessed place are
    /// included as well, even without a loan in between: for
    /// `let r = &mut s; let p = &raw mut (*r).f; *r = S { f: 2 }; *p;` the
    /// delegation of `(*r).f` keeps `*r` expanded, so the write to `*r` could
    /// not pack it and weaken its capability. This holds at any depth, e.g.
    /// for `(*r).f1.f2.f3`, but not through a reference: for
    /// `p = &raw mut (*(*r).f).g`, a write to `*r` replaces the reference
    /// `(*r).f`, not the memory `p` points to, so `p` stays valid.
    fn delegations_through_loans_of(&self, place: Place<'tcx>) -> Vec<BorrowPcgEdge<'tcx>> {
        let ctxt = self.ctxt.bc_ctxt();
        let graph = self.pcg.borrows_graph();
        // Delegations always point to the original, non-raw place (copies and
        // casts of raw pointers propagate it), so no transitive search is needed.
        let accessed = std::iter::once(place)
            .chain(graph.edges().filter_map(|edge| {
                let BorrowPcgEdgeKind::Delegation(delegation) = edge.kind else {
                    return None;
                };
                let rawptr = delegation.rawptr_place.as_current_place()?;
                if rawptr.is_prefix_of(place) {
                    delegation.aliased_place.as_current_place()
                } else {
                    None
                }
            }))
            .collect::<Vec<_>>();
        let mut worklist = graph
            .edges()
            .filter(|edge| match edge.kind {
                BorrowPcgEdgeKind::Borrow(borrow) => borrow
                    .blocked_place
                    .as_current_place()
                    .is_some_and(|blocked| {
                        accessed
                            .iter()
                            .any(|&accessed| blocked.conflicts_with(accessed))
                    }),
                // A delegation of a strict projection of the accessed place
                // keeps the accessed place expanded, so it cannot be packed
                // to regain its capability. A projection through a reference
                // is excluded: it lies in the memory the reference points to,
                // which an access to the accessed place does not touch.
                BorrowPcgEdgeKind::Delegation(delegation) => delegation
                    .aliased_place
                    .as_current_place()
                    .is_some_and(|aliased| {
                        accessed.iter().any(|&accessed| {
                            accessed.is_strict_prefix_of(aliased)
                                && !aliased.projects_indirection_from(accessed, ctxt)
                        })
                    }),
                _ => false,
            })
            .map(BorrowPcgEdgeLike::to_owned_edge)
            .collect::<Vec<_>>();
        let mut seen = HashSet::default();
        let mut delegations = Vec::new();
        while let Some(edge) = worklist.pop() {
            if !seen.insert(edge.clone()) {
                continue;
            }
            if matches!(edge.kind(), BorrowPcgEdgeKind::Delegation(_)) {
                delegations.push(edge);
                continue;
            }
            for node in edge.blocked_by_nodes(ctxt) {
                worklist.extend(
                    graph
                        .edges_blocking(node.into(), ctxt)
                        .map(BorrowPcgEdgeLike::to_owned_edge),
                );
            }
        }
        delegations
    }

    /// Packs the expansions at or below `place` that can be packed without
    /// losing information.
    ///
    /// Under [`PackStrategy::Lazy`] this is the only point at which such
    /// expansions are packed: `place` is about to be required at a capability
    /// it cannot hold while it is expanded.
    pub(crate) fn pack_expansions_for_obtain_of(
        &mut self,
        place: Place<'tcx>,
    ) -> Result<(), PcgError> {
        // Packing an expansion can label lifetime projections, which changes
        // the edges that contain them, and can change capabilities. So each
        // expansion to pack is identified in the graph the previous packing
        // left.
        while let Some(edge) = self.packable_expansion_at_or_below(place) {
            self.remove_edge_and_perform_associated_state_updates(
                &edge,
                false,
                &format!(
                    "Pack expansions to obtain {}",
                    place.display_string(self.ctxt)
                ),
            )?;
        }
        Ok(())
    }

    fn packable_expansion_at_or_below(&self, place: Place<'tcx>) -> Option<BorrowPcgEdge<'tcx>> {
        let fg = self.pcg.borrow.graph.frozen_graph();
        fg.leaf_edges(self.ctxt)
            .into_iter()
            .find(|edge| {
                let BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) = edge.kind() else {
                    return false;
                };
                expansion
                    .base()
                    .as_current_place()
                    .is_some_and(|base| place.is_prefix_of(base))
                    && expansion.is_packable(self.pcg.place_capabilities, self.ctxt)
            })
            .map(BorrowPcgEdgeLike::to_owned_edge)
    }

    /// An expansion of a lifetime projection whose place has been collapsed,
    /// which is collapsed along with it if all of its parts are still held. If
    /// it stayed until what was copied out of its parts expires, expanding the
    /// place again in the meantime would expand the projection a second time.
    fn held_expansion_of_collapsed_place(&self) -> Option<BorrowPcgEdge<'tcx>> {
        let ctxt = self.ctxt;
        let graph = &self.pcg.borrow.graph;
        let fg = graph.frozen_graph();
        let nodes = fg.nodes(ctxt);
        graph
            .edges()
            .find(|edge| {
                let BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
                    expansion,
                )) = edge.kind
                else {
                    return false;
                };
                let base = expansion.base.base();
                expansion.base.label().is_none()
                    && (base.place().as_borrowed_place(ctxt).is_some()
                        && !nodes.contains(&PcgNode::Place(base))
                        || base.is_current()
                            && expansion.expansion.iter().all(|part| part.base().is_old()))
                    && graph
                        .flows_to_move_on_collapse(expansion, ctxt.bc_ctxt())
                        .is_some()
            })
            .map(BorrowPcgEdgeLike::to_owned_edge)
    }

    /// Mutable borrows, expansions of lifetime projections, assignments and
    /// loops can label a lifetime projection `rp` as a snapshot and add an edge
    /// from the snapshot to the future `rp`. The snapshot is *settled* once `rp`
    /// is current again and that edge is the snapshot's only use. A settled
    /// snapshot is merged into `rp`, so that repeated borrows of a place do not
    /// build up a chain of snapshots. The edges into the snapshot must hold
    /// under the same conditions as its edge into `rp`, so that they keep their
    /// conditions when they point to `rp`.
    fn merge_settled_snapshots(&mut self) -> Result<(), PcgError> {
        for (edge, snapshot) in self.settled_snapshots() {
            self.record_and_apply_action(
                BorrowPcgAction::remove_edge(edge, "Snapshot is settled").into(),
            )?;
            self.record_and_apply_action(
                BorrowPcgAction::remove_lifetime_projection_label(snapshot, "Snapshot is settled")
                    .into(),
            )?;
        }
        Ok(())
    }

    /// The settled snapshots, each with its edge into the current projection.
    /// Each such edge ends at an unlabelled projection, so merging one snapshot
    /// does not change another one's edge, and all of them can be merged in one
    /// pass. Merging a snapshot can settle a snapshot whose edge led into it;
    /// the next packing merges that one.
    fn settled_snapshots(&self) -> Vec<(BorrowPcgEdge<'tcx>, LocalLifetimeProjection<'tcx>)> {
        let ctxt = self.ctxt.bc_ctxt();
        let graph = &self.pcg.borrow.graph;
        let mut candidates: HashMap<
            PcgNode<'tcx>,
            (BorrowPcgEdge<'tcx>, LocalLifetimeProjection<'tcx>),
        > = graph
            .edges()
            .filter_map(|edge| {
                let BorrowPcgEdgeKind::BorrowFlow(flow) = edge.kind else {
                    return None;
                };
                let PlaceOrConst::Place(MaybeRemotePlace::Local(base)) = flow.long().base else {
                    return None;
                };
                let snapshot = flow.long().with_base(base);
                (flow.kind == BorrowFlowEdgeKind::Future(FutureEdgeKind::ToFutureSelf)
                    && matches!(snapshot.label(), Some(LifetimeProjectionLabel::Location(_)))
                    && snapshot.with_label(None, ctxt) == flow.short())
                .then(|| (snapshot.into(), (edge.to_owned_edge(), snapshot)))
            })
            .collect();
        if candidates.is_empty() {
            return Vec::new();
        }
        for edge in graph.edges() {
            for node in edge.kind.blocked_nodes(ctxt) {
                if candidates
                    .get(&node)
                    .is_some_and(|(own, _)| own.kind() != edge.kind)
                {
                    candidates.remove(&node);
                }
            }
            for node in edge.kind.blocked_by_nodes(ctxt) {
                let node = node.into();
                if candidates
                    .get(&node)
                    .is_some_and(|(own, _)| own.conditions() != edge.conditions)
                {
                    candidates.remove(&node);
                }
            }
        }
        candidates.into_values().collect()
    }

    /// Identifies the leaf edges to remove next: the deref edges to one place,
    /// or else all other removable leaf edges.
    ///
    /// If `ancestor_place` is defined, we only consider a subset of the edges.
    ///
    /// The subset of edges is defined as follows:
    ///
    /// A node *can be killed* if it has a related current place that is a
    /// postfix of `ancestor_place`.
    ///
    /// Then we consider edges where either:
    ///
    /// 1. The edge is an expansion edge, and the base can be killed, or
    /// 2. The edge is some other kind of edge, and all of the blocking nodes can be killed
    fn identify_leaf_edges_to_remove<'slf>(
        &'slf self,
        ancestor_place: Option<Place<'tcx>>,
    ) -> Vec<RemovalAction<'tcx>> {
        enum ShouldKillNode {
            Yes { reason: Cow<'static, str> },
            No,
        }

        let ctxt = self.ctxt;
        let location = self.location();

        let ancestor_predicate_allows_killing = |p: LocalNode<'tcx>| {
            let place = match p {
                PcgNode::Place(p) => p,
                PcgNode::LifetimeProjection(rp) => rp.base(),
            };
            if let Some(ancestor_place) = ancestor_place
                && (!place.is_current() || !ancestor_place.place().is_prefix_of(place.place()))
            {
                return false;
            }
            true
        };

        let owed = self.owed_lifetime_projections();

        let should_kill_node = |p: LocalNode<'tcx>, fg: &FrozenGraphRef<'slf, 'tcx>| {
            let place = match p {
                PcgNode::Place(p) => p,
                PcgNode::LifetimeProjection(rp) => rp.base(),
            };
            if !ancestor_predicate_allows_killing(p)
                || (matches!(p, PcgNode::LifetimeProjection(_)) && owed.contains(&PcgNode::from(p)))
            {
                return ShouldKillNode::No;
            }

            let has_live_rawptr_delegation = |node: PcgNode<'tcx>| {
                fg.get_edges_blocking(node, ctxt.bc_ctxt())
                    .into_iter()
                    .any(|e| {
                        matches!(
                            e.kind,
                            BorrowPcgEdgeKind::Delegation(delegation)
                                if !ctxt.bc().is_dead(
                                    delegation.rawptr_place.place().into(),
                                    location,
                                )
                        )
                    })
            };
            if has_live_rawptr_delegation(PcgNode::from(p))
                || (matches!(p, PcgNode::LifetimeProjection(_))
                    && has_live_rawptr_delegation(PcgNode::from(place)))
            {
                return ShouldKillNode::No;
            }

            if place.is_old() {
                return ShouldKillNode::Yes {
                    reason: "Place is old".into(),
                };
            }

            // A write-only place, e.g. after a drop, has nothing to give back
            // to its parent place until it is written.
            if p.is_place()
                && !place.place().projection.is_empty()
                && !fg.has_edge_blocking(place.into(), ctxt)
                && !place.place().contains_unsafe_deref(ctxt)
                && (!place.is_current()
                    || self.pcg.capability_of(place.place(), ctxt) != Some(CapabilityKind::Write))
            {
                return ShouldKillNode::Yes {
                    reason:
                        "Node is a place with a non-empty projection and is not blocked by an edge"
                            .into(),
                };
            }
            // While the place is borrowed, its future node stays: the end of
            // the borrow restores the place, which makes it current. A place
            // that is only dereferenced gets back what its referent's future
            // node collects when the deref is removed. Keeping its future node
            // would block that referent's borrowers if they also hold what
            // flows into the referent's future node, as `n2` does after
            // `n2 = Node { next: Some(&mut *r) }` with `r: &'a mut Node<'a>`.
            if let PcgNode::LifetimeProjection(rp) = p
                && rp.is_future()
                && fg
                    .get_edges_blocking(place.into(), ctxt.bc_ctxt())
                    .into_iter()
                    .any(|edge| matches!(edge.kind, BorrowPcgEdgeKind::Borrow(_)))
            {
                return ShouldKillNode::No;
            }
            if ctxt.bc().is_dead(p.into(), location) {
                return ShouldKillNode::Yes {
                    reason: "Borrow-checker reports node as dead".into(),
                };
            }

            ShouldKillNode::No
        };

        enum ShouldPackEdge {
            Yes { reason: Cow<'static, str> },
            No,
        }

        let fg = self.pcg.borrow.graph.frozen_graph();
        let location = self.location();
        // The expansion of a lifetime projection by a part of its place whose
        // contents were overwritten, e.g. `{y↓'a before L} -> {y[_4] before
        // L'↓'a}` after `y[_4] = r`, is the only link from the place to the
        // projection's contents before the write, which hold the rest of the
        // place. It is kept until the place's expansion is collapsed, which
        // joins the rest into the new projection (see
        // `collapse_owned_places_and_lifetime_projections_to`).
        let is_joined_at_collapse = |expansion: &BorrowPcgExpansion<'tcx>| {
            let BorrowPcgExpansion::LifetimeProjection(expansion) = expansion else {
                return false;
            };
            let Some(guide) = expansion.guide.filter(RepackGuide::is_partial) else {
                return false;
            };
            if !expansion.expansion.iter().all(|node| node.base.is_old()) {
                return false;
            }
            let Some(place) = expansion.base.base.as_current_place() else {
                return false;
            };
            let owned = &self.pcg.owned[place.local];
            owned.is_allocated()
                && owned
                    .expansions()
                    .expansions_from((*place).into())
                    .any(|expanded| expanded.guide() == Some(guide))
        };
        let should_pack_edge = |edge: &BorrowPcgEdgeKind<'tcx>| {
            if let BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) = edge {
                if !ancestor_predicate_allows_killing(expansion.base())
                    || (matches!(expansion.base(), PcgNode::LifetimeProjection(_))
                        && owed.contains(&PcgNode::from(expansion.base())))
                    || is_joined_at_collapse(expansion)
                {
                    return ShouldPackEdge::No;
                }
                if expansion.expansion().iter().all(|node| {
                    node.is_old() || self.ctxt.bc().is_dead(node.place().into(), location)
                }) {
                    ShouldPackEdge::Yes {
                        reason: "Expansion is old or dead".into(),
                    }
                } else if self.ctxt.settings().pack_strategy == PackStrategy::Eager
                    && expansion.is_packable(self.pcg.place_capabilities, self.ctxt)
                {
                    ShouldPackEdge::Yes {
                        reason: format!(
                            "Expansion {} is packable",
                            expansion.display_string(self.ctxt)
                        )
                        .into(),
                    }
                } else if let BorrowPcgExpansion::LifetimeProjection(lp_expansion) = expansion
                    && let base = lp_expansion.base.base()
                    && base.place().as_borrowed_place(self.ctxt).is_some()
                    && !fg.nodes(self.ctxt).contains(&PcgNode::Place(base))
                {
                    // Lifetime projection expansions are never packable, and
                    // their nodes stay live as long as the region. Once the
                    // borrowed place this one expands has left the graph, it
                    // is packed here; otherwise it would stay as a labelled
                    // snapshot of that place.
                    ShouldPackEdge::Yes {
                        reason: format!(
                            "Base place of {} is no longer in the graph",
                            expansion.display_string(self.ctxt)
                        )
                        .into(),
                    }
                } else {
                    ShouldPackEdge::No
                }
            } else {
                let mut why_killed_reasons = Vec::new();
                for node in edge.blocked_by_nodes(self.ctxt) {
                    if let ShouldKillNode::Yes { reason } = should_kill_node(node, &fg) {
                        why_killed_reasons.push(format!(
                            "{}: {}",
                            node.display_string(self.ctxt),
                            reason
                        ));
                    } else {
                        tracing::debug!(
                            "Node {} will not be killed",
                            node.display_string(self.ctxt)
                        );
                        return ShouldPackEdge::No;
                    }
                }
                ShouldPackEdge::Yes {
                    reason: format!(
                        "Edge is blocked by nodes that should be killed: {}",
                        why_killed_reasons.join(", ")
                    )
                    .into(),
                }
            }
        };
        let removal_reason = |edge: &BorrowPcgEdgeKind<'tcx>| {
            tracing::debug!("Checking leaf edge: {}", edge.display_string(self.ctxt));
            if let BorrowPcgEdgeKind::Delegation(delegation) = edge {
                match should_kill_node(delegation.rawptr_place.into(), &fg) {
                    ShouldKillNode::Yes { reason } => Some(reason),
                    ShouldKillNode::No => None,
                }
            } else {
                match should_pack_edge(edge) {
                    ShouldPackEdge::Yes { reason } => Some(reason),
                    ShouldPackEdge::No => None,
                }
            }
        };
        let leaf_edges = fg.leaf_edges(self.ctxt);
        let deref_edges = || {
            leaf_edges.iter().filter_map(|edge| match edge.kind {
                BorrowPcgEdgeKind::Deref(deref) => Some((edge, deref)),
                _ => None,
            })
        };
        // The removable deref edges to one place are removed together.
        if let Some((place, reason)) = deref_edges()
            .find_map(|(edge, deref)| Some((deref.deref_place, removal_reason(edge.kind)?)))
        {
            let edges = deref_edges()
                .filter(|(edge, deref)| {
                    deref.deref_place == place && removal_reason(edge.kind).is_some()
                })
                .map(|(edge, deref)| Conditioned::new(*deref, edge.conditions.clone()))
                .collect();
            return vec![RemovalAction::RemoveDerefEdgesTo(place, edges, reason)];
        }
        leaf_edges
            .iter()
            .filter_map(|edge| {
                if matches!(edge.kind, BorrowPcgEdgeKind::Deref(_)) {
                    return None;
                }
                let reason = removal_reason(edge.kind)?;
                Some(RemovalAction::RemoveOtherEdge(edge.to_owned_edge(), reason))
            })
            .collect()
    }
}

impl<'pcg, 'a: 'pcg, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx>> PlaceObtainer<'pcg, 'a, 'tcx, Ctxt> {
    /// The lifetime projections that hold what the caller is still owed,
    /// which are kept until the return, where consumers give it back by
    /// unblocking the caller's remote nodes: those a remote node depends
    /// on and from which a future node whose place has ended (is old or
    /// dead) is reachable, if it is a future node of an argument. The body
    /// no longer makes such a future node current, so killing them would
    /// lose what flows into it. A future node of another local, e.g. of a
    /// call's result that was moved out of, reaches the caller only
    /// through an argument's. A future node of a live place becomes
    /// current when the place is restored, which the nodes blocking it
    /// must not prevent.
    pub(crate) fn owed_lifetime_projections(&self) -> HashSet<PcgNode<'tcx>> {
        let ctxt = self.ctxt;
        let location = self.location();
        let fg = self.pcg.borrow.graph.frozen_graph();
        let reach = |start: PcgNode<'tcx>| {
            let mut reached: HashSet<PcgNode<'tcx>> = HashSet::default();
            let mut todo = vec![start];
            while let Some(node) = todo.pop() {
                for edge in fg.get_edges_blocking(node, ctxt.bc_ctxt()) {
                    for blocking in edge.blocked_by_nodes(ctxt) {
                        let blocking: PcgNode<'tcx> = blocking.into();
                        if reached.insert(blocking) {
                            todo.push(blocking);
                        }
                    }
                }
            }
            reached
        };
        // Also the nodes of another argument whose lifetime is behind a
        // reference, which the caller sees after the return: `*x` after
        // `*x = y` holds what the caller lent `y`.
        let arg_count = ctxt.body().arg_count;
        let visible_to = |remote: mir::Local, node: &PcgNode<'tcx>| {
            let Some(PcgNode::LifetimeProjection(rp)) = node.as_local_node() else {
                return false;
            };
            let local = rp.base().local();
            local != remote
                && rp.base().is_current()
                && (1..=arg_count).contains(&local.as_usize())
                && behind_reference(
                    ctxt.body().local_decls[local].ty,
                    rp.region::<GeneralizedLifetime<'tcx>, _>(ctxt),
                    ctxt.tcx(),
                )
        };
        let mut depended_on: HashSet<PcgNode<'tcx>> = HashSet::default();
        let mut remote_locals: HashSet<mir::Local> = HashSet::default();
        let mut visible: HashSet<PcgNode<'tcx>> = HashSet::default();
        for node in fg.nodes(ctxt).iter() {
            if let Ok(rp) = node.try_into_lifetime_projection()
                && let Some(MaybeRemoteCurrentPlace::Remote(remote)) =
                    rp.base().maybe_remote_current_place()
            {
                remote_locals.insert(remote.local);
                let reached = reach(*node);
                visible.extend(reached.iter().filter(|n| visible_to(remote.local, n)));
                depended_on.extend(reached);
            }
        }
        let pending = depended_on
            .iter()
            .copied()
            .filter(|node| match node.as_local_node() {
                Some(local @ PcgNode::LifetimeProjection(rp)) => {
                    rp.is_future()
                        && remote_locals.contains(&rp.base().local())
                        && (rp.base().is_old() || ctxt.bc().is_dead(local.into(), location))
                }
                _ => false,
            })
            .collect::<HashSet<_>>();
        let kept = |node: &PcgNode<'tcx>| pending.contains(node) || visible.contains(node);
        // The kept nodes and those from which one is reachable, found by
        // one search back from the kept nodes. Every node reachable from
        // one in `depended_on` is in it, so its edges are all it takes.
        let mut blocks: HashMap<PcgNode<'tcx>, Vec<PcgNode<'tcx>>> = HashMap::default();
        for &node in &depended_on {
            for edge in fg.get_edges_blocking(node, ctxt.bc_ctxt()) {
                for blocking in edge.blocked_by_nodes(ctxt) {
                    blocks.entry(blocking.into()).or_default().push(node);
                }
            }
        }
        let mut reaching = depended_on
            .iter()
            .copied()
            .filter(kept)
            .collect::<HashSet<_>>();
        let mut todo = reaching.iter().copied().collect::<Vec<_>>();
        while let Some(node) = todo.pop() {
            for &blocked in blocks.get(&node).into_iter().flatten() {
                if reaching.insert(blocked) {
                    todo.push(blocked);
                }
            }
        }
        reaching
            .into_iter()
            .filter(|node| matches!(node, PcgNode::LifetimeProjection(_)))
            .collect::<HashSet<_>>()
    }
}

/// Whether `lifetime` occurs behind a reference in `ty`, where the caller sees
/// what an argument of type `ty` holds after the call.
fn behind_reference<'tcx>(
    ty: ty::Ty<'tcx>,
    lifetime: GeneralizedLifetime<'tcx>,
    tcx: ty::TyCtxt<'tcx>,
) -> bool {
    ty.walk().any(|arg| {
        let Some(ty) = arg.as_type() else {
            return false;
        };
        let ty::TyKind::Ref(_, referent, _) = ty.kind() else {
            return false;
        };
        referent.walk().any(|arg| match lifetime {
            GeneralizedLifetime::Region(region) => arg
                .as_region()
                .is_some_and(|r| PcgRegion::from(r) == region),
            GeneralizedLifetime::RegionsIn(opaque) => {
                arg.as_type().is_some_and(|t| t == opaque.ty(tcx))
            }
        })
    })
}
