#[cfg(feature = "visualization")]
use crate::visualization::stmt_graphs;
use crate::{
    HasSettings,
    action::{AppliedAction, BorrowPcgAction, OwnedPcgAction, PcgAction},
    borrow_pcg::{
        self, GeneralizedLifetime,
        action::{ApplyActionResult, BorrowPcgActionKind, LabelPlaceReason},
        borrow_pcg_edge::{BorrowPcgEdge, BorrowPcgEdgeLike, LocalNode},
        borrow_pcg_expansion::{BorrowPcgExpansion, PlaceExpansion},
        edge::{deref::DerefEdge, kind::BorrowPcgEdgeKind},
        edge_data::{EdgeData, LabelNodePredicate},
        graph::Conditioned,
        region_projection::LifetimeProjectionLabel,
        state::{BorrowStateMutRef, BorrowsStateLike},
    },
    owned_pcg::{LocalExpansions, RepackOp},
    pcg::{
        CapabilityKind, EvalStmtPhase, PcgNode, PcgRef, PcgRefLike,
        obtain::{
            ActionApplier, HasSnapshotLocation, ObtainType, PlaceCollapser, PlaceObtainer,
            RenderDebugGraph, expand::PlaceExpander,
        },
        place_capabilities::{
            BlockType, PlaceCapabilities, PlaceCapabilitiesInterface, PlaceCapabilitiesReader,
        },
        visitor::upgrade::AdjustCapabilityReason,
    },
    pcg_validity_assert,
    rustc_interface::middle::mir,
    utils::{
        CompilerCtxt, DataflowCtxt, DebugCtxt, HasBorrowCheckerCtxt, HasPlace, PackStrategy,
        data_structures::HashSet, display::DisplayWithCompilerCtxt, maybe_old::MaybeLabelledPlace,
    },
};
use std::cmp::Ordering;

use crate::utils::{Place, SnapshotLocation};

use super::{PcgError, PcgVisitor};
impl<'a, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx>> PcgVisitor<'_, 'a, 'tcx, Ctxt> {
    pub(crate) fn place_obtainer(&mut self) -> PlaceObtainer<'_, 'a, 'tcx, Ctxt> {
        let prev_snapshot_location = self.prev_snapshot_location();
        let pcg_ref = self.pcg.into();
        PlaceObtainer::new(
            pcg_ref,
            Some(&mut self.actions),
            self.ctxt,
            self.analysis_location.location,
            prev_snapshot_location,
        )
    }
    pub(crate) fn record_and_apply_action(
        &mut self,
        action: PcgAction<'tcx>,
    ) -> Result<(), PcgError> {
        self.place_obtainer().record_and_apply_action(action)
    }
}

impl<'state, 'a: 'state, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx>> PlaceCollapser<'a, 'tcx>
    for PlaceObtainer<'state, 'a, 'tcx, Ctxt>
{
    fn get_local_expansions(&self, local: mir::Local) -> &LocalExpansions<'tcx> {
        self.pcg.owned[local].expansions()
    }

    fn borrows_state(&mut self) -> BorrowStateMutRef<'_, 'tcx> {
        self.pcg.borrow.as_mut_ref()
    }

    fn capabilities(&mut self) -> &mut PlaceCapabilities<'tcx> {
        self.pcg.place_capabilities
    }

    fn leaf_places(&self, ctxt: CompilerCtxt<'a, 'tcx>) -> HashSet<Place<'tcx>> {
        let owned_places = self.blocked_owned_places(ctxt);
        let mut leaf_places: HashSet<Place<'tcx>> = self
            .pcg
            .owned
            .leaf_places(ctxt)
            .into_iter()
            .map(Into::into)
            .filter(|p| !owned_places.contains(p))
            .collect();
        leaf_places.extend(
            self.pcg
                .borrow
                .graph
                .frozen_graph()
                .leaf_nodes(ctxt)
                .iter()
                .filter_map(|node| node.as_current_place()),
        );
        leaf_places
    }

    fn blocked_owned_places(&self, ctxt: CompilerCtxt<'a, 'tcx>) -> HashSet<Place<'tcx>> {
        self.pcg.borrow.graph().owned_places(ctxt)
    }
}

impl<'state, 'a: 'state, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx>>
    PlaceObtainer<'state, 'a, 'tcx, Ctxt>
{
    fn restore_place(&mut self, place: Place<'tcx>, context: &str) -> Result<(), PcgError> {
        // The place to restore could come from a local that was conditionally
        // allocated and therefore we can't get back to it, and certainly
        // shouldn't give it any capability
        // TODO: Perhaps the join should label such places?
        if !self.pcg.owned.is_allocated(place.local) {
            return Ok(());
        }
        let blocked_cap = self.pcg.capability_of(place, self.ctxt);

        // TODO: If the place projects a shared ref, do we even need to restore a capability?
        //
        // For owned places we consult the initialisation state so we
        // don't unsoundly restore to `Exclusive` when the place was
        // moved out on some incoming path (#137): the join of the init
        // trees would then leave the place as `Uninit`, which maps to
        // `Write`.
        let restore_cap = if place.place().projects_shared_ref(self.ctxt)
            || self
                .ctxt
                .body_analysis()
                .is_read_only_in_loop(self.location().block, place)
        {
            CapabilityKind::Read
        } else if let Some(owned) = place.as_owned_place(self.ctxt)
            && let Some(init_cap) = self.pcg.owned.owned_capability(owned)
        {
            init_cap
        } else {
            CapabilityKind::Exclusive
        };

        // The blocked capability would be None if the place was mutably
        // borrowed. The capability would be ShallowExclusive if the place is
        // a mutable reference (when dereferencing a mutable ref, the ref
        // place retains shallow-exclusive capability).
        if matches!(
            blocked_cap,
            None | Some(CapabilityKind::Write | CapabilityKind::ShallowExclusive)
        ) && blocked_cap != Some(restore_cap)
        {
            self.record_and_apply_action(PcgAction::restore_capability(
                place,
                restore_cap,
                context.to_owned(),
                self.ctxt,
            ))?;
        }
        for rp in place.lifetime_projections(self.ctxt) {
            self.record_and_apply_action(
                    BorrowPcgAction::remove_lifetime_projection_label(
                        rp.with_placeholder_label(self.ctxt).into(),
                        format!(
                            "Place {} unblocked: remove placeholder label of rps of newly unblocked nodes",
                            place.display_string(self.ctxt.bc_ctxt())
                        ),
                    )
                    .into(),
                )?;
        }
        Ok(())
    }
    fn update_unblocked_node_capabilities_and_remove_placeholder_projections(
        &mut self,
        edge: &BorrowPcgEdgeKind<'tcx>,
    ) -> Result<(), PcgError> {
        let graph = &self.pcg.borrow.graph;
        let blocked_nodes = edge.blocked_nodes(self.ctxt.bc_ctxt());

        // After removing an edge, some nodes may become accessible, their capabilities should be restored
        // A place's own expansion does not lend it if no part of it is lent
        // mutably or awaits contents back through a future node: e.g. a place that a loop head holds at exclusive capability
        // while it is expanded for a shared borrow through a shared reference
        // in it is unblocked once the borrows of the place itself end.
        let ctxt = self.ctxt;
        // The places with a future lifetime projection in the graph: what
        // flows back into them has not come back yet.
        let awaiting: HashSet<Place<'tcx>> = graph
            .edges()
            .flat_map(|edge| {
                edge.kind()
                    .blocked_by_nodes(ctxt.bc_ctxt())
                    .collect::<Vec<_>>()
            })
            .filter_map(|node| match node {
                PcgNode::LifetimeProjection(rp) if rp.is_future() => rp.base.as_current_place(),
                _ => None,
            })
            .collect();
        let only_read_below = |part: PcgNode<'tcx>| {
            let mut todo = vec![part];
            let mut seen = HashSet::default();
            while let Some(node) = todo.pop() {
                if !seen.insert(node) {
                    continue;
                }
                if node
                    .as_current_place()
                    .is_some_and(|place| awaiting.contains(&place))
                {
                    return false;
                }
                for blocking in graph.edges_blocking(node, ctxt.bc_ctxt()) {
                    match blocking.kind {
                        BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::Place(
                            expansion,
                        )) if PcgNode::from(expansion.base()) == node => {
                            todo.extend(expansion.expansion().iter().map(|p| PcgNode::from(*p)));
                        }
                        BorrowPcgEdgeKind::Deref(deref)
                            if deref.blocked_place().place().is_shared_ref(ctxt) => {}
                        BorrowPcgEdgeKind::Borrow(borrow) if !borrow.is_mut() => {}
                        _ => return false,
                    }
                }
            }
            true
        };
        let to_restore = blocked_nodes
            .into_iter()
            .filter(|node| {
                graph
                    .edges_blocking(*node, self.ctxt.bc_ctxt())
                    .all(|blocking| {
                        matches!(
                            blocking.kind,
                            BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::Place(
                                expansion
                            )) if PcgNode::from(expansion.base()) == *node
                                && expansion
                                    .expansion()
                                    .iter()
                                    .all(|part| only_read_below(PcgNode::from(*part)))
                        )
                    })
            })
            .collect::<Vec<_>>();

        for node in to_restore {
            if let Some(place) = node.as_current_place() {
                // Only restore if the place is still tracked somewhere.  After
                // a loop abstraction edge is removed, the blocked place (e.g.
                // `(*variant).fields`) may no longer appear in either the owned
                // PCG or the borrow graph; restoring a capability there would
                // violate the invariant that every capability-holding place must
                // be tracked.
                if !self.pcg.borrow.graph.contains(place, self.ctxt.bc_ctxt())
                    && !self.pcg.owned.contains_place(place, self.ctxt.bc_ctxt())
                {
                    continue;
                }
                self.restore_place(
                    place,
                    "update_unblocked_node_capabilities_and_remove_placeholder_projections",
                )?;
            }
        }
        Ok(())
    }

    /// If the following conditions apply:
    /// 1. `expansion` is a dereference of a place `p`
    /// 2. `*p` has no lifetime projection of the region of `p`'s blocked
    ///    lifetime projection (e.g. `'a` for `p: &'a mut &'b mut T`)
    /// 3. The target of this expansion is not labelled
    ///
    /// Then we perform an optimization where instead of connecting the blocked
    /// lifetime projection to the current one, we instead remove the label of
    /// the blocked lifetime projection.
    ///
    /// This is sound because the lifetime projection only contains the single
    /// borrow that `p` refers to, and a write through `*p` cannot store a
    /// borrow of a region that `*p`'s type does not contain, so the set of
    /// borrows cannot be changed. In other words, the set of borrows in the
    /// lifetime projection at the point it was dereferenced is the same as the
    /// current set of borrows in the lifetime projection. Nothing else gives
    /// the labelled projection its contents back: `*p` has no projection that
    /// flows into it, so it would remain as a leaf.
    ///
    /// Note the third condition: if the expansion is labelled, that indicates
    /// that the expansion occurred at a point where `p` had a different value
    /// than the current one. We don't want to perform this optimization because
    /// the it is referring to this different value.
    /// For test case see rustls-pki-types@1.11.0 `server_name::parser::Parser::`<'`a>::read_char`
    ///
    /// TODO: In the above test case, should the parent place also be labelled?
    fn unlabel_blocked_region_projections_if_applicable(
        &mut self,
        deref: &DerefEdge<'tcx>,
        context: &str,
    ) -> Result<(), PcgError> {
        let blocked_region: GeneralizedLifetime<'tcx> =
            deref.blocked_lifetime_projection.region(self.ctxt.ctxt());
        if deref.deref_place.is_current()
            && !deref
                .deref_place
                .lifetime_projections(self.ctxt)
                .iter()
                .any(|rp| {
                    let region: GeneralizedLifetime<'tcx> = rp.region(self.ctxt.ctxt());
                    region == blocked_region
                })
        {
            self.unlabel_source_lifetime_projections(deref, context)
        } else {
            Ok(())
        }
    }

    pub(crate) fn remove_deref_edges_to(
        &mut self,
        deref_place: MaybeLabelledPlace<'tcx>,
        edges: HashSet<Conditioned<DerefEdge<'tcx>>>,
        context: &str,
    ) -> Result<(), PcgError> {
        for edge in edges {
            let borrow_edge: BorrowPcgEdge<'tcx> =
                BorrowPcgEdge::new(edge.value.into(), edge.conditions);
            self.apply_action(
                BorrowPcgAction::remove_edge(borrow_edge, context.to_owned()).into(),
            )?;
            self.unlabel_blocked_region_projections_if_applicable(&edge.value, context)?;
        }
        if let Some(deref_place) = deref_place.as_current_place() {
            // The expansions of lifetime projections into those of the
            // dereferenced place that nothing blocks end with it: their
            // contents go back to the projection expanded, rather than staying
            // in the labelled versions.
            let expansions = {
                let fg = self.pcg.borrow.graph.frozen_graph();
                self.pcg
                    .borrow
                    .graph
                    .edges()
                    .filter(|edge| {
                        matches!(
                            edge.kind(),
                            BorrowPcgEdgeKind::BorrowPcgExpansion(
                                BorrowPcgExpansion::LifetimeProjection(expansion)
                            ) if expansion.expansion.iter().all(|node| {
                                node.base.as_current_place() == Some(deref_place)
                                    && !fg.has_edge_blocking((*node).into(), self.ctxt)
                            })
                        )
                    })
                    .map(BorrowPcgEdgeLike::to_owned_edge)
                    .collect::<Vec<_>>()
            };
            for edge in expansions {
                self.remove_edge_and_perform_associated_state_updates(&edge, context)?;
            }
            self.apply_action(
                BorrowPcgAction::label_place_and_update_related_capabilities(
                    deref_place,
                    self.prev_snapshot_location(),
                    LabelPlaceReason::Collapse,
                )
                .into(),
            )?;
            let ref_place = deref_place.parent_place().unwrap();
            // Perhaps the place isn't yet a leaf(e.g. the ref itself is conditionally borrowed)
            // In that case we shouldn't restore its caps
            if self.pcg.is_leaf_place(ref_place, self.ctxt) {
                self.restore_place(
                    ref_place,
                    &format!("{context}: remove_deref_edges_to: restore parent place"),
                )?;
            }
        }
        Ok(())
    }

    #[tracing::instrument(skip(self, edge))]
    pub(crate) fn remove_edge_and_perform_associated_state_updates(
        &mut self,
        edge: &BorrowPcgEdge<'tcx>,
        context: &str,
    ) -> Result<(), PcgError> {
        if let BorrowPcgEdgeKind::Deref(deref) = edge.kind() {
            return self.remove_deref_edges_to(
                deref.deref_place,
                vec![Conditioned::new(*deref, edge.conditions.clone())]
                    .into_iter()
                    .collect(),
                context,
            );
        }
        self.record_and_apply_action(
            BorrowPcgAction::remove_edge(edge.clone(), context.to_owned()).into(),
        )?;

        // This is true iff the expansion is for a place (not a region projection), and changes
        // could have been made to the root place via the expansion
        // We check that the base is place and either:
        // - The base has no capability, meaning it was previously expanded mutably
        // - The base has write capability, it is a mutable ref
        let is_mutable_place_expansion = if let BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) =
            edge.kind()
            && let Some(place) = expansion.base().as_current_place()
        {
            matches!(
                self.pcg.capability_of(place, self.ctxt),
                Some(CapabilityKind::Write) | None
            )
        } else {
            false
        };

        self.update_unblocked_node_capabilities_and_remove_placeholder_projections(&edge.value)?;

        match &edge.value {
            BorrowPcgEdgeKind::Deref(deref) => {
                self.unlabel_blocked_region_projections_if_applicable(deref, context)?;
                if deref.deref_place.is_current() {
                    self.apply_action(
                        BorrowPcgAction::label_place_and_update_related_capabilities(
                            deref.deref_place.place(),
                            self.prev_snapshot_location(),
                            LabelPlaceReason::Collapse,
                        )
                        .into(),
                    )?;
                }
            }
            BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) => {
                if is_mutable_place_expansion {
                    // If the expansion contained region projections, we need to
                    // label them, they will flow into the now unblocked
                    // projection (i.e. the one obtained by removing the
                    // placeholder label)

                    // For example, if we a are packing *s.i into *s at l
                    // we need to label *s.i|'s to  *s|'s at l
                    // because we will remove the label from *s|'s at l'
                    // to become *s|'s. Otherwise we'd have both *s|'s and *s.i|'s
                    for exp_node in expansion.expansion() {
                        if let PcgNode::Place(place) = exp_node {
                            for rp in place.lifetime_projections(self.ctxt) {
                                tracing::debug!(
                                    "labeling region projection: {}",
                                    rp.display_string(self.ctxt)
                                );
                                self.record_and_apply_action(
                                    BorrowPcgAction::label_lifetime_projection(
                                        LabelNodePredicate::equals_lifetime_projection(rp),
                                        Some(self.prev_snapshot_location().into()),
                                        format!(
                                            "{}: {}",
                                            context, "Label region projections of expansion"
                                        ),
                                    )
                                    .into(),
                                )?;
                            }
                        }
                    }
                }
            }
            _ => self.weaken_places_with_dead_lifetime_projections(&edge.value)?,
        }
        Ok(())
    }

    /// A place whose lifetime projection is dead can no longer be used, so once
    /// the edge into that projection is removed, the place retains only
    /// [`CapabilityKind::Write`].
    ///
    /// The place may still be dereferenced, reached by a dereference of its
    /// parent, or the borrow assigned to it still be in the graph, in edges
    /// that are removed only later; consumers of the actions may need the
    /// place's value to apply those removals. Such a place is not weakened
    /// while it is in use, see
    /// [`Self::finish_weakening_places_with_dead_lifetime_projections`].
    fn weaken_places_with_dead_lifetime_projections(
        &mut self,
        edge: &BorrowPcgEdgeKind<'tcx>,
    ) -> Result<(), PcgError> {
        // Removing an aggregate edge means that the loans of the parts
        // expired. For other edges, e.g. from the lender of an argument, the
        // loans may still be held by the caller, and an expanded place must be
        // packed again to give them back.
        let expired = matches!(edge, BorrowPcgEdgeKind::Aggregate(_));
        for place in self.places_with_dead_lifetime_projections(edge) {
            if !self.reference_in_use(place) {
                self.weaken_place_with_dead_lifetime_projection(place, expired)?;
            }
        }
        Ok(())
    }

    /// Called once all of `removed_edges`, which are removed together, are
    /// gone: weakens the places whose lifetime projections their removal left
    /// dead and that are no longer in use.
    pub(crate) fn finish_weakening_places_with_dead_lifetime_projections(
        &mut self,
        removed_edges: &[BorrowPcgEdge<'tcx>],
    ) -> Result<(), PcgError> {
        for edge in removed_edges {
            self.weaken_places_with_dead_lifetime_projections(edge.kind())?;
        }
        Ok(())
    }

    /// The current places whose lifetime projections `edge` is blocked by and
    /// are dead. Dereferences do not leave a place's lifetime projection dead.
    ///
    /// Removing the expansion of a lifetime projection hands the parts' loans
    /// back to the expanded projection, so a part whose projection is dead
    /// holds nothing anymore. Its place must not be packed back with
    /// exclusive capability, which would make the expanded place hold those
    /// loans a second time.
    fn places_with_dead_lifetime_projections(
        &self,
        edge: &BorrowPcgEdgeKind<'tcx>,
    ) -> HashSet<Place<'tcx>> {
        if matches!(edge, BorrowPcgEdgeKind::Deref(_)) {
            return HashSet::default();
        }
        edge.blocked_by_nodes(self.ctxt.bc_ctxt())
            .filter_map(|node| {
                let PcgNode::LifetimeProjection(rp) = node else {
                    return None;
                };
                let MaybeLabelledPlace::Current(place) = rp.base() else {
                    return None;
                };
                self.ctxt
                    .bc()
                    .is_dead(node.into(), self.location())
                    .then_some(place)
            })
            .collect()
    }

    /// Weakens `place` to [`CapabilityKind::Write`]. If `place` is expanded, it
    /// has no capability itself; if the loans flowing into it `expired`, the
    /// places it is expanded into are weakened instead, since a use of any of
    /// them would use `place` and thereby its dead lifetime projections.
    fn weaken_place_with_dead_lifetime_projection(
        &mut self,
        place: Place<'tcx>,
        expired: bool,
    ) -> Result<(), PcgError> {
        let to_weaken = match self.pcg.capability_of(place, self.ctxt) {
            Some(existing_cap) => vec![(place, existing_cap)],
            None if !expired => Vec::new(),
            None => self
                .pcg
                .place_capabilities
                .iter()
                .filter(|(p, _)| place.is_prefix_of(*p) && *p != place)
                .filter(|(p, _)| !self.reference_in_use(*p))
                .collect(),
        };
        for (p, existing_cap) in to_weaken {
            if existing_cap > CapabilityKind::Write {
                self.record_and_apply_action(
                    BorrowPcgAction::weaken(
                        p,
                        existing_cap,
                        Some(CapabilityKind::Write),
                        "lifetime projection is dead",
                    )
                    .into(),
                )?;
                // `p` holds no value anymore: its value left the place before
                // this point, as when it is overwritten.
                self.record_and_apply_action(
                    BorrowPcgAction::label_place_and_update_related_capabilities(
                        p,
                        self.prev_snapshot_location(),
                        LabelPlaceReason::Dead,
                    )
                    .into(),
                )?;
            }
        }
        Ok(())
    }

    /// Whether the graph still dereferences `place`, reaches it or a place
    /// it lies in by a dereference (whose removal packs `place` back into the
    /// reference, e.g. `(*arg).b` into `arg`), or contains the borrow assigned
    /// to it.
    fn reference_in_use(&self, place: Place<'tcx>) -> bool {
        let current = MaybeLabelledPlace::Current(place);
        self.pcg
            .borrow
            .graph()
            .edges()
            .any(|edge| match edge.kind() {
                BorrowPcgEdgeKind::Deref(deref) => {
                    deref.blocked_place == current
                        || matches!(
                            deref.deref_place,
                            MaybeLabelledPlace::Current(deref_place)
                                if deref_place.is_prefix_of(place)
                        )
                }
                BorrowPcgEdgeKind::Borrow(borrow) => borrow.assigned_ref == current,
                _ => false,
            })
    }

    /// As an optimization, for expansions of the form {y, y|'y at l} -> *y,
    /// if *y doesn't contain any borrows, we currently don't introduce placeholder
    /// projections for y|'y: the set of borrows is guaranteed not to change as long as *y
    /// is in the graph.
    ///
    /// Accordingly, when we want to remove *y in such cases, we just remove the
    /// label rather than use the normal logic (of renaming the placeholder
    /// projection to the current one).
    fn unlabel_source_lifetime_projections(
        &mut self,
        deref: &DerefEdge<'tcx>,
        context: &str,
    ) -> Result<(), PcgError> {
        self.record_and_apply_action(
            BorrowPcgAction::remove_lifetime_projection_label(
                deref.blocked_lifetime_projection,
                format!("{context}: unlabel blocked_region_projections"),
            )
            .into(),
        )?;
        Ok(())
    }

    pub(crate) fn remove_read_permission_downwards(
        &mut self,
        upgraded_place: Place<'tcx>,
    ) -> Result<(), PcgError> {
        let to_remove = self
            .pcg
            .place_capabilities
            .iter()
            .filter(|(p, _)| {
                p.projection.len() > upgraded_place.projection.len()
                    && upgraded_place.is_prefix_of(*p)
            })
            .collect::<Vec<_>>();
        for (p, cap) in to_remove {
            self.record_and_apply_action(
                BorrowPcgAction::weaken(p, cap, None, "Remove read permission downwards").into(),
            )?;
        }
        Ok(())
    }

    pub(crate) fn upgrade_read_to_exclusive(&mut self, place: Place<'tcx>) -> Result<(), PcgError> {
        tracing::debug!(
            "upgrade_read_to_exclusive: {}",
            place.display_string(self.ctxt.bc_ctxt())
        );
        self.record_and_apply_action(
            BorrowPcgAction::restore_capability(
                place,
                CapabilityKind::Exclusive,
                "upgrade_read_to_exclusive",
            )
            .into(),
        )?;
        self.remove_read_permission_downwards(place)?;
        if let Some(parent) = place.parent_place() {
            self.remove_read_permission_upwards_and_label_rps(
                parent,
                AdjustCapabilityReason::UpgradeReadToExclusive,
            )?;
        }
        Ok(())
    }

    // This function is called if we want to obtain non-read capability to `place`
    // If the closest ancestor of `place` has read capability, then we are allowed to
    // upgrade the capability of the ancestor to `E` in exchange for downgrading all
    // other pre / postfix places to None.
    //
    // This is sound because if we need to obtain non-read capability to
    // `place`, and there are any ancestors of `place` in the graph with R
    // capability, one such ancestor originally had E capability was
    // subsequently downgraded. This function finds such an ancestor (if one
    // exists), and performs the capability exchange.
    pub(crate) fn upgrade_closest_read_ancestor_to_exclusive_and_update_rps(
        &mut self,
        place: Place<'tcx>,
    ) -> Result<(), PcgError> {
        let mut expand_root = place;
        loop {
            if let Some(cap) = self.pcg.capability_of(expand_root, self.ctxt) {
                if cap.is_read() {
                    self.upgrade_read_to_exclusive(expand_root)?;
                }
                return Ok(());
            }
            if let Some(parent) = expand_root.parent_place() {
                expand_root = parent;
            } else {
                return Ok(());
            }
        }
    }

    /// The future edges from an expansion whose source is a lifetime
    /// projection of the current `place`.
    fn future_edges_from_current(&self, place: Place<'tcx>) -> Vec<BorrowPcgEdge<'tcx>> {
        self.pcg
            .borrow
            .graph()
            .edges()
            .filter(|edge| {
                matches!(
                    edge.kind(),
                    BorrowPcgEdgeKind::BorrowFlow(flow)
                        if flow.kind.is_future_from_expansion()
                            && flow.long().base.as_current_place() == Some(place)
                )
            })
            .map(BorrowPcgEdgeLike::to_owned_edge)
            .collect()
    }

    pub(crate) fn record_and_apply_action(
        &mut self,
        mut action: PcgAction<'tcx>,
    ) -> Result<(), PcgError>
    where
        Ctxt: HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>,
    {
        tracing::debug!("Applying Action: {}", action.debug_line(self.ctxt));
        // Labelling a written place does not label it where it is the source
        // of a future edge from an expansion or a borrow: the edge then
        // starts from the place's next value. So that the label renames
        // the node everywhere it applies to, the action is surrounded by the
        // removal of these edges and their addition with the current node.
        if let PcgAction::Borrow(BorrowPcgAction {
            kind: BorrowPcgActionKind::LabelPlace(label),
            ..
        }) = &action
            && label.reason == LabelPlaceReason::Write
        {
            let kept = self.future_edges_from_current(label.place);
            if !kept.is_empty() {
                for edge in &kept {
                    self.record_and_apply_action(
                        BorrowPcgAction::remove_edge(
                            edge.clone(),
                            "the future edge starts from the next value of the labelled place",
                        )
                        .into(),
                    )?;
                }
                self.record_and_apply_action(action)?;
                for edge in kept {
                    self.record_and_apply_action(
                        BorrowPcgAction::add_edge(
                            edge,
                            "the future edge starts from the next value of the labelled place",
                        )
                        .into(),
                    )?;
                }
                return Ok(());
            }
        }
        // Applying a label action records the nodes it renamed in it. A
        // regain records them in a label action following it.
        let mut regained_renames = None;
        let result = match &mut action {
            PcgAction::Borrow(action) => {
                // An expansion guided by the index local outlives the local's
                // value: its guide refers to the value at the label instead.
                if let BorrowPcgActionKind::LabelPlace(label) = &action.kind
                    && matches!(
                        label.reason,
                        LabelPlaceReason::StorageDead
                            | LabelPlaceReason::Write
                            | LabelPlaceReason::Dead
                            | LabelPlaceReason::MoveOut
                    )
                    && let Some(index) = label.place.as_local()
                {
                    self.pcg.owned.label_index(index, label.location);
                    self.pcg
                        .borrow
                        .graph
                        .label_index(index, label.location, self.ctxt);
                }
                self.pcg
                    .borrow
                    .apply_action(action, self.pcg.place_capabilities, self.ctxt)
            }
            PcgAction::Owned(owned_action) => match owned_action.kind {
                RepackOp::RegainLoanedCapability(regained_capability) => {
                    let renamed = self.pcg.place_capabilities.regain_loaned_capability(
                        regained_capability.place,
                        regained_capability.capability,
                        self.pcg.borrow.as_mut_ref(),
                        self.ctxt,
                    );
                    if !renamed.is_empty() {
                        regained_renames = Some((regained_capability.place, renamed));
                    }
                    ApplyActionResult::changed_no_display()
                }
                RepackOp::Expand(expand) => {
                    self.pcg.owned.perform_expand_action(
                        expand,
                        self.pcg.place_capabilities,
                        self.ctxt,
                    );
                    ApplyActionResult::changed_no_display()
                }
                RepackOp::DerefShallowInit(from, to) => {
                    let target_places = from.expand_one_level(to, self.ctxt)?.expansion();
                    let capability_projections = self.pcg.owned[from.local].expansions_mut();
                    capability_projections.insert_expansion(
                        from,
                        PlaceExpansion::from_places(target_places.clone(), self.ctxt),
                    );
                    for target_place in target_places {
                        self.pcg.place_capabilities.insert(
                            target_place,
                            CapabilityKind::Read,
                            self.ctxt,
                        );
                    }
                    ApplyActionResult::changed_no_display()
                }
                RepackOp::Collapse(collapse) => {
                    let capability_projections = self.pcg.owned[collapse.local()].expansions_mut();
                    capability_projections.perform_collapse_action(
                        collapse,
                        self.pcg.place_capabilities,
                        self.ctxt,
                    );
                    ApplyActionResult::changed_no_display()
                }
                RepackOp::Weaken(weaken) => {
                    pcg_validity_assert!(
                        self.pcg
                            .place_capability_equals(weaken.place, weaken.from, self.ctxt)
                            || weaken.place.contains_unsafe_deref(self.ctxt)
                    );
                    self.pcg
                        .place_capabilities
                        .insert(weaken.place, weaken.to, self.ctxt);
                    ApplyActionResult::changed_no_display()
                }
                _ => unreachable!(),
            },
        };
        // An edge action that changed nothing, e.g. the addition of an edge
        // that is already in the graph, is not recorded: the consumers of the
        // actions take each addition or removal of an edge as a change.
        if let PcgAction::Borrow(borrow_action) = &action
            && matches!(
                borrow_action.kind,
                BorrowPcgActionKind::AddEdge { .. } | BorrowPcgActionKind::RemoveEdge(_)
            )
            && !result.changed
        {
            return Ok(());
        }
        #[cfg(feature = "visualization")]
        let location = self.location();
        #[cfg(feature = "visualization")]
        let phase = self.phase();
        let removed_from = match &action {
            PcgAction::Borrow(borrow_action) => match &borrow_action.kind {
                // A future edge from an expansion or a borrow records where
                // its sources' contents went, another node: its removal gives
                // nothing back to them, so they are not the latest version.
                BorrowPcgActionKind::RemoveEdge(edge)
                    if matches!(
                        &edge.value,
                        BorrowPcgEdgeKind::BorrowFlow(flow)
                            if flow.kind.is_future_from_expansion()
                                || flow.kind.is_future_from_borrow()
                    ) =>
                {
                    Vec::new()
                }
                BorrowPcgActionKind::RemoveEdge(edge) => edge
                    .value
                    .blocked_nodes(self.ctxt.bc_ctxt())
                    .filter_map(|node| node.as_local_node())
                    .collect(),
                _ => Vec::new(),
            },
            PcgAction::Owned(_) => Vec::new(),
        };
        let mut applied = vec![AppliedAction::new(action, result)];
        if let Some((place, renamed)) = regained_renames {
            let mut label = BorrowPcgAction::label_lifetime_projection(
                LabelNodePredicate::all_future_postfixes(place),
                None,
                "The regained place's future lifetime projections are current",
            );
            if let BorrowPcgActionKind::LabelLifetimeProjection(label) = &mut label.kind {
                label.set_renamed(renamed.into_iter().collect());
            }
            applied.push(AppliedAction::new(
                PcgAction::Borrow(label),
                ApplyActionResult::changed_no_display(),
            ));
        }
        if let Some(actions) = &mut self.actions {
            for applied in applied {
                #[cfg(feature = "visualization")]
                if let Some(analysis_ctxt) = self.ctxt.try_into_analysis_ctxt()
                    && let Some(phase) = phase
                {
                    let pcg_ref = PcgRef {
                        borrow: self.pcg.borrow.as_ref(),
                        place_capabilities: self.pcg.place_capabilities,
                        owned: self.pcg.owned,
                    };
                    analysis_ctxt.generate_pcg_debug_visualization_graph(
                        location,
                        stmt_graphs::ToGraph::Action(phase, actions.len()),
                        pcg_ref,
                    );
                }
                actions.push(applied);
            }
        }
        self.merge_leaf_earlier_versions(removed_from)
    }

    /// Replaces each of `nodes` that is an earlier version of a lifetime
    /// projection (one with a location label) and a leaf by the projection's
    /// latest version, the projection of the same place without that label.
    /// An earlier version stands for the place's value at its label and passed
    /// what it held on to the later versions; once the removal of an edge
    /// makes it a leaf while edges still lead into it, e.g. when the place's
    /// dereference is collapsed or the chain through a dead lifetime is
    /// removed, the later versions have given it back to the place, so what
    /// those edges are owed is held by the latest version. For a labelled
    /// place, that is the version of the value the place held at the place's
    /// label.
    pub(crate) fn merge_leaf_earlier_versions(
        &mut self,
        nodes: Vec<LocalNode<'tcx>>,
    ) -> Result<(), PcgError> {
        for node in nodes {
            let PcgNode::LifetimeProjection(projection) = node else {
                continue;
            };
            if !matches!(
                projection.label(),
                Some(LifetimeProjectionLabel::Location(_))
            ) {
                continue;
            }
            let leaves = self
                .pcg
                .borrow
                .graph()
                .frozen_graph()
                .leaf_nodes(self.ctxt.bc_ctxt());
            if leaves.contains(&node) {
                self.record_and_apply_action(
                    BorrowPcgAction::remove_lifetime_projection_label(
                        projection,
                        "an earlier version that is a leaf is the current version",
                    )
                    .into(),
                )?;
            }
        }
        Ok(())
    }
    pub(crate) fn phase(&self) -> Option<EvalStmtPhase> {
        match self.prev_snapshot_location {
            SnapshotLocation::Before(analysis_location) => Some(analysis_location.eval_stmt_phase),
            _ => None,
        }
    }
}

impl<'state, 'a: 'state, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx> + DebugCtxt> ActionApplier<'tcx>
    for PlaceObtainer<'state, 'a, 'tcx, Ctxt>
{
    fn apply_action(&mut self, action: PcgAction<'tcx>) -> Result<(), PcgError> {
        self.record_and_apply_action(action)
    }
}

/// Whether the place must be collapsed before it can hold `obtain_cap`.
fn requires_collapse(current_cap: Option<CapabilityKind>, obtain_cap: CapabilityKind) -> bool {
    current_cap
        .is_none_or(|cap| matches!(cap.partial_cmp(&obtain_cap), Some(Ordering::Less) | None))
}

impl<'state, 'a: 'state, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx>>
    PlaceObtainer<'state, 'a, 'tcx, Ctxt>
{
    /// Ensures that the place is expanded to the given place, with a certain
    /// capability.
    ///
    /// This also handles corresponding lifetime projections of the place.
    #[tracing::instrument(skip(self))]
    /// Restores [`CapabilityKind::Write`] to the leaves at or below `place`
    /// that have no capability, once `place` has been labelled for a write.
    /// The label moves the loans of `place` to its old value, so nothing
    /// blocks these leaves any more. For an owned `place` they are the owned
    /// leaves at or below it (one can lack a capability after a join of a
    /// [`CapabilityKind::Write`] leaf with a read-only expansion, or because
    /// `place` itself was lent); a borrowed `place` has only borrowed places
    /// below it, and is restored itself when it is a leaf of the borrow PCG.
    /// Without this, a lent `place` would regain a capability only when its
    /// loans end, which can be later: for `let r = &mut *x; let t = &**r;`,
    /// the reborrow `t` keeps the loan of `*x` in the graph while `t` lives,
    /// although `r` is dead.
    fn restore_write_to_unblocked_leaves(&mut self, place: Place<'tcx>) -> Result<(), PcgError> {
        let ctxt = self.ctxt;
        if place.as_owned_place(ctxt).is_none() {
            if self.pcg.capability_of(place, ctxt).is_none()
                && self.pcg.borrow.graph.leaf_places(ctxt).contains(&place)
            {
                self.record_and_apply_action(PcgAction::restore_capability(
                    place,
                    CapabilityKind::Write,
                    "restore write to unblocked borrowed place",
                    ctxt,
                ))?;
            }
            return Ok(());
        }
        if !self.pcg.owned.is_allocated(place.local) {
            return Ok(());
        }
        // The leaves at or below `place` are leaves of its local.
        let to_restore = self
            .get_local_expansions(place.local)
            .leaf_places(self.ctxt)
            .into_iter()
            .map(Place::from)
            .filter(|p| place.is_prefix_of(*p) && self.pcg.capability_of(*p, self.ctxt).is_none())
            .collect::<Vec<_>>();
        if to_restore.is_empty() {
            return Ok(());
        }
        let blocked = self.blocked_owned_places(self.ctxt.bc_ctxt());
        for leaf in to_restore {
            pcg_validity_assert!(
                !blocked.contains(&leaf),
                [ctxt],
                "{} is blocked after labelling {} for a write",
                leaf.display_string(ctxt),
                place.display_string(ctxt)
            );
            self.record_and_apply_action(PcgAction::restore_capability(
                leaf,
                CapabilityKind::Write,
                "restore write to unblocked owned leaf",
                self.ctxt,
            ))?;
        }
        Ok(())
    }

    pub(crate) fn obtain(
        &mut self,
        place: Place<'tcx>,
        obtain_type: ObtainType,
    ) -> Result<(), PcgError> {
        let obtain_cap = obtain_type.capability(place, self.ctxt);

        self.cut_delegations_through_loans_of(place, obtain_cap)?;

        // Under `PackStrategy::Lazy` the expansions below `place` were not
        // packed as soon as they became packable, so they are packed here,
        // where a capability that `place` cannot hold while it is expanded is
        // about to be required.
        if self.ctxt.settings().pack_strategy == PackStrategy::Lazy
            && requires_collapse(self.pcg.capability_of(place, self.ctxt), obtain_cap)
        {
            self.pack_expansions_for_obtain_of(place)?;
        }

        if obtain_cap.is_write() {
            tracing::debug!(
                "labeling and removing capabilities for deref projections of postfix places"
            );
            // A place whose storage ends, or that is dropped, gets no new
            // value: it is labelled as dead, also where it is the source of a
            // future edge, and nothing new flows out of its future nodes: what
            // flows into them from its borrowers still flows on, and they stay
            // future on both sides of their future edges.
            self.record_and_apply_action(
                BorrowPcgAction::label_place_and_update_related_capabilities(
                    place,
                    self.prev_snapshot_location(),
                    if obtain_type.ends_value() {
                        LabelPlaceReason::Dead
                    } else {
                        LabelPlaceReason::Write
                    },
                )
                .into(),
            )?;
            if !obtain_type.ends_value() {
                self.record_and_apply_action(
                    BorrowPcgAction::label_lifetime_projection(
                        LabelNodePredicate::And(vec![
                            LabelNodePredicate::PlaceEquals(place),
                            LabelNodePredicate::InSourceNodes,
                            LabelNodePredicate::from_expansion_edge(),
                        ]),
                        None,
                        "label place and update related capabilities",
                    )
                    .into(),
                )?;
                // The sources moved back to `place` leave the earlier
                // versions of its overwritten value without the edges out of
                // them.
                let versions = self
                    .pcg
                    .borrow
                    .graph()
                    .frozen_graph()
                    .leaf_nodes(self.ctxt.bc_ctxt())
                    .into_iter()
                    .filter(|node| match node {
                        PcgNode::LifetimeProjection(projection) => {
                            place.is_prefix_of(projection.base.place())
                        }
                        PcgNode::Place(_) => false,
                    })
                    .collect();
                self.merge_leaf_earlier_versions(versions)?;
            }
            self.restore_write_to_unblocked_leaves(place)?;
            self.render_debug_graph(None, "after step 1");
        }

        let current_cap = self.pcg.capability_of(place, self.ctxt);
        tracing::debug!(
            "Obtain {:?} to place {} in phase {:?}: Current cap: {:?}, Obtain cap: {:?}",
            obtain_type,
            place.display_string(self.ctxt.bc_ctxt()),
            self.phase(),
            current_cap,
            obtain_cap
        );

        // STEP 2
        if requires_collapse(current_cap, obtain_cap) {
            // If we want to get e.g. write permission but we currently have
            // read permission, we will obtain read with the collapse and then
            // upgrade in the subsequent step
            let collapse_cap = if current_cap == Some(CapabilityKind::Read) {
                CapabilityKind::Read
            } else {
                obtain_cap
            };
            // When collapsing to write capability (an overwrite or a
            // StorageDead of e.g. a partially-moved local), leaves that still
            // hold exclusive capability must be explicitly weakened first, so
            // that consumers see the capability drop; see
            // <https://github.com/prusti/pcg/issues/137>.
            if collapse_cap.is_write() {
                let to_weaken = self
                    .pcg
                    .place_capabilities
                    .owned_capabilities(place.local, self.ctxt)
                    .filter_map(|(p, k)| {
                        (place.is_prefix_of(p) && (k.is_exclusive() || k.is_shallow_exclusive()))
                            .then_some((p, *k))
                    })
                    .collect::<Vec<_>>();
                for (p, from_cap) in to_weaken {
                    let weaken = if obtain_type == ObtainType::ForStorageDead {
                        RepackOp::weaken_for_storage_dead(p, from_cap, CapabilityKind::Write)
                    } else {
                        RepackOp::weaken(p, from_cap, CapabilityKind::Write)
                    };
                    self.record_and_apply_action(PcgAction::Owned(OwnedPcgAction::new(
                        weaken, None,
                    )))?;
                }
            }
            tracing::debug!(
                "Collapsing owned places to {}",
                place.display_string(self.ctxt.bc_ctxt())
            );
            self.collapse_owned_places_and_lifetime_projections_to(
                place,
                collapse_cap,
                format!("Obtain {}", place.display_string(self.ctxt.bc_ctxt())),
                self.ctxt,
            )?;
            self.render_debug_graph(
                None,
                &format!(
                    "after step 2 (collapse owned places and lifetime projections to {})",
                    place.display_string(self.ctxt.bc_ctxt())
                ),
            );
        }

        // STEP 3
        if !obtain_cap.is_read() {
            tracing::debug!(
                "Obtain {:?} to place {} in phase {:?}",
                obtain_type,
                place.display_string(self.ctxt.bc_ctxt()),
                self.phase()
            );
            // It's possible that we want to obtain exclusive or write permission to
            // a field that we currently only have read access for. For example,
            // consider the following case:
            //
            // There is an existing shared borrow of (*c).f1
            // Therefore we have read permission to *c, (*c).f1, and (*c).f2
            // Then, we want to create a mutable borrow of (*c).f2
            // This requires obtaining exclusive permission to (*c).f2
            //
            // We can upgrade capability of (*c).f2 from R to E by downgrading
            // all other pre-and postfix places of (*c).f2 (in this case c will
            // be downgraded to W and *c to None). In the example, (*c).f2 is
            // actually the closest read ancestor, but this is not always the
            // case (e.g. if we wanted to obtain (*c).f2.f3 instead)
            //
            // This also labels rps and adds placeholder projections
            self.upgrade_closest_read_ancestor_to_exclusive_and_update_rps(place)?;
            self.render_debug_graph(None, "after step 3");
        }

        // STEP 4
        if obtain_cap.is_write() {
            // If this place is a reference or contains references, reborrows of
            // (postfixes of) place may have not yet expired, and therefore the borrowed
            // caps are still in the PCG.
            // This will remove them (since we're going to overwrite anyways)
            self.pcg
                .place_capabilities
                .remove_all_strict_postfixes(place, self.ctxt);
            self.render_debug_graph(None, "after step 4");
        }

        self.expand_to(place, obtain_type, self.ctxt)?;

        // The expansion may have created the lifetime projections of `place`,
        // which step 1 could not label yet: they hold the contents that the
        // write replaces.
        if obtain_cap.is_write() {
            self.record_and_apply_action(
                BorrowPcgAction::label_place_and_update_related_capabilities(
                    place,
                    self.prev_snapshot_location(),
                    LabelPlaceReason::Write,
                )
                .into(),
            )?;
        }

        if obtain_type == ObtainType::ForStorageDead
            && let Some(cap @ (CapabilityKind::Exclusive | CapabilityKind::ShallowExclusive)) =
                self.pcg.capability_of(place, self.ctxt)
        {
            // Temporary: mark as for_storage_dead until
            // https://github.com/prusti/pcg/issues/137 is resolved.
            self.record_and_apply_action(PcgAction::Owned(OwnedPcgAction::new(
                RepackOp::weaken_for_storage_dead(place, cap, CapabilityKind::Write),
                None,
            )))?;
        }

        self.render_debug_graph(None, "after step 5");

        Ok(())
    }
}

impl<'pcg, 'a: 'pcg, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx>> PlaceExpander<'a, 'tcx>
    for PlaceObtainer<'pcg, 'a, 'tcx, Ctxt>
{
    fn contains_owned_expansion_to(&self, target: Place<'tcx>) -> bool {
        self.pcg.owned[target.local]
            .expansions()
            .contains_expansion_to(target, self.ctxt)
    }

    fn borrows_graph(&self) -> &borrow_pcg::graph::BorrowsGraph<'tcx> {
        self.pcg.borrow.graph
    }

    fn path_conditions(&self) -> borrow_pcg::validity_conditions::ValidityConditions {
        self.pcg.borrow.validity_conditions.clone()
    }

    fn update_capabilities_for_borrow_expansion(
        &mut self,
        expansion: &BorrowPcgExpansion<'tcx>,
        block_type: BlockType,
        _ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> bool {
        self.pcg
            .place_capabilities
            .update_for_expansion(expansion, block_type, self.ctxt)
    }

    fn location(&self) -> mir::Location {
        self.location
    }

    fn update_capabilities_for_deref(
        &mut self,
        ref_place: Place<'tcx>,
        capability: CapabilityKind,
        _ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> bool {
        self.pcg
            .place_capabilities
            .update_for_deref(ref_place, capability, self.ctxt)
    }

    fn update_capabilities_for_exclusive_deref_of_expanded(
        &mut self,
        ref_place: Place<'tcx>,
    ) -> Result<(), PcgError> {
        if self
            .pcg
            .place_capabilities
            .get(ref_place, self.ctxt)
            .is_none()
        {
            self.record_and_apply_action(PcgAction::restore_capability(
                ref_place,
                CapabilityKind::ShallowExclusive,
                "snapshot the projections of an expanded dereference",
                self.ctxt,
            ))?;
        }
        Ok(())
    }

    fn capability_for_expand(
        &self,
        base_place: Place<'tcx>,
        obtain_type: ObtainType,
        ctxt: impl crate::utils::HasCompilerCtxt<'a, 'tcx>,
    ) -> CapabilityKind {
        let current_cap = if let Some(owned) = base_place.as_owned_place(ctxt) {
            self.pcg.owned.owned_capability(owned).unwrap()
        } else {
            self.pcg.place_capabilities.get(base_place, ctxt).unwrap()
        };
        obtain_type.capability_for_expand(base_place, current_cap, ctxt)
    }
}
