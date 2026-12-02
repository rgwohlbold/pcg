pub(crate) mod expand;

use std::marker::PhantomData;

use crate::{
    HasSettings,
    action::{AppliedActions, BorrowPcgAction, OwnedPcgAction, PcgAction},
    borrow_pcg::{
        GeneralizedLifetime,
        action::LabelPlaceReason,
        borrow_pcg_edge::{BorrowPcgEdge, BorrowPcgEdgeLike},
        borrow_pcg_expansion::BorrowPcgExpansion,
        edge::{
            aggregate::AggregateEdge,
            borrow::BorrowEdge,
            kind::{BorrowPcgEdgeKind, BorrowPcgEdgeType},
        },
        edge_data::LabelNodePredicate,
        has_pcs_elem::{LabelNodeContext, SetLabel, SourceOrTarget},
        region_projection::{LifetimeProjectionLabel, LocalLifetimeProjection},
        state::BorrowStateMutRef,
    },
    error::PcgError,
    r#loop::PlaceUsageType,
    owned_pcg::{LocalExpansions, RepackCollapse, RepackGuide, RepackOp},
    pcg::{
        CapabilityKind, LabelPlaceConditionally, PcgMutRef, PcgNode, PcgRefLike,
        ctxt::AnalysisCtxt,
        place_capabilities::{PlaceCapabilities, PlaceCapabilitiesReader},
    },
    pcg_validity_assert,
    rustc_interface::middle::mir,
    utils::{
        CompilerCtxt, DataflowCtxt, DebugCtxt, DebugImgcat, HasBorrowCheckerCtxt, HasCompilerCtxt,
        LocalMutationIsAllowed, Place, SnapshotLocation, data_structures::HashSet,
        display::DisplayWithCompilerCtxt, maybe_old::MaybeLabelledPlace,
    },
};

pub(crate) struct PlaceObtainer<'state, 'a, 'tcx, Ctxt = AnalysisCtxt<'a, 'tcx>> {
    pub(crate) pcg: PcgMutRef<'state, 'tcx>,
    pub(crate) ctxt: Ctxt,
    pub(crate) actions: Option<&'state mut AppliedActions<'tcx>>,
    pub(crate) location: mir::Location,
    pub(crate) prev_snapshot_location: SnapshotLocation,
    pub(crate) _marker: PhantomData<&'a ()>,
}

impl<'a, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx>> RenderDebugGraph
    for PlaceObtainer<'_, 'a, 'tcx, Ctxt>
{
    #[cfg(feature = "visualization")]
    fn render_debug_graph(&self, debug_imgcat: Option<DebugImgcat>, comment: &str) {
        self.pcg.as_ref().render_debug_graph(
            self.location(),
            debug_imgcat,
            comment,
            self.ctxt.bc_ctxt(),
        );
    }
}

impl<Ctxt> HasSnapshotLocation for PlaceObtainer<'_, '_, '_, Ctxt> {
    fn prev_snapshot_location(&self) -> SnapshotLocation {
        self.prev_snapshot_location
    }
}

impl<'state, 'tcx, Ctxt> PlaceObtainer<'state, '_, 'tcx, Ctxt> {
    pub(crate) fn location(&self) -> mir::Location {
        self.location
    }

    pub(crate) fn new(
        pcg: PcgMutRef<'state, 'tcx>,
        actions: Option<&'state mut AppliedActions<'tcx>>,
        ctxt: Ctxt,
        location: mir::Location,
        prev_snapshot_location: SnapshotLocation,
    ) -> Self {
        Self {
            pcg,
            ctxt,
            actions,
            location,
            prev_snapshot_location,
            _marker: PhantomData,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ObtainType {
    ForStorageDead,
    Capability(CapabilityKind),
    TwoPhaseExpand,
    LoopInvariant {
        is_blocked: bool,
        usage_type: PlaceUsageType,
    },
}

impl ObtainType {
    /// The capability to use when generating expand annotations.
    ///
    /// If the expansion is for a place e.g. `x.f` where `x` currently has
    /// Exclusive capability, and the obtain is for Write capability, then
    /// expansion will have Exclusive capability (subsequently a Weaken
    /// annotation will be generated for the target place to downgrade it from
    /// Exclusive to Write). This ensures that other fields of `x` retain their
    /// Exclusive capability.
    ///
    /// Otherwise, the capability for the expansion is the same as the
    /// capability for the [`ObtainType`].
    pub(crate) fn capability_for_expand<'a, 'tcx>(
        self,
        place: Place<'tcx>,
        current_cap: CapabilityKind,
        ctxt: impl HasCompilerCtxt<'a, 'tcx>,
    ) -> CapabilityKind
    where
        'tcx: 'a,
    {
        if self == ObtainType::Capability(CapabilityKind::Write) && current_cap.is_exclusive() {
            CapabilityKind::Exclusive
        } else {
            self.capability(place, ctxt)
        }
    }
    pub(crate) fn capability<'a, 'tcx>(
        self,
        place: Place<'tcx>,
        ctxt: impl HasCompilerCtxt<'a, 'tcx>,
    ) -> CapabilityKind
    where
        'tcx: 'a,
    {
        match self {
            ObtainType::ForStorageDead => CapabilityKind::Write,
            ObtainType::Capability(cap) => cap,
            ObtainType::TwoPhaseExpand => CapabilityKind::Read,
            ObtainType::LoopInvariant {
                is_blocked: _,
                usage_type,
            } => {
                if usage_type == PlaceUsageType::Read
                    || place.is_shared_ref(ctxt)
                    || place.projects_shared_ref(ctxt)
                {
                    CapabilityKind::Read
                } else {
                    CapabilityKind::Exclusive
                }
            }
        }
    }

    /// Whether obtaining `place` should label its lifetime projections, i.e.
    /// whether the obtained capability may be used to modify `place`.
    pub(crate) fn should_label_rp<'a, 'tcx>(
        self,
        place: Place<'tcx>,
        ctxt: impl HasCompilerCtxt<'a, 'tcx>,
    ) -> bool
    where
        'tcx: 'a,
    {
        match self {
            ObtainType::TwoPhaseExpand => true,
            _ if self.capability(place, ctxt).is_read() => false,
            ObtainType::LoopInvariant { .. } => {
                place.is_mutable(LocalMutationIsAllowed::Yes, ctxt).is_ok()
            }
            ObtainType::ForStorageDead | ObtainType::Capability(_) => true,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LabelForLifetimeProjection {
    NewLabelAtCurrentLocation(SnapshotLocation),
    ExistingLabelOfTwoPhaseReservation(SnapshotLocation),
    NoLabel,
}

use LabelForLifetimeProjection::{
    ExistingLabelOfTwoPhaseReservation, NewLabelAtCurrentLocation, NoLabel,
};
impl LabelForLifetimeProjection {
    fn label(self) -> Option<SnapshotLocation> {
        match self {
            NewLabelAtCurrentLocation(label) | ExistingLabelOfTwoPhaseReservation(label) => {
                Some(label)
            }
            NoLabel => None,
        }
    }
}

// TODO: The edges that are added here could just be part of the collapse "action" probably
pub(crate) trait PlaceCollapser<'a, 'tcx: 'a>:
    HasSnapshotLocation + ActionApplier<'tcx>
{
    fn get_local_expansions(&self, local: mir::Local) -> &LocalExpansions<'tcx>;

    fn borrows_state(&mut self) -> BorrowStateMutRef<'_, 'tcx>;

    fn capabilities(&mut self) -> &mut PlaceCapabilities<'tcx>;

    fn leaf_places(&self, ctxt: CompilerCtxt<'a, 'tcx>) -> HashSet<Place<'tcx>>;

    /// Owned places that are blocked by an edge in the borrow PCG.
    fn blocked_owned_places(&self, ctxt: CompilerCtxt<'a, 'tcx>) -> HashSet<Place<'tcx>>;

    fn restore_capability_to_leaf_places(
        &mut self,
        parent_place: Option<Place<'tcx>>,
        can_restore_exclusive: impl Fn(Place<'tcx>) -> bool,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> Result<(), PcgError> {
        let mut leaf_places = self.leaf_places(ctxt.bc_ctxt());
        tracing::debug!(
            "Leaf places: {}",
            leaf_places.display_string(ctxt.bc_ctxt())
        );
        leaf_places.retain(|p| {
            self.capabilities().get(*p, ctxt) == Some(CapabilityKind::Read)
                && can_restore_exclusive(*p)
                && !p.projects_shared_ref(ctxt)
                && p.parent_place()
                    .is_none_or(|parent| self.capabilities().get(parent, ctxt).is_none())
        });
        tracing::debug!(
            "Restoring capability to leaf places: {}",
            leaf_places.display_string(ctxt.bc_ctxt())
        );
        for place in leaf_places {
            if let Some(parent_place) = parent_place
                && !parent_place.is_prefix_of(place)
            {
                continue;
            }
            let action = PcgAction::restore_capability(
                place,
                CapabilityKind::Exclusive,
                "restore capability to leaf place",
                ctxt,
            );
            self.apply_action(action)?;
        }
        Ok(())
    }

    /// Collapses owned places and performs appropriate updates to lifetime projections.
    fn collapse_owned_places_and_lifetime_projections_to(
        &mut self,
        place: Place<'tcx>,
        capability: CapabilityKind,
        context: String,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>,
    ) -> Result<(), PcgError> {
        let to_collapse = self
            .get_local_expansions(place.local)
            .places_to_collapse_for_obtain_of(place, ctxt);
        // Collapsing a place removes its strict descendants from the owned
        // PCG, which would leave any borrow-PCG edge blocking such a
        // descendant referring to a place that is no longer there. Read
        // capability doesn't require the expansion to be collapsed, and
        // therefore we downgrade the expansion to read instead. For the other
        // capabilities the borrow checker guarantees that no descendant is
        // blocked.
        let blocked_places = if capability.is_read() {
            self.blocked_owned_places(ctxt.bc_ctxt())
        } else {
            HashSet::default()
        };
        let (to_collapse, to_downgrade): (Vec<_>, Vec<_>) = to_collapse
            .into_iter()
            .partition(|p| !blocked_places.iter().any(|b| p.is_strict_prefix_of(*b)));
        tracing::debug!(
            "To obtain {}, will collapse {} and downgrade the expansions of {}",
            place.display_string(ctxt.ctxt()),
            to_collapse.display_string(ctxt.ctxt()),
            to_downgrade.display_string(ctxt.ctxt())
        );
        for place in to_collapse {
            let expansions = self
                .get_local_expansions(place.local)
                .expansions_from(place)
                .cloned()
                .collect::<Vec<_>>();
            for pe in expansions {
                self.apply_action(PcgAction::Owned(OwnedPcgAction::new(
                    RepackOp::Collapse(RepackCollapse::new(place, capability, pe.guide())),
                    Some(context.clone().into()),
                )))?;
                for rp in place.lifetime_projections(ctxt) {
                    let rest = match pe.guide() {
                        Some(guide) if guide.is_partial() => {
                            self.remove_partial_lifetime_projection_expansion(rp.into(), guide)?
                        }
                        _ => None,
                    };
                    if !capability.is_exclusive() {
                        self.remove_unchanged_lifetime_projection_expansion(
                            rp.into(),
                            pe.guide(),
                            ctxt,
                        )?;
                        continue;
                    }
                    let rp_expansion: Vec<LocalLifetimeProjection<'tcx>> = place
                        .expansion_places(&pe.expansion, ctxt)
                        .unwrap()
                        .into_iter()
                        .flat_map(|ep| {
                            ep.lifetime_projections(ctxt)
                                .into_iter()
                                .filter(|erp| {
                                    erp.region::<GeneralizedLifetime<'tcx>, _>(ctxt.ctxt())
                                        == rp.region::<GeneralizedLifetime<'tcx>, _>(ctxt.ctxt())
                                })
                                .map(Into::into)
                                .collect::<Vec<_>>()
                        })
                        .collect();
                    let rp: LocalLifetimeProjection<'tcx> = rp.into();
                    // An expansion that labelled `rp` added its future node,
                    // which the parts and, after a partial write, the labelled
                    // `rp` holding the rest flow into: the collapse makes it
                    // the current version. The parts' places end here, so
                    // their nodes are labelled first, as for an aggregate.
                    let future: LocalLifetimeProjection<'tcx> = rp.with_placeholder_label(ctxt);
                    if self.borrows_state().graph.contains(future, ctxt.bc_ctxt()) {
                        self.hold_borrows_of_parts(place, rp, &rp_expansion, ctxt)?;
                        for node in &rp_expansion {
                            if let Some(place) = node.base.as_current_place() {
                                let labeller = SetLabel(self.prev_snapshot_location());
                                self.borrows_state().graph.label_place(
                                    (*place).into(),
                                    LabelPlaceReason::Collapse,
                                    &labeller,
                                    ctxt,
                                );
                            }
                        }
                        self.apply_action(
                            BorrowPcgAction::label_lifetime_projection(
                                LabelNodePredicate::equals_lifetime_projection(future),
                                None,
                                "collapse: the future node becomes current",
                            )
                            .into(),
                        )?;
                        continue;
                    }
                    // Otherwise `rp` was not labelled by the expansion. A
                    // projection that is still the unlabelled base of its
                    // expansion, and whose parts get nothing but what the
                    // expansion gives them, was not changed through the
                    // expansion, so the parts need not be aggregated into it.
                    // If a part was changed on another path to here, the
                    // projection's unchanged version is snapshotted, and the
                    // parts make up the current one.
                    let graph = &self.borrows_state().graph;
                    let is_expansion_of_rp = |kind: &BorrowPcgEdgeKind<'tcx>| {
                        matches!(
                            kind,
                            BorrowPcgEdgeKind::BorrowPcgExpansion(
                                BorrowPcgExpansion::LifetimeProjection(expansion)
                            ) if expansion.base == rp
                        )
                    };
                    let still_expanded = graph.edges().any(|edge| is_expansion_of_rp(edge.kind));
                    let changed_elsewhere = still_expanded
                        && rp_expansion.iter().any(|part| {
                            graph
                                .edges_blocked_by(
                                    PcgNode::LifetimeProjection(*part),
                                    ctxt.bc_ctxt(),
                                )
                                .any(|edge| !is_expansion_of_rp(edge.kind))
                        });
                    if changed_elsewhere {
                        self.apply_action(
                            BorrowPcgAction::label_lifetime_projection(
                                LabelNodePredicate::equals_lifetime_projection(rp),
                                Some(self.prev_snapshot_location().into()),
                                "collapse: snapshot the projection unchanged on some paths",
                            )
                            .into(),
                        )?;
                    }
                    if !still_expanded || changed_elsewhere {
                        self.create_aggregate_lifetime_projections(rp, rest, &rp_expansion, ctxt)?;
                    } else {
                        self.remove_unchanged_lifetime_projection_expansion(rp, pe.guide(), ctxt)?;
                    }
                }
            }
        }

        for place in to_downgrade {
            self.downgrade_expansion_to_read(place, ctxt)?;
        }

        Ok(())
    }

    /// Gives `place` read capability, downgrading the capabilities of the
    /// places in its expansion to read.
    ///
    /// This is how read capability is obtained for a place that cannot have
    /// its expansion collapsed, because one of its descendants is blocked by
    /// an edge in the borrow PCG.
    fn downgrade_expansion_to_read(
        &mut self,
        place: Place<'tcx>,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>,
    ) -> Result<(), PcgError> {
        let descendants = self
            .get_local_expansions(place.local)
            .all_descendants_of(place, ctxt);
        for descendant in descendants {
            let Some(cap) = self.capabilities().get(descendant, ctxt) else {
                continue;
            };
            if cap == CapabilityKind::Read {
                continue;
            }
            pcg_validity_assert!(
                cap == CapabilityKind::Exclusive,
                [ctxt],
                "Cannot downgrade capability {:?} of {} to read",
                cap,
                descendant.display_string(ctxt.ctxt())
            );
            self.apply_action(
                BorrowPcgAction::weaken(
                    descendant,
                    cap,
                    Some(CapabilityKind::Read),
                    "downgrade expansion to read",
                )
                .into(),
            )?;
        }
        let place_cap = self.capabilities().get(place, ctxt);
        if place_cap != Some(CapabilityKind::Read) {
            pcg_validity_assert!(
                place_cap.is_none(),
                [ctxt],
                "Cannot give read capability to {}: it has capability {:?}",
                place.display_string(ctxt.ctxt()),
                place_cap
            );
            self.apply_action(PcgAction::restore_capability(
                place,
                CapabilityKind::Read,
                "downgrade expansion to read",
                ctxt,
            ))?;
        }
        Ok(())
    }

    /// Removes the expansion of the unlabelled lifetime projection `rp` by the
    /// parts of a collapsed place with `guide` if nothing but the expansion is
    /// attached to the parts: then `rp` was not changed through the expansion
    /// and still holds what the parts do, so the expansion records nothing.
    fn remove_unchanged_lifetime_projection_expansion<Ctxt: HasBorrowCheckerCtxt<'a, 'tcx>>(
        &mut self,
        rp: LocalLifetimeProjection<'tcx>,
        guide: Option<RepackGuide>,
        ctxt: Ctxt,
    ) -> Result<(), PcgError> {
        let graph = &self.borrows_state().graph;
        let edges = graph
            .edges()
            .filter(|edge| {
                let BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
                    expansion,
                )) = edge.kind
                else {
                    return false;
                };
                expansion.base == rp
                    && expansion.guide == guide
                    && expansion.expansion.iter().all(|part| {
                        graph
                            .edges_blocking(
                                PcgNode::LifetimeProjection(part.rebase()),
                                ctxt.bc_ctxt(),
                            )
                            .next()
                            .is_none()
                            && graph
                                .edges_blocked_by(
                                    PcgNode::LifetimeProjection(*part),
                                    ctxt.bc_ctxt(),
                                )
                                .all(|other| other.kind == edge.kind)
                    })
            })
            .map(BorrowPcgEdgeLike::to_owned_edge)
            .collect::<Vec<_>>();
        for edge in edges {
            self.apply_action(
                BorrowPcgAction::remove_edge(edge, "collapse: the expansion records nothing")
                    .into(),
            )?;
        }
        Ok(())
    }

    /// Before the collapse of `place` ends its parts' places and makes the
    /// future node of `rp` current: moves the mutable borrows whose reference
    /// is in `place`'s value to `rp`, held by `place`, as for an aggregate.
    /// These are the borrows held by a place whose node is in `parts`, the
    /// parts' nodes of `rp`'s lifetime, and those held by an earlier version
    /// from which the expansions lead to the reference through an earlier
    /// version of `rp` and then a node of `parts`, an unchanged part. A
    /// borrow assigned to a part itself, e.g. by `p.f = &mut x`, stays.
    /// Holding it would have a later move of `place` take it along, and with
    /// it the edge by which the moved value passes on what else it holds.
    fn hold_borrows_of_parts<Ctxt: HasBorrowCheckerCtxt<'a, 'tcx>>(
        &mut self,
        place: Place<'tcx>,
        rp: LocalLifetimeProjection<'tcx>,
        parts: &[LocalLifetimeProjection<'tcx>],
        ctxt: Ctxt,
    ) -> Result<(), PcgError> {
        let graph = &self.borrows_state().graph;
        // The part of the expansion of `node` toward `reference`.
        let part_toward = |node: LocalLifetimeProjection<'tcx>, reference: Place<'tcx>| {
            graph.edges().find_map(|edge| match edge.kind {
                BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
                    expansion,
                )) if expansion.base == node => expansion
                    .expansion
                    .iter()
                    .find(|part| part.base.place().is_prefix_of(reference))
                    .copied(),
                _ => None,
            })
        };
        let in_value = |borrow: &BorrowEdge<'tcx>| {
            let MaybeLabelledPlace::Current(reference) = borrow.assigned_ref() else {
                return false;
            };
            // A place holds only the references in its fields, not those
            // behind a reference it is.
            if !place.is_strict_prefix_of(reference)
                || reference.projection[place.projection.len()..]
                    .contains(&mir::ProjectionElem::Deref)
            {
                return false;
            }
            let mut node = borrow.assigned_lifetime_projection(ctxt.bc_ctxt());
            if parts.contains(&node) {
                return borrow.holder().is_some();
            }
            loop {
                let MaybeLabelledPlace::Current(base) = node.base else {
                    return false;
                };
                if !base.is_prefix_of(place)
                    || !matches!(node.label(), Some(LifetimeProjectionLabel::Location(_)))
                {
                    return false;
                }
                let Some(part) = part_toward(node, reference) else {
                    return false;
                };
                if base == place {
                    return node.region_idx == rp.region_idx && parts.contains(&part);
                }
                node = part;
            }
        };
        let borrows = graph
            .edges()
            .filter_map(|edge| match edge.kind {
                BorrowPcgEdgeKind::Borrow(borrow) if borrow.is_mut() && in_value(borrow) => {
                    Some((borrow.clone(), edge.conditions.clone()))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        for (borrow, conditions) in borrows {
            // The reference with the types of `place`'s parts, whose regions
            // its lifetime projections are of.
            let mut reference = place;
            for elem in &borrow.assigned_ref().place().projection[place.projection.len()..] {
                reference = reference.project_deeper(*elem, ctxt.bc_ctxt())?;
            }
            let held = borrow.reassigned(reference.into(), Some(place.into()));
            self.apply_action(
                BorrowPcgAction::remove_edge(
                    BorrowPcgEdge::new(borrow.into(), conditions.clone()),
                    "collapse: the place holds the borrows of its parts",
                )
                .into(),
            )?;
            self.apply_action(
                BorrowPcgAction::add_edge(
                    BorrowPcgEdge::new(held.into(), conditions),
                    "collapse: the place holds the borrows of its parts",
                )
                .into(),
            )?;
        }
        Ok(())
    }

    /// Removes the expansion of `rp` by a part of its place with `guide` whose
    /// contents were overwritten, which is kept until the place's expansion is
    /// collapsed. Returns the expansion's base if it is labelled: `rp`'s
    /// contents before the write, which hold the rest of the place.
    fn remove_partial_lifetime_projection_expansion(
        &mut self,
        rp: LocalLifetimeProjection<'tcx>,
        guide: RepackGuide,
    ) -> Result<Option<LocalLifetimeProjection<'tcx>>, PcgError> {
        let edges = self
            .borrows_state()
            .graph
            .edges()
            .filter(|edge| {
                matches!(
                    edge.kind,
                    BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
                        expansion
                    )) if expansion.guide == Some(guide)
                        && expansion.base.base == rp.base
                        && expansion.base.region_idx == rp.region_idx
                        && expansion.expansion.iter().all(|node| node.base.is_old())
                )
            })
            .map(BorrowPcgEdgeLike::to_owned_edge)
            .collect::<Vec<_>>();
        let mut rest = None;
        for edge in edges {
            if let BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) = edge.kind()
                && let PcgNode::LifetimeProjection(base) = expansion.base()
                && base.label().is_some()
            {
                rest = Some(base);
            }
            self.apply_action(
                BorrowPcgAction::remove_edge(edge, "collapse of a partial expansion").into(),
            )?;
        }
        Ok(rest)
    }

    /// Only for owned places. `rest` holds the contents of `base` that the
    /// `expansion`, an expansion by a part of the place, does not.
    fn create_aggregate_lifetime_projections<
        Ctxt: HasBorrowCheckerCtxt<'a, 'tcx> + DebugCtxt + HasSettings<'a>,
    >(
        &mut self,
        base: LocalLifetimeProjection<'tcx>,
        rest: Option<LocalLifetimeProjection<'tcx>>,
        expansion: &[LocalLifetimeProjection<'tcx>],
        ctxt: Ctxt,
    ) -> Result<(), PcgError> {
        let mut sources = rest
            .into_iter()
            .map(|rest| (rest.into(), None))
            .collect::<Vec<_>>();
        for node in expansion {
            if let Some(place) = node.base.as_current_place() {
                let labeller = SetLabel(self.prev_snapshot_location());
                self.borrows_state().graph.label_place(
                    (*place).into(),
                    LabelPlaceReason::Collapse,
                    &labeller,
                    ctxt,
                );
                let mut node = *node;
                let mut replacements = HashSet::default();
                node.label_place_conditionally(
                    &mut replacements,
                    &LabelNodePredicate::PlaceEquals((*place).into()),
                    &labeller,
                    LabelNodeContext::new(SourceOrTarget::Source, BorrowPcgEdgeType::Aggregate),
                    ctxt.bc_ctxt(),
                );
                sources.push((node.into(), None));
            }
        }
        if !sources.is_empty() {
            let edge = BorrowPcgEdge::new(
                AggregateEdge::new(sources, None, base).into(),
                self.borrows_state().validity_conditions.clone(),
            );
            self.apply_action(
                BorrowPcgAction::add_edge(edge, "create_aggregate_lifetime_projections").into(),
            )?;
        }
        Ok(())
    }
}

pub(crate) trait ActionApplier<'tcx> {
    fn apply_action(&mut self, action: PcgAction<'tcx>) -> Result<(), PcgError>;
}

pub(crate) trait HasSnapshotLocation {
    /// The snapshot location to use when e.g. moving out a place. Before
    /// performing such an action on a place, we would first update references
    /// to the place to use the version that is *labelled* with the location
    /// returned by this function (indicating that it refers to the value in the
    /// place before the action).
    fn prev_snapshot_location(&self) -> SnapshotLocation;
}

pub(crate) trait RenderDebugGraph {
    #[cfg(feature = "visualization")]
    fn render_debug_graph(&self, debug_imgcat: Option<DebugImgcat>, comment: &str);

    #[cfg(not(feature = "visualization"))]
    fn render_debug_graph(&self, debug_imgcat: Option<DebugImgcat>, comment: &str) {}
}
