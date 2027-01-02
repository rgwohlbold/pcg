use super::PcgVisitor;
use crate::{
    action::BorrowPcgAction,
    borrow_pcg::{
        GeneralizedLifetime,
        borrow_pcg_edge::{BorrowPcgEdge, LocalNode},
        borrow_pcg_expansion::BorrowPcgExpansion,
        edge::{
            aggregate::AggregateEdge,
            borrow_flow::{
                AssignmentData, BorrowFlowEdge, BorrowFlowEdgeKind, CastData, OperandType,
                private::FutureEdgeKind,
            },
            delegation::DelegationEdge,
            kind::BorrowPcgEdgeKind,
        },
        edge_data::{EdgeData, LabelNodePredicate},
        region_projection::{
            HasTy, LifetimeProjection, LocalLifetimeProjection, PcgLifetimeProjectionBase,
            PcgLifetimeProjectionLike, PlaceOrConst,
        },
    },
    pcg::{
        CapabilityKind, EvalStmtPhase, PcgNode, PcgRefLike,
        obtain::{ActionApplier, HasSnapshotLocation, expand::PlaceExpander},
        place_capabilities::PlaceCapabilitiesInterface,
    },
    rustc_interface::{
        FieldIdx,
        middle::{
            mir::{self, CastKind, Operand, Rvalue},
            ty,
        },
    },
    utils::Place,
};

use crate::utils::{
    AnalysisLocation, DataflowCtxt, SnapshotLocation, data_structures::HashSet,
    maybe_old::MaybeLabelledPlace,
};

use super::{PcgError, PcgUnsupportedError};

/// A mutable borrow that moves along with the value holding it, with its edge
/// before and after the move.
pub(super) struct MovedBorrow<'tcx> {
    old: BorrowPcgEdge<'tcx>,
    new: BorrowPcgEdge<'tcx>,
    /// The lifetime projections of the value's old place that hold the borrow.
    passed_on: [Option<LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx>>>; 2],
}

impl<'tcx> MovedBorrow<'tcx> {
    pub(super) fn is_passed_on(
        &self,
        source: LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx>>,
    ) -> bool {
        self.passed_on.contains(&Some(source))
    }
}

impl<'a, 'tcx: 'a, Ctxt: DataflowCtxt<'a, 'tcx>> PcgVisitor<'_, 'a, 'tcx, Ctxt> {
    /// The label that should be used when referencing (after `PostOperands`), the
    /// value at the place before the move.
    pub(crate) fn pre_operand_move_label(&self) -> SnapshotLocation {
        SnapshotLocation::Before(AnalysisLocation::new(
            self.location(),
            EvalStmtPhase::PostOperands,
        ))
    }

    /// The maybe-labelled place to use to reference the value of an operand after
    /// the `PostOperands` phase. If the operand was copied, the place is returned
    /// as-is. If the operand was moved, the place is returned with the label of
    /// the value before the move.
    pub(crate) fn maybe_labelled_operand(
        &self,
        operand: &Operand<'tcx>,
    ) -> PlaceOrConst<'tcx, MaybeLabelledPlace<'tcx>> {
        match operand {
            Operand::Copy(place) => PlaceOrConst::Place((*place).into()),
            Operand::Move(place) => PlaceOrConst::Place(MaybeLabelledPlace::new(
                (*place).into(),
                Some(self.pre_operand_move_label()),
            )),
            Operand::Constant(const_) => PlaceOrConst::Const(const_.const_),
            #[allow(unreachable_patterns)]
            _ => todo!(),
        }
    }

    pub(crate) fn assign_post_main(
        &mut self,
        target: Place<'tcx>,
        rvalue: &Rvalue<'tcx>,
    ) -> Result<(), PcgError> {
        let ctxt = self.ctxt;

        // If `target` is a reference, then the dereferenced place technically
        // still retains its capabilities. However, because we currently only
        // keep capabilities for non-labelled places, we remove all the capabilities
        // to everything postfix of `target`.
        //
        // We should change this logic once we start keeping capabilities for
        // labelled places.
        if target.is_ref(ctxt) {
            self.pcg
                .place_capabilities
                .remove_all_postfixes(target, ctxt);
        }

        self.pcg
            .place_capabilities
            .insert(target, CapabilityKind::Exclusive, self.ctxt);
        match rvalue {
            Rvalue::Aggregate(
                box (mir::AggregateKind::Adt(..)
                | mir::AggregateKind::Tuple
                | mir::AggregateKind::Array(..)
                | mir::AggregateKind::Closure(..)),
                fields,
            ) => {
                let target: Place<'tcx> = (*target).into();
                let mut sources = Vec::new();
                for (operand_index, field) in fields.iter().enumerate() {
                    let operand_place: Place<'tcx> = if let Some(place) = field.place() {
                        place.into()
                    } else {
                        continue;
                    };
                    let maybe_labelled = self.maybe_labelled_operand(field);
                    for source_proj in operand_place.lifetime_projections(self.ctxt) {
                        sources.push((source_proj.with_base(maybe_labelled), operand_index));
                    }
                }
                let Rvalue::Aggregate(box kind, _) = rvalue else {
                    unreachable!()
                };
                let variant = match kind {
                    mir::AggregateKind::Adt(def_id, variant, ..)
                        if ctxt.tcx().adt_def(*def_id).is_enum() =>
                    {
                        Some(*variant)
                    }
                    _ => None,
                };
                let mut moved_along = Vec::new();
                for (operand_index, field) in fields.iter().enumerate() {
                    if let Operand::Move(moved) = field
                        && let Some(into) =
                            self.aggregate_operand_place(kind, target, operand_index)
                    {
                        moved_along.extend(self.borrows_moved_along(
                            (*moved).into(),
                            into,
                            Some(target),
                        ));
                    }
                }
                self.connect_aggregate(kind, &sources, variant, target, &moved_along)?;
                self.move_borrows_along(moved_along)?;
            }
            Rvalue::Use(operand, ..) => {
                let p = operand.place();
                if let Some(p) = p {
                    let p: Place = p.into();
                    if p.ty(self.ctxt).ty.is_raw_ptr() {
                        let p = p.with_inherent_region(self.ctxt).project_deref(self.ctxt);
                        let node = PcgNode::from(p);
                        let edges = self
                            .pcg
                            .borrows_graph()
                            .edges_blocked_by(node, self.ctxt.bc_ctxt());
                        let alias_edges = edges
                            .into_iter()
                            .filter_map(|e| match e.kind {
                                BorrowPcgEdgeKind::Delegation(de) => Some(de),
                                _ => None,
                            })
                            .collect::<Vec<_>>();
                        if !alias_edges.is_empty() {
                            self.record_and_apply_action(
                                BorrowPcgAction::add_edge(
                                    BorrowPcgEdge::new(
                                        DelegationEdge {
                                            rawptr_place: target.project_deref(ctxt).into(),
                                            aliased_place: alias_edges[0].aliased_place,
                                        }
                                        .into(),
                                        self.pcg.borrow.validity_conditions.clone(),
                                    ),
                                    "assign_post_main",
                                )
                                .into(),
                            )?;
                            return Ok(());
                        }
                    }
                }
                let moved_along = match operand {
                    Operand::Move(moved) => self.borrows_moved_along((*moved).into(), target, None),
                    _ => Vec::new(),
                };
                self.assignment_projections(operand, target, None, &moved_along)?;
                self.move_borrows_along(moved_along)?;
            }
            Rvalue::Cast(kind, operand, ty) => {
                if let CastKind::PtrToPtr = kind {
                    let p = operand.place().unwrap();
                    let p: Place = p.into();
                    let p = p.with_inherent_region(self.ctxt).project_deref(self.ctxt);
                    let edges = self.pcg.borrows_graph().edges_blocked_by(p.into(), ctxt);
                    let alies_edges = edges
                        .into_iter()
                        .filter_map(|e| match e.kind {
                            BorrowPcgEdgeKind::Delegation(de) => Some(de),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    if !alies_edges.is_empty() {
                        assert_eq!(alies_edges.len(), 1);
                        self.record_and_apply_action(
                            BorrowPcgAction::add_edge(
                                BorrowPcgEdge::new(
                                    DelegationEdge {
                                        rawptr_place: target.project_deref(ctxt).into(),
                                        aliased_place: alies_edges[0].aliased_place,
                                    }
                                    .into(),
                                    self.pcg.borrow.validity_conditions.clone(),
                                ),
                                "assign_post_main",
                            )
                            .into(),
                        )?;
                    }
                } else {
                    self.assignment_projections(
                        operand,
                        target,
                        Some(CastData::new(*kind, *ty)),
                        &[],
                    )?;
                }
            }
            Rvalue::Ref(borrow_region, kind, blocked_place) => {
                let blocked_place: Place<'tcx> = (*blocked_place).into();
                let blocked_place = blocked_place.with_inherent_region(self.ctxt);
                if !target.ty(self.ctxt).ty.is_ref() {
                    return Err(PcgError::unsupported(
                        PcgUnsupportedError::AssignBorrowToNonReferenceType,
                    ));
                }
                if matches!(kind, mir::BorrowKind::Fake(_)) {
                    return Ok(());
                }
                self.pcg.borrow.add_borrow(
                    blocked_place,
                    target,
                    *kind,
                    self.location(),
                    *borrow_region,
                    &mut self.pcg.place_capabilities,
                    self.ctxt,
                );
                self.label_lifetime_projections_for_borrow(blocked_place, target, *kind)?;
            }
            Rvalue::RawPtr(kind, p) if !kind.is_fake() => {
                let p: Place<'tcx> = (*p).into();
                let p = p.with_inherent_region(self.ctxt);
                self.record_and_apply_action(
                    BorrowPcgAction::add_edge(
                        BorrowPcgEdge::new(
                            DelegationEdge {
                                rawptr_place: target.project_deref(ctxt).into(),
                                aliased_place: p.into(),
                            }
                            .into(),
                            self.pcg.borrow.validity_conditions.clone(),
                        ),
                        "assign_post_main",
                    )
                    .into(),
                )?;
            }
            Rvalue::Repeat(..) => {
                for target_proj in target.lifetime_projections(self.ctxt) {
                    self.record_and_apply_action(
                        BorrowPcgAction::fold_lifetime_projection(
                            BorrowPcgEdge::new(
                                AggregateEdge::new(Vec::new(), None, target_proj.into()).into(),
                                self.pcg.borrow.validity_conditions.clone(),
                            ),
                            "assign_repeat: fold empty lifetime projection",
                        )
                        .into(),
                    )?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// The place that the value of the operand at `index` of an aggregate
    /// of `kind` assigned to `target` is in: its field of `target`, of the
    /// variant for an enum. `None` for the element of an array or a union's
    /// field.
    pub(super) fn aggregate_operand_place(
        &self,
        kind: &mir::AggregateKind<'tcx>,
        target: Place<'tcx>,
        index: usize,
    ) -> Option<Place<'tcx>> {
        let ctxt = self.ctxt;
        let base = match kind {
            mir::AggregateKind::Adt(def_id, variant, _, _, None) => {
                let def = ctxt.tcx().adt_def(*def_id);
                if def.is_union() {
                    return None;
                }
                if def.is_enum() {
                    target
                        .project_deeper(
                            mir::ProjectionElem::Downcast(
                                Some(def.variant(*variant).name),
                                *variant,
                            ),
                            ctxt,
                        )
                        .ok()?
                } else {
                    target
                }
            }
            mir::AggregateKind::Tuple | mir::AggregateKind::Closure(..) => target,
            _ => return None,
        };
        // `project_deeper` takes the field's type from the base's.
        base.project_deeper(
            mir::ProjectionElem::Field(FieldIdx::from_usize(index), ctxt.tcx().types.unit),
            ctxt,
        )
        .ok()
    }

    /// The mutable borrows that the value of `moved` holds, which move along with
    /// the value that a move puts into `into`: the borrows assigned to `moved`
    /// if it is a reference, those held by `moved`, and those whose reference
    /// is in `moved`, a part of their holder. Their assigned reference is
    /// rebased from `moved` onto `into`; their holder becomes `holder` (the
    /// aggregate whose operand `moved` is), or else `into` if the reference
    /// is a part of it. What the borrows gave out moved on with the value, so it
    /// is the place that now holds it that gives it back when they expire.
    ///
    /// Such a borrow is given back directly by the new place, so the lifetime
    /// projections in its `passed_on` get no edge into the new place, which would
    /// give the borrow back a second time.
    fn borrows_moved_along(
        &self,
        moved: Place<'tcx>,
        into: Place<'tcx>,
        holder: Option<Place<'tcx>>,
    ) -> Vec<MovedBorrow<'tcx>> {
        let ctxt = self.ctxt;
        let labelled = MaybeLabelledPlace::new(moved, Some(self.pre_operand_move_label()));
        let borrows = self
            .pcg
            .borrows_graph()
            .edges()
            .filter_map(|edge| match edge.kind {
                BorrowPcgEdgeKind::Borrow(borrow)
                    if borrow.is_mut()
                        && (borrow.blocking_place() == labelled
                        || matches!(
                            (borrow.holder(), borrow.assigned_ref()),
                            (
                                Some(MaybeLabelledPlace::Current(holder)),
                                MaybeLabelledPlace::Current(assigned),
                            ) if holder.is_strict_prefix_of(moved) && moved.is_prefix_of(assigned)
                        )) =>
                {
                    Some((borrow.clone(), edge.conditions.clone()))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut moved_along = Vec::new();
        for (borrow, conditions) in borrows {
            let mut assigned = into;
            for elem in &borrow.assigned_ref().place().projection[moved.projection.len()..] {
                let Ok(deeper) = assigned.project_deeper(*elem, ctxt) else {
                    return moved_along;
                };
                assigned = deeper;
            }
            let new_holder = holder.or((assigned != into).then_some(into));
            let redirected = borrow.reassigned(assigned.into(), new_holder.map(Into::into));
            let old_projection = borrow
                .assigned_lifetime_projection(ctxt)
                .to_pcg_lifetime_projection();
            // The moved place's projection of the reference's region; its others keep flowing.
            let ty::TyKind::Ref(region, _, _) = borrow.assigned_ref().place().rust_ty(ctxt).kind()
            else {
                continue;
            };
            let moved_projection =
                LifetimeProjection::new(labelled, GeneralizedLifetime::from(*region), None, ctxt)
                    .map(PcgLifetimeProjectionLike::to_pcg_lifetime_projection);
            // A place whose projection holds more than borrows, e.g. what the
            // caller lent through another field, passes all of it on together:
            // the borrow stays with the moved place, whose projection keeps
            // flowing into the new one.
            if holder.is_none()
                && assigned != into
                && borrow.holder().is_some()
                && let Some(moved_node) = LifetimeProjection::new(
                    labelled,
                    GeneralizedLifetime::from(*region),
                    None,
                    ctxt,
                )
                && self.holds_more_than_borrows(moved_node)
            {
                continue;
            }
            moved_along.push(MovedBorrow {
                old: BorrowPcgEdge::new(borrow.into(), conditions.clone()),
                new: BorrowPcgEdge::new(redirected.into(), conditions),
                passed_on: [Some(old_projection), moved_projection],
            });
        }
        moved_along
    }

    fn move_borrows_along(&mut self, borrows: Vec<MovedBorrow<'tcx>>) -> Result<(), PcgError> {
        for MovedBorrow { old, new, .. } in borrows {
            self.record_and_apply_action(
                BorrowPcgAction::replace_edge(old, new, "redirect borrows of moved value").into(),
            )?;
        }
        Ok(())
    }

    /// Whether `node` holds anything but the referents of mutable borrows, e.g.
    /// what the caller lent through a field. What an earlier version or a
    /// part that was joined into `node` holds, `node` holds too.
    fn holds_more_than_borrows(&self, node: LocalLifetimeProjection<'tcx>) -> bool {
        let ctxt = self.ctxt.bc_ctxt();
        let graph = self.pcg.borrows_graph();
        let mut todo: Vec<LocalNode<'tcx>> = vec![PcgNode::LifetimeProjection(node)];
        let mut seen = HashSet::default();
        while let Some(node) = todo.pop() {
            if !seen.insert(node) {
                continue;
            }
            for edge in graph.edges_blocked_by(node, ctxt) {
                match edge.kind {
                    BorrowPcgEdgeKind::Borrow(borrow) if borrow.is_mut() => {}
                    BorrowPcgEdgeKind::BorrowFlow(flow)
                        if matches!(flow.kind(), BorrowFlowEdgeKind::Future(_)) =>
                    {
                        todo.extend(
                            edge.kind
                                .blocked_nodes(ctxt)
                                .filter_map(|n| n.as_local_node()),
                        );
                    }
                    BorrowPcgEdgeKind::BorrowPcgExpansion(
                        BorrowPcgExpansion::LifetimeProjection(_),
                    ) => {
                        todo.extend(
                            edge.kind
                                .blocked_nodes(ctxt)
                                .filter_map(|n| n.as_local_node()),
                        );
                    }
                    _ => return true,
                }
            }
        }
        false
    }

    fn assignment_projections(
        &mut self,
        operand: &Operand<'tcx>,
        target_place: Place<'tcx>,
        cast_data: Option<CastData<'tcx>>,
        moved_along: &[MovedBorrow<'tcx>],
    ) -> Result<(), PcgError> {
        let (source_projections, operand_type) = match operand {
            Operand::Move(place) | Operand::Copy(place) => {
                let operand_type = if matches!(operand, Operand::Move(_)) {
                    OperandType::Move
                } else {
                    OperandType::Copy
                };
                let place_label = matches!(operand_type, OperandType::Move)
                    .then(|| self.pre_operand_move_label());
                let place: Place<'tcx> = (*place).into();
                let place = place.with_inherent_region(self.ctxt);
                (
                    PlaceOrConst::Place(MaybeLabelledPlace::new(place, place_label))
                        .generalized_lifetime_projections(self.ctxt),
                    operand_type,
                )
            }
            Operand::Constant(const_) => (
                PlaceOrConst::Const(const_.const_).generalized_lifetime_projections(self.ctxt),
                OperandType::Const,
            ),
            #[allow(unreachable_patterns)]
            _ => return Ok(()),
        };
        for source_proj in source_projections {
            self.connect_outliving_projections(
                source_proj,
                target_place,
                moved_along,
                |passes_contents| {
                    BorrowFlowEdgeKind::Assignment(AssignmentData::new(
                        operand_type,
                        cast_data,
                        passes_contents,
                    ))
                },
            )?;
        }
        Ok(())
    }

    fn label_lifetime_projections_for_borrow(
        &mut self,
        blocked_place: Place<'tcx>,
        target: Place<'tcx>,
        kind: mir::BorrowKind,
    ) -> Result<(), PcgError> {
        let ctxt = self.ctxt;
        for source_proj in blocked_place.lifetime_projections(self.ctxt) {
            let mut obtainer = self.place_obtainer();
            let source_proj = if kind.mutability().is_mut() {
                let label = obtainer.prev_snapshot_location();
                obtainer.apply_action(
                    BorrowPcgAction::label_lifetime_projection(
                        LabelNodePredicate::postfix_lifetime_projection(source_proj.into()),
                        Some(label.into()),
                        "Label region projections of newly borrowed place",
                    )
                    .into(),
                )?;
                source_proj.with_label(Some(label.into()), self.ctxt)
            } else {
                source_proj.with_label(
                    obtainer
                        .label_for_shared_expansion_of_rp(source_proj, obtainer.ctxt)
                        .map(Into::into),
                    self.ctxt,
                )
            };
            let source_region: GeneralizedLifetime<'tcx> = source_proj.region(self.ctxt.ctxt());
            let mut nested_ref_mut_targets = vec![];
            for target_proj in target.lifetime_projections(self.ctxt) {
                let target_region: GeneralizedLifetime<'tcx> = target_proj.region(self.ctxt.ctxt());
                if self.ctxt.bc().outlives_generalized(
                    source_region,
                    target_region,
                    self.location(),
                ) {
                    let regions_equal = self.ctxt.bc().same_region_generalized(
                        source_region,
                        target_region,
                        self.location(),
                    );
                    self.record_and_apply_action(
                        BorrowPcgAction::add_edge(
                            BorrowPcgEdge::new(
                                BorrowFlowEdge::new(
                                    source_proj.into(),
                                    target_proj.into(),
                                    BorrowFlowEdgeKind::BorrowOutlives { regions_equal },
                                )
                                .into(),
                                self.pcg.borrow.validity_conditions.clone(),
                            ),
                            "assign_post_main",
                        )
                        .into(),
                    )?;
                    if regions_equal && kind.mutability().is_mut() {
                        nested_ref_mut_targets.push(target_proj.into());
                    }
                }
            }
            self.place_obtainer().add_and_update_placeholder_edges(
                source_proj.into(),
                &nested_ref_mut_targets,
                FutureEdgeKind::FromBorrow,
                "assign",
                ctxt,
            )?;
            if !nested_ref_mut_targets.is_empty() {
                let source_proj = source_proj.into();
                self.place_obtainer().redirect_target_of_aggregate_edges(
                    source_proj,
                    source_proj.with_placeholder_label(ctxt),
                    ctxt,
                )?;
            }
        }
        Ok(())
    }
}
