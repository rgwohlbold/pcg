use crate::{
    action::PcgAction,
    borrow_pcg::state::{BorrowStateMutRef, BorrowsStateLike},
    error::PcgError,
    owned_pcg::{LocalExpansions, RepackOp, join::data::JoinOwnedData},
    pcg::{
        CompilerCtxtWithSettings,
        obtain::{ActionApplier, HasSnapshotLocation, PlaceCollapser},
        place_capabilities::PlaceCapabilities,
    },
    rustc_interface::middle::mir,
    utils::{
        CompilerCtxt, HasBorrowCheckerCtxt, Place, SnapshotLocation, data_structures::HashSet,
    },
};

pub(crate) type JoinCtxt<'a, 'tcx> = CompilerCtxtWithSettings<'a, 'tcx>;

pub(crate) struct JoinObtainer<'pcg: 'exp, 'exp, 'slf, 'a, 'tcx> {
    pub(crate) ctxt: JoinCtxt<'a, 'tcx>,
    pub(crate) data: &'slf mut JoinOwnedData<'a, 'pcg, 'tcx, &'exp mut LocalExpansions<'tcx>>,
    pub(crate) actions: Vec<RepackOp<'tcx>>,
}

impl HasSnapshotLocation for JoinObtainer<'_, '_, '_, '_, '_> {
    fn prev_snapshot_location(&self) -> SnapshotLocation {
        self.data.snapshot_location
    }
}

impl<'tcx> ActionApplier<'tcx> for JoinObtainer<'_, '_, '_, '_, 'tcx> {
    fn apply_action(&mut self, action: PcgAction<'tcx>) -> Result<(), PcgError> {
        match action {
            PcgAction::Borrow(mut action) => {
                if let crate::borrow_pcg::action::BorrowPcgActionKind::RemoveEdge { edge } =
                    &action.kind
                {
                    if self
                        .data
                        .borrows
                        .graph()
                        .should_fold_on_remove(edge.kind(), self.ctxt.bc_ctxt())
                    {
                        let mut fold = crate::action::BorrowPcgAction::fold_lifetime_projection(
                            edge.clone(),
                            "join: fold lifetime projection",
                        );
                        self.data.borrows.apply_action(
                            &mut fold,
                            self.data.capabilities,
                            self.ctxt,
                        );
                    } else if self
                        .data
                        .borrows
                        .graph()
                        .should_unfold_on_remove(edge.kind())
                    {
                        let mut unfold = crate::action::BorrowPcgAction::unfold_lifetime_projection(
                            edge.clone(),
                            "join: unfold lifetime projection",
                        );
                        self.data.borrows.apply_action(
                            &mut unfold,
                            self.data.capabilities,
                            self.ctxt,
                        );
                    }
                }
                let moves = self
                    .data
                    .borrows
                    .graph()
                    .held_borrow_moves(&action.kind, self.ctxt.bc_ctxt());
                for mut moved in moves {
                    self.data
                        .borrows
                        .apply_action(&mut moved, self.data.capabilities, self.ctxt);
                }
                let result =
                    self.data
                        .borrows
                        .apply_action(&mut action, self.data.capabilities, self.ctxt);
                if result.changed
                    && let crate::borrow_pcg::action::BorrowPcgActionKind::AddEdge { edge } =
                        &action.kind
                {
                    match edge.kind() {
                        crate::borrow_pcg::edge::kind::BorrowPcgEdgeKind::BorrowPcgExpansion(
                            crate::borrow_pcg::borrow_pcg_expansion::BorrowPcgExpansion::LifetimeProjection(exp),
                        ) if !exp.base.is_future() => {
                            let mut unfold =
                                crate::action::BorrowPcgAction::unfold_lifetime_projection(
                                    edge.clone(),
                                    "join: unfold lifetime projection",
                                );
                            self.data.borrows.apply_action(
                                &mut unfold,
                                self.data.capabilities,
                                self.ctxt,
                            );
                        }
                        crate::borrow_pcg::edge::kind::BorrowPcgEdgeKind::Aggregate(agg)
                            if !agg.target().is_future() =>
                        {
                            let mut fold =
                                crate::action::BorrowPcgAction::fold_lifetime_projection(
                                    edge.clone(),
                                    "join: fold lifetime projection",
                                );
                            self.data.borrows.apply_action(
                                &mut fold,
                                self.data.capabilities,
                                self.ctxt,
                            );
                        }
                        _ => {}
                    }
                }
            }
            PcgAction::Owned(action) => match action.kind {
                RepackOp::Collapse(collapse) => {
                    self.data.owned.perform_collapse_action(
                        collapse,
                        self.data.capabilities,
                        self.ctxt,
                    );
                    self.actions.push(action.kind);
                }
                RepackOp::RegainLoanedCapability(regained_capability) => {
                    self.data.capabilities.regain_loaned_capability(
                        regained_capability.place,
                        regained_capability.capability,
                        self.data.borrows.as_mut_ref(),
                        self.ctxt,
                    );
                    self.actions.push(action.kind);
                }
                _ => unreachable!(),
            },
        }
        Ok(())
    }
}

impl<'a, 'tcx> PlaceCollapser<'a, 'tcx> for JoinObtainer<'_, '_, '_, 'a, 'tcx> {
    fn get_local_expansions(&self, _local: mir::Local) -> &LocalExpansions<'tcx> {
        self.data.owned
    }

    fn borrows_state(&mut self) -> BorrowStateMutRef<'_, 'tcx> {
        self.data.borrows.into()
    }

    fn capabilities(&mut self) -> &mut PlaceCapabilities<'tcx> {
        self.data.capabilities
    }

    /// Owned leaf places that are not borrowed.
    fn leaf_places(&self, ctxt: CompilerCtxt<'a, 'tcx>) -> HashSet<Place<'tcx>> {
        let owned_places = self.blocked_owned_places(ctxt);
        self.data
            .owned
            .leaf_places(ctxt)
            .into_iter()
            .map(Into::into)
            .filter(|p| !owned_places.contains(p))
            .collect()
    }

    fn blocked_owned_places(&self, ctxt: CompilerCtxt<'a, 'tcx>) -> HashSet<Place<'tcx>> {
        self.data.borrows.graph().owned_places(ctxt)
    }
}
