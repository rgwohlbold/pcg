use std::collections::hash_map;

use crate::{
    action::BorrowPcgAction,
    borrow_pcg::{
        action::LabelPlaceReason,
        borrow_pcg_edge::{BorrowPcgEdge, BorrowPcgEdgeLike},
        borrow_pcg_expansion::{BorrowPcgExpansion, internal::BorrowPcgExpansionData},
        edge::{
            borrow_flow::{BorrowFlowEdge, BorrowFlowEdgeKind, OperandType},
            kind::BorrowPcgEdgeKind,
        },
        edge_data::{EdgeData, NodeReplacement},
        has_pcs_elem::{LabelPlace, PlaceLabeller},
        region_projection::{
            LifetimeProjection, LifetimeProjectionLabel, LocalLifetimeProjection,
            PcgLifetimeProjectionBase,
        },
        validity_conditions::{ValidityConditionOps, ValidityConditions},
    },
    pcg::{PcgNode, PcgNodeLike, ctxt::HasSettings},
    pcg_validity_assert,
    utils::{
        CompilerCtxt, DebugCtxt, HasCompilerCtxt, Place,
        data_structures::{HashMap, HashSet},
    },
};

use super::BorrowsGraph;

pub(crate) trait HeldEdgeUpdate<'tcx, Ctxt, P, VC>: Sized {
    fn on_add_edge(&self, graph: &mut BorrowsGraph<'tcx, Self, VC>, vc: &VC, ctxt: Ctxt);
    fn on_remove_edge(&self, graph: &mut BorrowsGraph<'tcx, Self, VC>, vc: &VC, ctxt: Ctxt);
    fn on_fold_lp(&self, graph: &mut BorrowsGraph<'tcx, Self, VC>, vc: &VC, ctxt: Ctxt);
    fn on_unfold_lp(&self, graph: &mut BorrowsGraph<'tcx, Self, VC>, vc: &VC, ctxt: Ctxt);
    fn on_rename(
        graph: &mut BorrowsGraph<'tcx, Self, VC>,
        replacements: &HashSet<NodeReplacement<'tcx, P>>,
        ctxt: Ctxt,
    );
    /// The renames of the held lifetime projections that labelling `place`
    /// labels.
    fn held_labelled_with_place(
        graph: &BorrowsGraph<'tcx, Self, VC>,
        place: P,
        reason: LabelPlaceReason,
        labeller: &impl PlaceLabeller<'tcx, Ctxt, P>,
        ctxt: Ctxt,
    ) -> HashSet<NodeReplacement<'tcx, P>>;
}

impl<'a, 'tcx: 'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt + HasSettings<'a>>
    HeldEdgeUpdate<'tcx, Ctxt, Place<'tcx>, ValidityConditions> for BorrowPcgEdgeKind<'tcx>
{
    fn on_add_edge(
        &self,
        graph: &mut BorrowsGraph<'tcx, Self, ValidityConditions>,
        vc: &ValidityConditions,
        ctxt: Ctxt,
    ) {
        let edge = BorrowPcgEdge::new(self.clone(), vc.clone());
        graph.update_held_for_add_edge(&edge, ctxt);
    }

    fn on_remove_edge(
        &self,
        graph: &mut BorrowsGraph<'tcx, Self, ValidityConditions>,
        vc: &ValidityConditions,
        ctxt: Ctxt,
    ) {
        let edge = BorrowPcgEdge::new(self.clone(), vc.clone());
        graph.update_held_for_remove_edge(&edge, ctxt);
    }

    fn on_fold_lp(
        &self,
        graph: &mut BorrowsGraph<'tcx, Self, ValidityConditions>,
        vc: &ValidityConditions,
        ctxt: Ctxt,
    ) {
        graph.update_held_for_fold_lp(self, vc, ctxt);
    }

    fn on_unfold_lp(
        &self,
        graph: &mut BorrowsGraph<'tcx, Self, ValidityConditions>,
        vc: &ValidityConditions,
        ctxt: Ctxt,
    ) {
        graph.update_held_for_unfold_lp(self, vc, ctxt);
    }

    fn on_rename(
        graph: &mut BorrowsGraph<'tcx, Self, ValidityConditions>,
        replacements: &HashSet<NodeReplacement<'tcx, Place<'tcx>>>,
        ctxt: Ctxt,
    ) {
        graph.rename_held(replacements, ctxt);
    }

    fn held_labelled_with_place(
        graph: &BorrowsGraph<'tcx, Self, ValidityConditions>,
        place: Place<'tcx>,
        reason: LabelPlaceReason,
        labeller: &impl PlaceLabeller<'tcx, Ctxt>,
        ctxt: Ctxt,
    ) -> HashSet<NodeReplacement<'tcx>> {
        graph
            .held
            .keys()
            .filter(|lp| reason.applies_to_held(place, lp.base.place()))
            .filter_map(|lp| {
                let mut labelled = *lp;
                labelled
                    .label_place(labeller, ctxt)
                    .then(|| NodeReplacement::new(lp.to_pcg_node(ctxt), labelled.to_pcg_node(ctxt)))
            })
            .collect()
    }
}

fn insert_held_joining_conditions<'tcx, VC, Ctxt: Copy>(
    held: &mut HashMap<LocalLifetimeProjection<'tcx>, VC>,
    lp: LocalLifetimeProjection<'tcx>,
    vc: VC,
    ctxt: Ctxt,
) where
    VC: ValidityConditionOps<Ctxt>,
{
    if lp.is_future() {
        return;
    }
    match held.entry(lp) {
        hash_map::Entry::Occupied(mut existing) => {
            existing.get_mut().join(&vc, ctxt);
        }
        hash_map::Entry::Vacant(slot) => {
            slot.insert(vc);
        }
    }
}

fn to_local_lp<'tcx>(
    lp: LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx>>,
) -> Option<LocalLifetimeProjection<'tcx>> {
    Some(lp.with_base(lp.base().as_local_place()?))
}

impl<'tcx, EdgeKind, VC> BorrowsGraph<'tcx, EdgeKind, VC> {
    pub(crate) fn is_held(&self, lp: LocalLifetimeProjection<'tcx>) -> bool {
        self.held.contains_key(&lp)
    }

    pub(crate) fn insert_held<Ctxt: Copy>(
        &mut self,
        lp: LocalLifetimeProjection<'tcx>,
        vc: VC,
        ctxt: Ctxt,
    ) where
        VC: ValidityConditionOps<Ctxt>,
    {
        insert_held_joining_conditions(&mut self.held, lp, vc, ctxt);
    }

    pub(crate) fn remove_held(&mut self, lp: LocalLifetimeProjection<'tcx>) -> Option<VC> {
        self.held.remove(&lp)
    }

    pub(crate) fn move_held<Ctxt: Copy>(
        &mut self,
        from: LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx>>,
        to: LocalLifetimeProjection<'tcx>,
        vc: VC,
        ctxt: Ctxt,
    ) where
        VC: ValidityConditionOps<Ctxt>,
    {
        if let Some(from) = to_local_lp(from) {
            self.remove_held(from);
        }
        self.insert_held(to, vc, ctxt);
    }
}

impl<'tcx> BorrowsGraph<'tcx, BorrowPcgEdgeKind<'tcx>, ValidityConditions> {
    /// The actions that move the flows out of the parts of `expansion` to its
    /// base, so that the expansion can be collapsed while they remain, or
    /// `None` if it can't be. A part that is still held has only been copied or
    /// borrowed from as shared, which takes nothing that it has to get back.
    pub(crate) fn flows_to_move_on_collapse(
        &self,
        expansion: &BorrowPcgExpansionData<LocalLifetimeProjection<'tcx>>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Option<Vec<BorrowPcgAction<'tcx>>> {
        let mut moves = Vec::new();
        for part in expansion.expansion() {
            if !self.is_held(*part) {
                return None;
            }
            for edge in self.edges_blocking(PcgNode::LifetimeProjection(part.rebase()), ctxt) {
                let BorrowPcgEdgeKind::BorrowFlow(flow) = edge.kind else {
                    return None;
                };
                if flow.future_edge_kind().is_some() {
                    return None;
                }
                let moved = BorrowFlowEdge::new(expansion.base.rebase(), flow.short(), flow.kind());
                moves.push(BorrowPcgAction::replace_edge(
                    edge.to_owned_edge(),
                    BorrowPcgEdge::new(moved.into(), edge.conditions.clone()),
                    "collapse: move a flow out of a part to the base",
                ));
            }
        }
        Some(moves)
    }

    /// Whether removing `edge` should fold its lifetime-projection expansion
    /// parts back into its base. The parts of a current base always are, and
    /// the fold asserts that they are held. A `Future` base is never folded.
    /// An earlier-version base (`exp.base.label().is_some()`) is folded if all
    /// parts are still held, since they may have been given back another way,
    /// and it is demanded: by an upstream call, loop, or `InitialBorrows`, or
    /// because the parts are `returned_by_wand`, i.e. a removed call's wand
    /// gave them back and the cleanup passes them on from the base to the
    /// lender.
    ///
    /// Gating earlier-version bases on `is_demanded_by_abstraction` is
    /// necessary because PCG removes dead earlier-version expansions eagerly
    /// before other consumers in the same phase (`Unlabel ... FUTURE` for
    /// `FromBorrow`, `RemoveEdge(Borrow)` / `GiveBack`, or `Fold aggregate`)
    /// have consumed those parts; folding an undemanded earlier-version
    /// expansion would steal the part's permission from its real consumer or
    /// trap it in a dead snapshot that nothing unfolds. This depends on the
    /// order of the removals in a phase rather than only on what is held, so it
    /// should go once the consumers of a part run before its expansion is
    /// removed.
    pub(crate) fn should_fold_on_remove<'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt>(
        &self,
        edge: &BorrowPcgEdgeKind<'tcx>,
        returned_by_wand: bool,
        ctxt: Ctxt,
    ) -> bool
    where
        'tcx: 'a,
    {
        let BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(exp)) =
            edge
        else {
            return false;
        };
        if exp.base.is_future() {
            return false;
        }
        exp.base.label().is_none()
            || exp.expansion().iter().all(|part| self.is_held(*part))
                && (returned_by_wand || self.is_demanded_by_abstraction(exp.base, ctxt))
    }

    /// Whether `node` holds contents demanded by an upstream call (`Coupled`),
    /// loop (`Abstraction`), or caller (`InitialBorrows`), following expansions
    /// and assignments.
    fn is_demanded_by_abstraction<'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt>(
        &self,
        node: LocalLifetimeProjection<'tcx>,
        ctxt: Ctxt,
    ) -> bool
    where
        'tcx: 'a,
    {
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

    /// Whether removing `edge` should unfold an aggregate's target lifetime
    /// projection back into its operand sources because the target is still held.
    pub(crate) fn should_unfold_on_remove(&self, edge: &BorrowPcgEdgeKind<'tcx>) -> bool {
        matches!(
            edge,
            BorrowPcgEdgeKind::Aggregate(aggregate) if self.is_held(aggregate.target())
        )
    }

    pub(crate) fn merge_held<'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx>>(
        &mut self,
        other: &Self,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        for (&lp, vc) in &other.held {
            insert_held_joining_conditions(&mut self.held, lp, vc.clone(), ctxt);
        }
    }

    pub(crate) fn rename_held<'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt>(
        &mut self,
        replacements: &HashSet<NodeReplacement<'tcx, Place<'tcx>>>,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        let mut moved: Vec<(LocalLifetimeProjection<'tcx>, ValidityConditions)> = Vec::new();
        let mut made_current: Vec<(LocalLifetimeProjection<'tcx>, LocalLifetimeProjection<'tcx>)> =
            Vec::new();

        for replacement in replacements {
            let (PcgNode::LifetimeProjection(from), PcgNode::LifetimeProjection(to)) =
                (replacement.from(), replacement.to())
            else {
                continue;
            };
            let (Some(from), Some(to)) = (to_local_lp(from), to_local_lp(to)) else {
                continue;
            };
            if from == to {
                continue;
            }
            if let Some(vc) = self.held.remove(&from) {
                moved.push((to, vc));
            }
            if from.label() == Some(LifetimeProjectionLabel::Future) && to.label().is_none() {
                made_current.push((from, to));
            }
        }

        for (to, vc) in moved {
            insert_held_joining_conditions(&mut self.held, to, vc, ctxt);
        }

        // When a `Future` lifetime projection becomes current, any `FromExpansion`,
        // `FromBorrow`, or `Aggregate` edges targeting it move permissions from
        // their sources into the newly-current projection.
        for (_from, to) in made_current {
            let mut consumed_sources = Vec::new();
            let mut target_vcs = Vec::new();
            for (kind, vc) in &self.edges {
                match kind {
                    BorrowPcgEdgeKind::BorrowFlow(flow)
                        if flow.short() == to
                            && (flow.kind().is_future_from_expansion()
                                || flow.kind().is_future_from_borrow()) =>
                    {
                        if let Some(src) = to_local_lp(flow.long()) {
                            consumed_sources.push(src);
                        }
                        target_vcs.push(vc.clone());
                    }
                    BorrowPcgEdgeKind::Aggregate(aggregate) if aggregate.target() == to => {
                        for &src in aggregate.sources() {
                            if let Some(local_src) = to_local_lp(src) {
                                consumed_sources.push(local_src);
                            }
                        }
                        target_vcs.push(vc.clone());
                    }
                    _ => {}
                }
            }
            for src in consumed_sources {
                self.held.remove(&src);
            }
            for vc in target_vcs {
                insert_held_joining_conditions(&mut self.held, to, vc, ctxt);
            }
        }
    }

    pub(crate) fn update_held_for_fold_lp<
        'a,
        Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt + HasSettings<'a>,
    >(
        &mut self,
        edge: &BorrowPcgEdgeKind<'tcx>,
        vc: &ValidityConditions,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        match edge {
            BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(exp)) => {
                let base_held = self.held.get(&exp.base).cloned();
                for &part in exp.expansion() {
                    let part_held = self.remove_held(part);
                    // After a join, the base can be held on one path and the
                    // parts on another.
                    if let (Some(base_held), Some(part_held)) = (&base_held, &part_held) {
                        pcg_validity_assert!(
                            base_held.excludes(part_held) || is_behind_shared_ref(exp.base, ctxt),
                            [ctxt],
                            "FoldLifetimeProjection base already held: {:?} in {exp:?}",
                            exp.base
                        );
                    }
                    let removed = part_held.is_some();
                    pcg_validity_assert!(
                        removed || is_behind_shared_ref(part, ctxt),
                        [ctxt],
                        "FoldLifetimeProjection part not held: {part:?} in {exp:?}"
                    );
                }
                self.insert_held(exp.base, vc.clone(), ctxt);
            }
            BorrowPcgEdgeKind::Aggregate(aggregate) => {
                let target = aggregate.target();
                if !target.is_future() {
                    for &src in aggregate.sources() {
                        if let Some(local_src) = to_local_lp(src) {
                            let removed = self.remove_held(local_src).is_some();
                            pcg_validity_assert!(
                                removed || is_behind_shared_ref(local_src, ctxt),
                                [ctxt],
                                "FoldLifetimeProjection aggregate source not held: {local_src:?} in {aggregate:?}"
                            );
                        }
                    }
                    self.insert_held(target, vc.clone(), ctxt);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn update_held_for_unfold_lp<
        'a,
        Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt + HasSettings<'a>,
    >(
        &mut self,
        edge: &BorrowPcgEdgeKind<'tcx>,
        vc: &ValidityConditions,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        match edge {
            BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(exp)) => {
                let mut removed = self.remove_held(exp.base).is_some();
                if !removed
                    && matches!(exp.base.label(), Some(LifetimeProjectionLabel::Location(_)))
                {
                    // An expansion of a snapshot can be emitted before its base
                    // is labelled with that snapshot.
                    removed = self.remove_held(exp.base.with_label(None, ctxt)).is_some();
                }
                pcg_validity_assert!(
                    removed || is_behind_shared_ref(exp.base, ctxt),
                    [ctxt],
                    "UnfoldLifetimeProjection base not held: {:?} in {exp:?}",
                    exp.base
                );
                for &part in exp.expansion() {
                    self.insert_held(part, vc.clone(), ctxt);
                }
            }
            BorrowPcgEdgeKind::Aggregate(aggregate) => {
                let removed = self.remove_held(aggregate.target()).is_some();
                pcg_validity_assert!(
                    removed || is_behind_shared_ref(aggregate.target(), ctxt),
                    [ctxt],
                    "UnfoldLifetimeProjection aggregate target not held: {:?} in {aggregate:?}",
                    aggregate.target()
                );
                for &src in aggregate.sources() {
                    if let Some(local_src) = to_local_lp(src) {
                        self.insert_held(local_src, vc.clone(), ctxt);
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn update_held_for_add_edge<'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt>(
        &mut self,
        edge: &BorrowPcgEdge<'tcx>,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        let vc = edge.conditions();
        match edge.kind() {
            BorrowPcgEdgeKind::Borrow(borrow) => {
                if borrow.is_mut() {
                    self.insert_held(borrow.assigned_lifetime_projection(ctxt), vc.clone(), ctxt);
                }
            }
            BorrowPcgEdgeKind::BorrowFlow(flow) => match flow.kind() {
                BorrowFlowEdgeKind::InitialBorrows => {
                    self.insert_held(flow.short(), vc.clone(), ctxt);
                }
                BorrowFlowEdgeKind::BorrowOutlives {
                    regions_equal: true,
                } => {
                    // Shared borrows do not take exclusive permissions from the lender.
                    if !is_behind_shared_ref(flow.short(), ctxt) {
                        if let Some(src) = to_local_lp(flow.long()) {
                            self.remove_held(src);
                        }
                        self.insert_held(flow.short(), vc.clone(), ctxt);
                    }
                }
                kind if kind.is_future_from_borrow() && !flow.short().is_future() => {
                    if let Some(src) = to_local_lp(flow.long()) {
                        self.remove_held(src);
                    }
                    self.insert_held(flow.short(), vc.clone(), ctxt);
                }
                BorrowFlowEdgeKind::Assignment(data) => {
                    if matches!(data.operand_type(), OperandType::Copy) {
                        self.insert_held(flow.short(), vc.clone(), ctxt);
                    } else if data.passes_contents() {
                        self.move_held(flow.long(), flow.short(), vc.clone(), ctxt);
                    }
                }
                _ => {}
            },
            BorrowPcgEdgeKind::Deref(deref) => {
                if !is_behind_shared_ref(deref.blocked_lifetime_projection, ctxt) {
                    self.remove_held(deref.blocked_lifetime_projection);
                }
            }
            BorrowPcgEdgeKind::Coupled(_) | BorrowPcgEdgeKind::Abstraction(_) => {
                for node in edge.kind().blocked_nodes(ctxt) {
                    if let PcgNode::LifetimeProjection(lp) = node
                        && let Some(local_lp) = to_local_lp(lp)
                    {
                        self.remove_held(local_lp);
                    }
                }
                for node in edge.kind().blocked_by_nodes(ctxt) {
                    if let PcgNode::LifetimeProjection(lp) = node {
                        self.insert_held(lp, vc.clone(), ctxt);
                    }
                }
            }
            BorrowPcgEdgeKind::BorrowPcgExpansion(_)
            | BorrowPcgEdgeKind::Aggregate(_)
            | BorrowPcgEdgeKind::Delegation(_)
            | BorrowPcgEdgeKind::RawPtrDeref(_) => {}
        }
    }

    pub(crate) fn update_held_for_remove_edge<
        'a,
        Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt,
    >(
        &mut self,
        edge: &BorrowPcgEdge<'tcx>,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        let vc = edge.conditions();
        match edge.kind() {
            BorrowPcgEdgeKind::Borrow(_) => {
                for node in edge.kind().blocked_by_nodes(ctxt) {
                    if let PcgNode::LifetimeProjection(lp) = node {
                        self.remove_held(lp);
                    }
                }
            }
            BorrowPcgEdgeKind::Deref(deref) => {
                // If the dereferenced reference's lifetime also appears in its
                // referent (e.g. `&'a mut T<'a>`), the projection is unfolded
                // by a `LifetimeProjection` expansion and returns via folding
                // that expansion or `FromExpansion`, not via `Deref` removal.
                let deref_region = deref.blocked_lifetime_projection.region(ctxt);
                let referent_has_region = deref
                    .deref_place()
                    .place()
                    .generalized_lifetimes(ctxt)
                    .raw
                    .contains(&deref_region);
                if !is_behind_shared_ref(deref.blocked_lifetime_projection, ctxt)
                    && !referent_has_region
                {
                    self.insert_held(deref.blocked_lifetime_projection, vc.clone(), ctxt);
                }
            }
            BorrowPcgEdgeKind::Coupled(_) | BorrowPcgEdgeKind::Abstraction(_) => {
                for node in edge.kind().blocked_by_nodes(ctxt) {
                    if let PcgNode::LifetimeProjection(lp) = node {
                        self.remove_held(lp);
                    }
                }
                for node in edge.kind().blocked_nodes(ctxt) {
                    if let PcgNode::LifetimeProjection(lp) = node
                        && let Some(local_lp) = to_local_lp(lp)
                    {
                        self.insert_held(local_lp, vc.clone(), ctxt);
                    }
                }
            }
            BorrowPcgEdgeKind::BorrowFlow(flow) => {
                if let BorrowFlowEdgeKind::Assignment(data) = flow.kind()
                    && !matches!(data.operand_type(), OperandType::Copy)
                    && data.passes_contents()
                    && self.remove_held(flow.short()).is_some()
                    && let Some(src) = to_local_lp(flow.long())
                {
                    self.insert_held(src, vc.clone(), ctxt);
                }
            }
            BorrowPcgEdgeKind::BorrowPcgExpansion(_)
            | BorrowPcgEdgeKind::Aggregate(_)
            | BorrowPcgEdgeKind::Delegation(_)
            | BorrowPcgEdgeKind::RawPtrDeref(_) => {}
        }
    }
}

pub(crate) fn is_behind_shared_ref<'a, 'tcx: 'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx>>(
    lp: LocalLifetimeProjection<'tcx>,
    ctxt: Ctxt,
) -> bool {
    let place = lp.base().place();
    place.is_shared_ref(ctxt) || place.projects_shared_ref(ctxt)
}
