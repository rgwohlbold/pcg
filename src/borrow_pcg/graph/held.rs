use std::collections::hash_map;

use crate::{
    borrow_pcg::{
        borrow_pcg_edge::BorrowPcgEdge,
        borrow_pcg_expansion::BorrowPcgExpansion,
        edge::{
            borrow_flow::{BorrowFlowEdgeKind, OperandType, private::FutureEdgeKind},
            kind::{BorrowPcgEdgeKind, BorrowPcgEdgeType},
        },
        edge_data::{EdgeData, LabelNodePredicate, NodeReplacement},
        has_pcs_elem::{LabelNodeContext, SourceOrTarget},
        region_projection::{
            LifetimeProjection, LifetimeProjectionLabel, LocalLifetimeProjection,
            PcgLifetimeProjectionBase,
        },
        validity_conditions::{ValidityConditionOps, ValidityConditions},
    },
    pcg::{PcgNode, PcgNodeLike},
    utils::{
        DebugCtxt, HasCompilerCtxt, Place,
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
    fn on_label_lp(
        graph: &mut BorrowsGraph<'tcx, Self, VC>,
        predicate: &LabelNodePredicate<'tcx, P>,
        label: Option<LifetimeProjectionLabel>,
        ctxt: Ctxt,
    );
}

impl<'a, 'tcx: 'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt>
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

    fn on_label_lp(
        graph: &mut BorrowsGraph<'tcx, Self, ValidityConditions>,
        predicate: &LabelNodePredicate<'tcx, Place<'tcx>>,
        label: Option<LifetimeProjectionLabel>,
        ctxt: Ctxt,
    ) {
        graph.label_held_projections(predicate, label, ctxt);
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
}

impl<'tcx> BorrowsGraph<'tcx, BorrowPcgEdgeKind<'tcx>, ValidityConditions> {
    /// Whether removing `edge` should fold its lifetime-projection expansion
    /// parts back into its base: all parts must still be held, the base must
    /// not already be held (or `Future`), and an earlier-version base
    /// (`exp.base.label().is_some()`) is only folded when an upstream call,
    /// loop, or `InitialBorrows` demands it.
    ///
    /// Gating earlier-version bases on `is_demanded_by_abstraction` is
    /// necessary because PCG removes dead earlier-version expansions eagerly
    /// before other consumers in the same phase (`Unlabel ... FUTURE` for
    /// `FromBorrow`, `RemoveEdge(Borrow)` / `GiveBack`, or `Fold aggregate`)
    /// have consumed those parts; folding an undemanded earlier-version
    /// expansion would steal the part's permission from its real consumer or
    /// trap it in a dead snapshot that nothing unfolds.
    pub(crate) fn should_fold_on_remove<'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt>(
        &self,
        edge: &BorrowPcgEdgeKind<'tcx>,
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
        if exp.base.is_future() || self.is_held(exp.base) {
            return false;
        }
        if !exp.expansion().iter().all(|part| self.is_held(*part)) {
            return false;
        }
        exp.base.label().is_none() || self.is_demanded_by_abstraction(exp.base, ctxt)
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

    pub(crate) fn label_held_projections<'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt>(
        &mut self,
        predicate: &LabelNodePredicate<'tcx, Place<'tcx>>,
        label: Option<LifetimeProjectionLabel>,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        let mut replacements: HashSet<NodeReplacement<'tcx, Place<'tcx>>> = HashSet::default();
        let default_ctx = LabelNodeContext::new(
            SourceOrTarget::Target,
            BorrowPcgEdgeType::BorrowFlow {
                future_edge_kind: None,
            },
        );
        for &lp in self.held.keys() {
            if predicate.applies_to(lp.into(), default_ctx) {
                let to = lp.with_label(label, ctxt);
                if to != lp {
                    replacements.insert(NodeReplacement::new(lp.into(), to.into()));
                }
            }
        }
        if label.is_none() {
            for kind in self.edges.keys() {
                let (target, edge_ctx) = match kind {
                    BorrowPcgEdgeKind::BorrowFlow(flow)
                        if let BorrowFlowEdgeKind::Future(
                            fk @ (FutureEdgeKind::FromExpansion | FutureEdgeKind::FromBorrow),
                        ) = flow.kind() =>
                    {
                        (
                            Some(flow.short()),
                            LabelNodeContext::new(
                                SourceOrTarget::Target,
                                BorrowPcgEdgeType::BorrowFlow {
                                    future_edge_kind: Some(fk),
                                },
                            ),
                        )
                    }
                    BorrowPcgEdgeKind::Aggregate(aggregate) => (
                        Some(aggregate.target()),
                        LabelNodeContext::new(SourceOrTarget::Target, BorrowPcgEdgeType::Aggregate),
                    ),
                    _ => (None, default_ctx),
                };
                if let Some(to) = target
                    && to.label().is_none()
                {
                    let from = to.with_label(Some(LifetimeProjectionLabel::Future), ctxt);
                    if predicate.applies_to(from.into(), edge_ctx) {
                        replacements.insert(NodeReplacement::new(from.into(), to.into()));
                    }
                }
            }
        }
        self.rename_held(&replacements, ctxt);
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
                (replacement.from, replacement.to)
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
                            && matches!(
                                flow.kind(),
                                BorrowFlowEdgeKind::Future(
                                    FutureEdgeKind::FromExpansion | FutureEdgeKind::FromBorrow
                                )
                            ) =>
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

    pub(crate) fn update_held_for_fold_lp<'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt>(
        &mut self,
        edge: &BorrowPcgEdgeKind<'tcx>,
        vc: &ValidityConditions,
        ctxt: Ctxt,
    ) where
        'tcx: 'a,
    {
        match edge {
            BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(exp)) => {
                for &part in exp.expansion() {
                    self.remove_held(part);
                }
                self.insert_held(exp.base, vc.clone(), ctxt);
            }
            BorrowPcgEdgeKind::Aggregate(aggregate) => {
                let target = aggregate.target();
                if !target.is_future() {
                    for &src in aggregate.sources() {
                        if let Some(local_src) = to_local_lp(src) {
                            self.remove_held(local_src);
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
        Ctxt: Copy + HasCompilerCtxt<'a, 'tcx> + DebugCtxt,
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
                if self.remove_held(exp.base).is_none()
                    && matches!(exp.base.label(), Some(LifetimeProjectionLabel::Location(_)))
                {
                    // An expansion of a snapshot can be emitted before its base
                    // is labelled with that snapshot.
                    self.remove_held(exp.base.with_label(None, ctxt));
                }
                for &part in exp.expansion() {
                    self.insert_held(part, vc.clone(), ctxt);
                }
            }
            BorrowPcgEdgeKind::Aggregate(aggregate) => {
                self.remove_held(aggregate.target());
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
                BorrowFlowEdgeKind::Future(FutureEdgeKind::FromBorrow)
                    if !flow.short().is_future() =>
                {
                    if let Some(src) = to_local_lp(flow.long()) {
                        self.remove_held(src);
                    }
                    self.insert_held(flow.short(), vc.clone(), ctxt);
                }
                BorrowFlowEdgeKind::Assignment(data) => {
                    if !matches!(data.operand_type(), OperandType::Copy)
                        && let Some(src) = to_local_lp(flow.long())
                    {
                        self.remove_held(src);
                    }
                    self.insert_held(flow.short(), vc.clone(), ctxt);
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

fn is_behind_shared_ref<'a, 'tcx: 'a, Ctxt: Copy + HasCompilerCtxt<'a, 'tcx>>(
    lp: LocalLifetimeProjection<'tcx>,
    ctxt: Ctxt,
) -> bool {
    let place = lp.base().place();
    place.is_shared_ref(ctxt) || place.projects_shared_ref(ctxt)
}
