use std::collections::hash_map;

use crate::{
    borrow_pcg::{
        borrow_pcg_edge::BorrowPcgEdge,
        borrow_pcg_expansion::BorrowPcgExpansion,
        edge::{
            borrow_flow::{BorrowFlowEdgeKind, OperandType},
            kind::BorrowPcgEdgeKind,
        },
        edge_data::{EdgeData, NodeReplacement},
        region_projection::{
            LifetimeProjection, LifetimeProjectionLabel, LocalLifetimeProjection,
            PcgLifetimeProjectionBase,
        },
        validity_conditions::{ValidityConditionOps, ValidityConditions},
    },
    pcg::PcgNode,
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
    /// parts back into its base: all parts must still be held and the base must
    /// not already be held (or `Future`).
    pub(crate) fn should_fold_on_remove(&self, edge: &BorrowPcgEdgeKind<'tcx>) -> bool {
        let BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(exp)) =
            edge
        else {
            return false;
        };
        !exp.base.is_future()
            && !self.is_held(exp.base)
            && exp.expansion().iter().all(|part| self.is_held(*part))
    }

    /// Whether removing `edge` should unfold a lifetime projection back into
    /// its source(s) because the target/short projection is still held.
    pub(crate) fn should_unfold_on_remove(&self, edge: &BorrowPcgEdgeKind<'tcx>) -> bool {
        match edge {
            BorrowPcgEdgeKind::Aggregate(aggregate) => self.is_held(aggregate.target()),
            BorrowPcgEdgeKind::BorrowFlow(flow)
                if matches!(
                    flow.kind(),
                    BorrowFlowEdgeKind::BorrowOutlives {
                        regions_equal: true
                    }
                ) =>
            {
                self.is_held(flow.short())
                    && to_local_lp(flow.long()).is_some_and(|src| !self.is_held(src))
            }
            _ => false,
        }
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
            BorrowPcgEdgeKind::BorrowFlow(flow)
                if matches!(
                    flow.kind(),
                    BorrowFlowEdgeKind::BorrowOutlives {
                        regions_equal: true
                    }
                ) =>
            {
                self.remove_held(flow.short());
                if let Some(src) = to_local_lp(flow.long()) {
                    self.insert_held(src, vc.clone(), ctxt);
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
