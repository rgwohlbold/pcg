use std::borrow::Cow;

use super::PcgError;
use crate::{
    action::BorrowPcgAction,
    borrow_pcg::{
        GeneralizedLifetime,
        borrow_pcg_edge::{BorrowPcgEdge, BorrowPcgEdgeLike, LocalNode},
        borrow_pcg_expansion::{BorrowPcgExpansion, internal::BorrowPcgExpansionData},
        edge::{
            abstraction::FunctionCallOrLoop,
            borrow_flow::{BorrowFlowEdge, BorrowFlowEdgeKind, private::FutureEdgeKind},
            deref::DerefEdge,
            kind::BorrowPcgEdgeKind,
        },
        edge_data::{EdgeData, LabelNodePredicate},
        graph::{Conditioned, frozen::FrozenGraphRef, loop_abstraction::MaybeRemoteCurrentPlace},
        region_projection::{LocalLifetimeProjection, PcgRegion, PlaceOrConst},
        unblock_graph::UnblockGraph,
    },
    coupling::PcgCoupledEdgeKind,
    owned_pcg::RepackGuide,
    pcg::{
        CapabilityKind, MaybeHasLocation, PcgNode, PcgRefLike,
        obtain::{PlaceCollapser, PlaceObtainer},
    },
    rustc_interface::middle::{mir, ty},
    utils::{
        DataflowCtxt, DebugCtxt, HasPlace, PackStrategy, Place,
        data_structures::{HashMap, HashSet},
        display::DisplayWithCompilerCtxt,
        maybe_old::MaybeLabelledPlace,
        place::maybe_remote::MaybeRemotePlace,
    },
};

type Reason = Cow<'static, str>;

struct WithReason<T> {
    pub(crate) value: T,
    pub(crate) reason: Reason,
}

struct EdgesToRemove<'tcx> {
    deref_edges:
        HashMap<MaybeLabelledPlace<'tcx>, WithReason<HashSet<Conditioned<DerefEdge<'tcx>>>>>,
    other_edges: Vec<WithReason<BorrowPcgEdge<'tcx>>>,
}

/// What a removed future node owes a lender it flowed into: what the lender
/// gets back from the reference of the borrow that lent it (see
/// `pass_past_future_node`).
#[derive(Clone, Copy, PartialEq, Eq)]
struct Debt<'tcx> {
    lender: LocalLifetimeProjection<'tcx>,
    reference: Place<'tcx>,
    holder: Option<Place<'tcx>>,
}

/// A step that passes on what flowed into a removed future node.
#[derive(Clone, PartialEq, Eq)]
enum PassStep<'tcx> {
    MakeCurrent(LocalLifetimeProjection<'tcx>),
    PassOn(BorrowPcgEdge<'tcx>),
}

#[allow(clippy::large_enum_variant)]
enum RemovalAction<'tcx> {
    RemoveDerefEdgesTo(
        MaybeLabelledPlace<'tcx>,
        HashSet<Conditioned<DerefEdge<'tcx>>>,
        Reason,
    ),
    RemoveOtherEdge(BorrowPcgEdge<'tcx>, Reason),
}

impl<'tcx> EdgesToRemove<'tcx> {
    fn new() -> Self {
        Self {
            deref_edges: HashMap::default(),
            other_edges: Vec::new(),
        }
    }

    fn push(&mut self, edge: &BorrowPcgEdge<'tcx>, reason: Reason) {
        match edge.kind() {
            BorrowPcgEdgeKind::Deref(deref) => {
                if let Some(deref_edges) = self.deref_edges.get_mut(&deref.deref_place) {
                    deref_edges
                        .value
                        .insert(Conditioned::new(*deref, edge.conditions().clone()));
                } else {
                    self.deref_edges.insert(
                        deref.deref_place,
                        WithReason {
                            value: vec![Conditioned::new(*deref, edge.conditions().clone())]
                                .into_iter()
                                .collect(),
                            reason,
                        },
                    );
                }
            }
            _ => self.other_edges.push(WithReason {
                value: edge.clone(),
                reason,
            }),
        }
    }

    fn is_empty(&self) -> bool {
        self.deref_edges.is_empty() && self.other_edges.is_empty()
    }

    fn removal_actions(self) -> Vec<RemovalAction<'tcx>> {
        let mut actions = Vec::new();
        for (place, deref_edges) in self.deref_edges {
            actions.push(RemovalAction::RemoveDerefEdgesTo(
                place,
                deref_edges.value,
                deref_edges.reason,
            ));
        }
        for edge in self.other_edges {
            actions.push(RemovalAction::RemoveOtherEdge(edge.value, edge.reason));
        }
        actions
    }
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
        // The nodes that hold what a removed call's wand gave back.
        let mut given_back = HashSet::default();
        // What a removed future node owes the lenders it flowed into.
        let mut owed = HashMap::default();
        loop {
            iteration += 1;
            let edges_to_remove = self.identify_leaf_edges_to_remove(for_place);
            if edges_to_remove.is_empty() {
                break self.finish_weakening_places_with_dead_lifetime_projections(&removed_edges);
            }
            // A removal can label places, renaming other edges (removing a
            // deref edge labels the dereferenced place), so the leaves are
            // identified again after each removal.
            let action = edges_to_remove
                .removal_actions()
                .into_iter()
                .next()
                .unwrap();
            match action {
                RemovalAction::RemoveDerefEdgesTo(place, edges, reason) => {
                    self.remove_deref_edges_to(place, edges, &reason)?;
                }
                RemovalAction::RemoveOtherEdge(borrow_pcg_edge, reason) => {
                    let borrow_pcg_edge = self.aggregate_into_holder_first(borrow_pcg_edge);
                    let give_back = self.give_back_edge(&borrow_pcg_edge);
                    let pass_on = self.pass_on_edge(&borrow_pcg_edge, &mut given_back);
                    let passed_past_future =
                        self.pass_past_future_node(&borrow_pcg_edge, &removed_edges, &mut owed);
                    self.redirect_borrows_held_by_aggregate_target(&borrow_pcg_edge)?;
                    self.remove_edge_and_perform_associated_state_updates(
                        &borrow_pcg_edge,
                        &reason,
                    )?;
                    // It only states the move: the nodes it connects stay
                    // where they are, and it would join the edge it replaces
                    // in a cycle where that edge is kept on another branch.
                    if let Some(pass_on) = pass_on {
                        self.record_and_apply_action(
                            BorrowPcgAction::add_edge(
                                pass_on.clone(),
                                "Pass on what a call's wand gave back",
                            )
                            .into(),
                        )?;
                        self.record_and_apply_action(
                            BorrowPcgAction::remove_edge(
                                pass_on,
                                "Passed on what a call's wand gave back".to_owned(),
                            )
                            .into(),
                        )?;
                    }
                    for step in passed_past_future {
                        match step {
                            PassStep::MakeCurrent(node) => self.record_and_apply_action(
                                BorrowPcgAction::label_lifetime_projection(
                                    LabelNodePredicate::equals_lifetime_projection(node),
                                    None,
                                    "A future node that passes on what flowed into it becomes current",
                                )
                                .into(),
                            )?,
                            PassStep::PassOn(pass_on) => {
                                self.record_and_apply_action(
                                    BorrowPcgAction::add_edge(
                                        pass_on.clone(),
                                        "Pass on what flowed into a removed future node",
                                    )
                                    .into(),
                                )?;
                                self.record_and_apply_action(
                                    BorrowPcgAction::remove_edge(
                                        pass_on,
                                        "Passed on what flowed into a removed future node"
                                            .to_owned(),
                                    )
                                    .into(),
                                )?;
                            }
                        }
                    }
                    if let Some((give_back, receiver)) = give_back
                        && self.feeds_call(receiver)
                    {
                        self.record_and_apply_action(
                            BorrowPcgAction::add_edge(
                                give_back,
                                "Give back what a removed future edge moved",
                            )
                            .into(),
                        )?;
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

    /// For a future edge, the edge that gives its blocked node back what its
    /// blocking node took, as an unblock graph does (see `lender_again` and
    /// `reexpansion`), and that node: a reborrow's equals edge for a borrow's
    /// future edge, the expansion into the part for an expansion's.
    fn give_back_edge(
        &self,
        edge: &BorrowPcgEdge<'tcx>,
    ) -> Option<(BorrowPcgEdge<'tcx>, LocalLifetimeProjection<'tcx>)> {
        let BorrowPcgEdgeKind::BorrowFlow(flow) = edge.kind() else {
            return None;
        };
        let PlaceOrConst::Place(MaybeRemotePlace::Local(base)) = flow.long().base() else {
            return None;
        };
        let blocked = flow.long().with_base(base);
        if blocked.is_future() || flow.short().is_future() {
            return None;
        }
        let kind = if flow.kind().is_future_from_borrow() {
            BorrowFlowEdge::new(
                flow.short().into(),
                blocked,
                BorrowFlowEdgeKind::BorrowOutlives {
                    regions_equal: true,
                },
            )
            .into()
        } else if flow.kind().is_future_from_expansion() {
            // Only for the last part, so that the expansion does not block
            // the parts that the projection still blocks.
            let parts = self
                .pcg
                .borrow
                .graph
                .edges()
                .filter(|other| {
                    matches!(other.kind(), BorrowPcgEdgeKind::BorrowFlow(other)
                        if other.kind().is_future_from_expansion()
                            && other.short() == flow.short())
                })
                .count();
            if parts != 1 {
                return None;
            }
            BorrowPcgExpansion::LifetimeProjection(BorrowPcgExpansionData {
                base: flow.short(),
                expansion: vec![blocked],
                guide: None,
            })
            .into()
        } else {
            return None;
        };
        Some((BorrowPcgEdge::new(kind, edge.conditions().clone()), blocked))
    }

    /// For the removal of `edge`, the edge that passes on what a call's wand
    /// gave back towards the lender, as an unblock graph does: the inputs of a
    /// call with a wand get it, a reborrow gives it to its referent
    /// (`lender_again`) and the parts of an earlier version to that version
    /// (`reassembly`). Tracks the nodes that hold it in `given_back`.
    fn pass_on_edge(
        &self,
        edge: &BorrowPcgEdge<'tcx>,
        given_back: &mut HashSet<LocalLifetimeProjection<'tcx>>,
    ) -> Option<BorrowPcgEdge<'tcx>> {
        let local = |node: PcgNode<'tcx>| match node.as_local_node() {
            Some(PcgNode::LifetimeProjection(rp)) => Some(rp),
            _ => None,
        };
        match edge.kind() {
            BorrowPcgEdgeKind::Coupled(PcgCoupledEdgeKind(FunctionCallOrLoop::FunctionCall(_))) => {
                let inputs = edge
                    .blocked_nodes(self.ctxt)
                    .filter_map(local)
                    .collect::<Vec<_>>();
                let outputs = edge
                    .blocked_by_nodes(self.ctxt)
                    .filter_map(|node| local(node.into()))
                    .collect::<Vec<_>>();
                // A call has a wand if something flows between places: into
                // its result, or from one argument into another.
                let has_wand = inputs.iter().any(|input| {
                    outputs
                        .iter()
                        .any(|output| input.base().local() != output.base().local())
                });
                if has_wand {
                    given_back.extend(inputs);
                }
                None
            }
            BorrowPcgEdgeKind::BorrowFlow(flow) if given_back.contains(&flow.short()) => {
                let pass_on = UnblockGraph::lender_again(edge)?;
                given_back.extend(
                    pass_on
                        .blocked_by_nodes(self.ctxt)
                        .filter_map(|n| local(n.into())),
                );
                Some(pass_on)
            }
            BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
                expansion,
            )) if expansion
                .expansion
                .iter()
                .any(|part| given_back.contains(part)) =>
            {
                given_back.insert(expansion.base);
                UnblockGraph::reassembly(edge)
            }
            _ => None,
        }
    }

    /// For the removal of `edge`, the steps that pass on what flows into a
    /// future node that is removed without becoming current to the lenders it
    /// flowed into, e.g. `(*r)|'a -> x|'a` for `r = &mut x` once `r|'a FUTURE`
    /// is removed.
    ///
    /// Removing an edge from a future node into a lender records in `owed`
    /// that the future node owes it, with the borrow that lent it. Removing an
    /// edge into a future node that owes something passes the debt on to the
    /// edge's source: if the source is that borrow's reference, its referent or
    /// the place holding the reference, by an edge from the source into the
    /// lender, made current first if it is a future node (it then takes from
    /// its own borrowers); otherwise, if the source is a future node, it owes
    /// the lender in turn.
    fn pass_past_future_node(
        &self,
        edge: &BorrowPcgEdge<'tcx>,
        removed: &[BorrowPcgEdge<'tcx>],
        owed: &mut HashMap<LocalLifetimeProjection<'tcx>, Vec<Debt<'tcx>>>,
    ) -> Vec<PassStep<'tcx>> {
        let BorrowPcgEdgeKind::BorrowFlow(flow) = edge.kind() else {
            return Vec::new();
        };
        // An edge from a node to its own future node only says that the
        // future node is that node again if nothing changes it.
        if !matches!(flow.kind(), BorrowFlowEdgeKind::Future(_)) || flow.kind().is_future_to_self()
        {
            return Vec::new();
        }
        let PlaceOrConst::Place(MaybeRemotePlace::Local(base)) = flow.long().base() else {
            return Vec::new();
        };
        let source = flow.long().with_base(base);
        let target = flow.short();
        let mut steps = Vec::new();
        if target.is_future()
            && let Some(debts) = owed.get(&target).cloned()
        {
            let place = source.base().place();
            for debt in debts {
                let pays = place == debt.reference
                    || place.is_deref_of(debt.reference)
                    || debt.holder == Some(place);
                if pays {
                    let current = source.with_label(None, self.ctxt);
                    if source.is_future() {
                        steps.push(PassStep::MakeCurrent(source));
                    }
                    steps.push(PassStep::PassOn(BorrowPcgEdge::new(
                        BorrowFlowEdge::new(
                            current.into(),
                            debt.lender,
                            BorrowFlowEdgeKind::Future(FutureEdgeKind::FromBorrow),
                        )
                        .into(),
                        edge.conditions().clone(),
                    )));
                } else if source.is_future() {
                    owed.entry(source).or_default().push(debt);
                }
            }
        }
        // The borrow that lent the lender may have been removed already in
        // this cleanup.
        if source.is_future()
            && !target.is_future()
            && flow.kind().is_future_from_borrow()
            && let Some(debt) = self
                .pcg
                .borrow
                .graph
                .edges()
                .map(|other| other.kind().clone())
                .chain(removed.iter().map(|other| other.kind().clone()))
                .find_map(|other| match other {
                    BorrowPcgEdgeKind::Borrow(borrow)
                        if borrow.is_mut() && borrow.blocked_place() == target.base() =>
                    {
                        Some(Debt {
                            lender: target,
                            reference: borrow.assigned_ref().place(),
                            holder: borrow.holder().map(|holder| holder.place()),
                        })
                    }
                    _ => None,
                })
        {
            owed.entry(source).or_default().push(debt);
        }
        steps.dedup_by(|a, b| a == b);
        steps
    }

    /// Whether what `node` holds flows on into a call's post-state that
    /// another argument flows into, whose wand takes it back when the call's
    /// borrows expire.
    fn feeds_call(&self, node: LocalLifetimeProjection<'tcx>) -> bool {
        let mut seen: HashSet<LocalNode<'tcx>> = HashSet::default();
        let mut todo: Vec<LocalNode<'tcx>> = vec![PcgNode::LifetimeProjection(node)];
        while let Some(node) = todo.pop() {
            if !seen.insert(node) {
                continue;
            }
            for edge in self.pcg.borrow.graph.edges() {
                if !edge
                    .blocked_by_nodes(self.ctxt)
                    .any(|blocking| blocking == node)
                {
                    continue;
                }
                if matches!(
                    edge.kind(),
                    BorrowPcgEdgeKind::Coupled(PcgCoupledEdgeKind(
                        FunctionCallOrLoop::FunctionCall(_)
                    ))
                ) {
                    let local = |node: PcgNode<'tcx>| match node.as_local_node() {
                        Some(PcgNode::LifetimeProjection(rp)) => Some(rp.base().local()),
                        _ => None,
                    };
                    let output = local(node.into());
                    if edge
                        .blocked_nodes(self.ctxt)
                        .any(|input| local(input).is_some_and(|l| Some(l) != output))
                    {
                        return true;
                    }
                    continue;
                }
                todo.extend(
                    edge.blocked_nodes(self.ctxt)
                        .filter_map(|n| n.as_local_node()),
                );
            }
        }
        false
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
    fn redirect_borrows_held_by_aggregate_target(
        &mut self,
        edge: &BorrowPcgEdge<'tcx>,
    ) -> Result<(), PcgError> {
        let ctxt = self.ctxt;
        let BorrowPcgEdgeKind::Aggregate(aggregate) = edge.kind() else {
            return Ok(());
        };
        let target = aggregate.target();
        let (None, MaybeLabelledPlace::Current(target_place)) = (target.label(), target.base())
        else {
            return Ok(());
        };
        let operands = aggregate
            .sources_with_operand_indices()
            .filter_map(|(source, index)| Some((index?, source.base().as_local_place()?)))
            .collect::<Vec<_>>();
        let borrows = self
            .pcg
            .borrows_graph()
            .edges()
            .filter_map(|edge| match edge.kind {
                BorrowPcgEdgeKind::Borrow(borrow)
                    if borrow.is_mut()
                        && borrow.holder() == Some(MaybeLabelledPlace::Current(target_place)) =>
                {
                    Some((borrow.clone(), edge.conditions.clone()))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        for (borrow, conditions) in borrows {
            let MaybeLabelledPlace::Current(assigned) = borrow.assigned_ref() else {
                continue;
            };
            // The part of the target's place that the reference is in: a
            // field, of the variant for an enum, which is an operand.
            let mut rest = &assigned.projection[target_place.projection.len()..];
            if let Some(mir::ProjectionElem::Downcast(..)) = rest.first() {
                rest = &rest[1..];
            }
            let Some((mir::ProjectionElem::Field(field, _), rest)) = rest.split_first() else {
                continue;
            };
            let Some(&(_, operand)) = operands.iter().find(|(index, _)| *index == field.index())
            else {
                continue;
            };
            let mut reference = operand.place();
            for elem in rest {
                reference = reference.project_deeper(*elem, ctxt)?;
            }
            let reference = MaybeLabelledPlace::new(reference, operand.location());
            let holder = (!rest.is_empty()).then_some(operand);
            let redirected = borrow.reassigned(reference, holder);
            self.record_and_apply_action(
                BorrowPcgAction::remove_edge(
                    BorrowPcgEdge::new(borrow.into(), conditions.clone()),
                    "redirect the borrows held by an aggregate's target",
                )
                .into(),
            )?;
            self.record_and_apply_action(
                BorrowPcgAction::add_edge(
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
    /// the raw pointers derived from the loan, so the delegations are removed:
    /// the raw pointers no longer give access to the loaned place. The raw
    /// pointers keep their own capability, since their values stay valid (`p`
    /// can still be copied). A delegation of `place` itself is unaffected, since
    /// `place` is not lent out to the raw pointer.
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
            .filter(|edge| {
                let BorrowPcgEdgeKind::Borrow(borrow) = edge.kind else {
                    return false;
                };
                borrow
                    .blocked_place
                    .as_current_place()
                    .is_some_and(|blocked| {
                        accessed
                            .iter()
                            .any(|&accessed| blocked.conflicts_with(accessed))
                    })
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
        loop {
            let to_pack = self.packable_expansions_at_or_below(place);
            if to_pack.is_empty() {
                return Ok(());
            }
            for edge in to_pack {
                self.remove_edge_and_perform_associated_state_updates(
                    &edge,
                    &format!(
                        "Pack expansions to obtain {}",
                        place.display_string(self.ctxt)
                    ),
                )?;
            }
        }
    }

    fn packable_expansions_at_or_below(&self, place: Place<'tcx>) -> Vec<BorrowPcgEdge<'tcx>> {
        let fg = self.pcg.borrow.graph.frozen_graph();
        fg.leaf_edges(self.ctxt)
            .into_iter()
            .map(BorrowPcgEdgeLike::to_owned_edge)
            .filter(|edge| {
                let BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) = edge.kind() else {
                    return false;
                };
                expansion
                    .base()
                    .as_current_place()
                    .is_some_and(|base| place.is_prefix_of(base))
                    && expansion.is_packable(self.pcg.place_capabilities, self.ctxt)
            })
            .collect()
    }

    /// Identifies the set of edges that should be removed from the graph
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
    ) -> EdgesToRemove<'tcx> {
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

        // The lifetime projections that hold what the caller is still owed,
        // which are kept until the return, where consumers give it back by
        // unblocking the caller's remote nodes: those a remote node depends
        // on and from which a future node whose place has ended (is old or
        // dead) is reachable. The body no longer makes such a future node
        // current, so killing them would lose what flows into it. A future
        // node of a live place becomes current when the place is restored,
        // which the nodes blocking it must not prevent.
        let owed = {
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
            let mut visible: HashSet<PcgNode<'tcx>> = HashSet::default();
            for node in fg.nodes(ctxt).iter() {
                if let Ok(rp) = node.try_into_lifetime_projection()
                    && let Some(MaybeRemoteCurrentPlace::Remote(remote)) =
                        rp.base().maybe_remote_current_place()
                {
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
                            && (rp.base().is_old() || ctxt.bc().is_dead(local.into(), location))
                    }
                    _ => false,
                })
                .collect::<HashSet<_>>();
            let kept = |node: &PcgNode<'tcx>| pending.contains(node) || visible.contains(node);
            depended_on
                .iter()
                .copied()
                .filter(|node| {
                    matches!(node, PcgNode::LifetimeProjection(_))
                        && (kept(node) || reach(*node).iter().any(kept))
                })
                .collect::<HashSet<_>>()
        };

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

        let mut edges_to_remove = EdgesToRemove::new();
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
        let leaf_edges = fg.leaf_edges(self.ctxt);
        for edge in leaf_edges.into_iter().map(BorrowPcgEdgeLike::to_owned_edge) {
            tracing::debug!(
                "Checking leaf edge: {}",
                edge.value.display_string(self.ctxt)
            );
            if let BorrowPcgEdgeKind::Delegation(delegation) = edge.value {
                if let ShouldKillNode::Yes { reason } =
                    should_kill_node(delegation.rawptr_place.into(), &fg)
                {
                    edges_to_remove.push(&edge, reason);
                    let edges =
                        fg.get_edges_blocking(delegation.rawptr_place.into(), self.ctxt.bc_ctxt());
                    for edge_to_remove in edges {
                        edges_to_remove.push(
                            &edge_to_remove.to_owned_edge(),
                            "Delegation edge is removed".into(),
                        );
                    }
                }
            } else if let ShouldPackEdge::Yes { reason } = should_pack_edge(edge.kind()) {
                edges_to_remove.push(&edge, reason);
            }
        }
        edges_to_remove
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
