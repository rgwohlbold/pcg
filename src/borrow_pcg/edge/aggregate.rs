//! Aggregate edges
use itertools::Itertools;

use crate::{
    HasSettings,
    borrow_pcg::{
        borrow_pcg_edge::{BlockedNode, LocalNode},
        edge::{borrow::BorrowEdge, kind::BorrowPcgEdgeType},
        edge_data::{
            EdgeData, LabelEdgeLifetimeProjections, LabelEdgePlaces, LabelNodePredicate,
            NodeReplacement, conditionally_label_places,
        },
        has_pcs_elem::{
            LabelLifetimeProjection, LabelLifetimeProjectionResult, LabelNodeContext, LabelPlace,
            PlaceLabeller, SourceOrTarget,
        },
        region_projection::{
            LifetimeProjection, LifetimeProjectionLabel, LifetimeProjectionWithPlace,
            LocalLifetimeProjection, PcgLifetimeProjectionBase,
        },
    },
    error::PcgError,
    pcg::{MaybeHasLocation, PcgNode, PcgNodeLike},
    rustc_interface::{VariantIdx, middle::mir},
    utils::{
        DebugCtxt, HasBorrowCheckerCtxt, HasCompilerCtxt, PcgPlace, Place,
        data_structures::HashSet,
        display::{DisplayOutput, DisplayWithCtxt, OutputMode},
        maybe_old::MaybeLabelledPlace,
        validity::HasValidityCheck,
    },
};

/// Hyperedge from all source lifetime projections flowing into a single target
/// lifetime projection (e.g. `{a|'a, b|'a} -> x|'a` for `x = S { f: a, g: b }`).
/// Grouping all sources into one edge ensures the target projection is created
/// and removed in a single step.
///
/// Created in two cases:
/// 1. Aggregate assignment (`x = Aggregate(a, b)`): operand projections flow
///    into each projection of `x` they outlive.
/// 2. Collapsing an owned place: the expanded fields' projections flow back
///    into the collapsed place's projection.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct AggregateEdge<'tcx, P = Place<'tcx>> {
    sources: Vec<LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx, P>>>,
    /// For each source, the index of the operand of the assigned aggregate
    /// it is a lifetime projection of (case 1), or `None` for a part of a
    /// collapsed place (case 2), whose place says which part it is.
    operand_indices: Vec<Option<usize>>,
    /// For an assigned enum value (case 1), the variant it was assigned, whose
    /// fields the operand indices refer to.
    variant: Option<VariantIdx>,
    target: LocalLifetimeProjection<'tcx, P>,
}

impl<'tcx, P: Copy> AggregateEdge<'tcx, P> {
    pub(crate) fn new(
        sources: Vec<(
            LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx, P>>,
            Option<usize>,
        )>,
        variant: Option<VariantIdx>,
        target: LocalLifetimeProjection<'tcx, P>,
    ) -> Self {
        let (sources, operand_indices) = sources.into_iter().unzip();
        Self {
            sources,
            operand_indices,
            variant,
            target,
        }
    }

    pub fn sources(&self) -> &[LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx, P>>] {
        &self.sources
    }

    /// The lifetime projections of the parts, each with the index of the
    /// aggregate's operand it is a lifetime projection of, if the edge is for
    /// an assigned aggregate.
    pub fn sources_with_operand_indices(
        &self,
    ) -> impl Iterator<
        Item = (
            LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx, P>>,
            Option<usize>,
        ),
    > + '_ {
        self.sources
            .iter()
            .copied()
            .zip(self.operand_indices.iter().copied())
    }

    /// For an assigned enum value, the variant it was assigned, whose fields
    /// the operand indices refer to.
    pub fn variant(&self) -> Option<VariantIdx> {
        self.variant
    }

    pub fn target(&self) -> LocalLifetimeProjection<'tcx, P> {
        self.target
    }
}

impl<'tcx> AggregateEdge<'tcx> {
    /// For a mutable borrow held by the current target's place, the same
    /// borrow held by the operand its reference is a part of. Removing the
    /// edge gives the operands back what they put into the target, the
    /// reference with it. `None` if the borrow is held elsewhere.
    pub fn redirected_held_borrow<'a>(
        &self,
        borrow: &BorrowEdge<'tcx>,
        ctxt: impl HasCompilerCtxt<'a, 'tcx>,
    ) -> Result<Option<BorrowEdge<'tcx>>, PcgError>
    where
        'tcx: 'a,
    {
        let (None, MaybeLabelledPlace::Current(target_place)) =
            (self.target.label(), self.target.base())
        else {
            return Ok(None);
        };
        let MaybeLabelledPlace::Current(assigned) = borrow.assigned_ref() else {
            return Ok(None);
        };
        if !borrow.is_mut() || borrow.holder() != Some(MaybeLabelledPlace::Current(target_place)) {
            return Ok(None);
        }
        // The part of the target's place that the reference is in: a field,
        // of the variant for an enum, which is an operand.
        let mut rest = &assigned.projection[target_place.projection.len()..];
        if let Some(mir::ProjectionElem::Downcast(..)) = rest.first() {
            rest = &rest[1..];
        }
        let Some((mir::ProjectionElem::Field(field, _), rest)) = rest.split_first() else {
            return Ok(None);
        };
        let Some(operand) = self
            .sources_with_operand_indices()
            .find_map(|(source, index)| {
                (index? == field.index()).then_some(source.base().as_local_place()?)
            })
        else {
            return Ok(None);
        };
        let mut reference = operand.place();
        for elem in rest {
            reference = reference.project_deeper(*elem, ctxt)?;
        }
        let reference = MaybeLabelledPlace::new(reference, operand.location());
        let holder = (!rest.is_empty()).then_some(operand);
        Ok(Some(borrow.reassigned(reference, holder)))
    }
}
impl<'tcx, Ctxt: Copy + DebugCtxt, P: PcgPlace<'tcx, Ctxt>> LabelEdgePlaces<'tcx, Ctxt, P>
    for AggregateEdge<'tcx, P>
where
    LifetimeProjectionWithPlace<'tcx, P>: LabelPlace<'tcx, Ctxt, P>,
    LocalLifetimeProjection<'tcx, P>: LabelPlace<'tcx, Ctxt, P>,
{
    fn label_blocked_places(
        &mut self,
        predicate: &LabelNodePredicate<'tcx, P>,
        labeller: &impl PlaceLabeller<'tcx, Ctxt, P>,
        ctxt: Ctxt,
    ) -> HashSet<NodeReplacement<'tcx, P>> {
        conditionally_label_places(
            self.sources.iter_mut(),
            predicate,
            labeller,
            LabelNodeContext::new(SourceOrTarget::Source, BorrowPcgEdgeType::Aggregate),
            ctxt,
        )
    }

    fn label_blocked_by_places(
        &mut self,
        predicate: &LabelNodePredicate<'tcx, P>,
        labeller: &impl PlaceLabeller<'tcx, Ctxt, P>,
        ctxt: Ctxt,
    ) -> HashSet<NodeReplacement<'tcx, P>> {
        conditionally_label_places(
            vec![&mut self.target],
            predicate,
            labeller,
            LabelNodeContext::new(SourceOrTarget::Target, BorrowPcgEdgeType::Aggregate),
            ctxt,
        )
    }
}

impl<'a, 'tcx, Ctxt: Copy + DebugCtxt + HasSettings<'a>, P: PcgPlace<'tcx, Ctxt>>
    LabelEdgeLifetimeProjections<'tcx, Ctxt, P> for AggregateEdge<'tcx, P>
where
    Self: DisplayWithCtxt<Ctxt> + HasValidityCheck<Ctxt>,
    LifetimeProjectionWithPlace<'tcx, P>: LabelLifetimeProjection<'tcx>,
    LocalLifetimeProjection<'tcx, P>: LabelLifetimeProjection<'tcx>,
{
    fn label_lifetime_projections(
        &mut self,
        predicate: &LabelNodePredicate<'tcx, P>,
        label: Option<LifetimeProjectionLabel>,
        ctxt: Ctxt,
    ) -> LabelLifetimeProjectionResult {
        let source_context =
            LabelNodeContext::new(SourceOrTarget::Source, BorrowPcgEdgeType::Aggregate);
        let target_matches = predicate.applies_to(
            PcgNode::LifetimeProjection(self.target.rebase()),
            LabelNodeContext::new(SourceOrTarget::Target, BorrowPcgEdgeType::Aggregate),
        );
        let mut changed = LabelLifetimeProjectionResult::Unchanged;
        for source in &mut self.sources {
            if predicate.applies_to(PcgNode::LifetimeProjection(*source), source_context) {
                changed |= source.label_lifetime_projection(label);
            }
        }
        if target_matches {
            changed |= self.target.label_lifetime_projection(label);
        }
        let target = self.target.rebase();
        let prev_len = self.sources.len();
        let mut idx = 0;
        while idx < self.sources.len() {
            if self.sources[idx] == target {
                self.sources.remove(idx);
                self.operand_indices.remove(idx);
            } else {
                idx += 1;
            }
        }
        if self.sources.is_empty() {
            return LabelLifetimeProjectionResult::ShouldCollapse;
        }
        if self.sources.len() != prev_len {
            changed = LabelLifetimeProjectionResult::Changed;
        }
        self.assert_validity(ctxt);
        changed
    }
}

impl<'a, 'tcx: 'a, Ctxt: HasBorrowCheckerCtxt<'a, 'tcx>> DisplayWithCtxt<Ctxt>
    for AggregateEdge<'tcx>
{
    fn display_output(&self, ctxt: Ctxt, _mode: OutputMode) -> DisplayOutput {
        let sources = self
            .sources
            .iter()
            .map(|source| DisplayWithCtxt::<_>::display_string(source, ctxt))
            .join(", ");
        DisplayOutput::Text(
            format!(
                "aggregate {{{}}} -> {}",
                sources,
                self.target.display_string(ctxt)
            )
            .into(),
        )
    }
}

impl<'tcx, Ctxt: Copy, P: PartialEq + Copy> EdgeData<'tcx, Ctxt, P> for AggregateEdge<'tcx, P>
where
    LifetimeProjection<'tcx, PcgLifetimeProjectionBase<'tcx, P>>: PcgNodeLike<'tcx, Ctxt, P>,
    LocalLifetimeProjection<'tcx, P>: PcgNodeLike<'tcx, Ctxt, P>,
{
    fn blocks_node<'slf>(&self, node: BlockedNode<'tcx, P>, ctxt: Ctxt) -> bool {
        self.sources
            .iter()
            .any(|source| source.to_pcg_node(ctxt) == node)
    }

    fn blocked_nodes<'slf>(
        &'slf self,
        ctxt: Ctxt,
    ) -> Box<dyn Iterator<Item = BlockedNode<'tcx, P>> + 'slf>
    where
        'tcx: 'slf,
    {
        let nodes = self
            .sources
            .iter()
            .map(|source| source.to_pcg_node(ctxt))
            .collect::<Vec<_>>();
        Box::new(nodes.into_iter())
    }

    fn blocked_by_nodes<'slf>(
        &'slf self,
        _ctxt: Ctxt,
    ) -> Box<dyn Iterator<Item = LocalNode<'tcx, P>> + 'slf>
    where
        'tcx: 'slf,
    {
        Box::new(std::iter::once(PcgNode::LifetimeProjection(self.target)))
    }
}

impl<'tcx, Ctxt: Copy + DebugCtxt, P: PcgPlace<'tcx, Ctxt>> HasValidityCheck<Ctxt>
    for AggregateEdge<'tcx, P>
where
    Self: DisplayWithCtxt<Ctxt>,
    LifetimeProjectionWithPlace<'tcx, P>: HasValidityCheck<Ctxt>,
    LocalLifetimeProjection<'tcx, P>: HasValidityCheck<Ctxt>,
{
    fn check_validity(&self, ctxt: Ctxt) -> Result<(), String> {
        if self.sources.is_empty() {
            return Err(format!(
                "AggregateEdge without sources: {}",
                self.display_string(ctxt)
            ));
        }
        for source in &self.sources {
            source.check_validity(ctxt)?;
            if *source == self.target.rebase() {
                return Err(format!(
                    "AggregateEdge: a source is the target: {}",
                    self.display_string(ctxt)
                ));
            }
        }
        self.target.check_validity(ctxt)
    }
}
