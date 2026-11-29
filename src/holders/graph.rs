//! The borrow graph as the replay sees it: its edges, the lifetime
//! projections that can hold contents (a predicate), and the leaves of its
//! shape.

use std::collections::{HashMap, HashSet};

use crate::{
    borrow_pcg::{
        edge::{
            abstraction::FunctionCallOrLoop,
            borrow_flow::{BorrowFlowEdgeKind, OperandType, private::FutureEdgeKind},
            kind::BorrowPcgEdgeKind,
        },
        edge_data::EdgeData,
        graph::BorrowsGraph,
        region_projection::{LifetimeProjectionLabel, PlaceOrConst},
        validity_conditions::ValidityConditions,
        visitor::{GeneralizedLifetime, OpaqueTy},
    },
    pcg::{
        CapabilityKind, MaybeHasLocation, Pcg, PcgNode, place_capabilities::PlaceCapabilitiesReader,
    },
    rustc_interface::{
        hir::def_id::DefId,
        middle::{mir::BasicBlock, ty},
    },
    utils::{
        CompilerCtxt, Place, SnapshotLocation,
        display::DisplayWithCtxt,
        place::{maybe_old::MaybeLabelledPlace, maybe_remote::MaybeRemotePlace},
    },
};

pub(crate) type Node<'tcx> = PcgNode<'tcx>;

/// The places that hold only write capability in `pcg`.
pub(crate) fn without_value<'tcx>(pcg: &Pcg<'_, 'tcx>) -> HashSet<Place<'tcx>> {
    pcg.capabilities()
        .iter()
        .filter(|(_, capability)| *capability == CapabilityKind::Write)
        .map(|(place, _)| place)
        .collect()
}

/// The kind of an edge, as far as the replay distinguishes them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum EdgeClass {
    Borrow { mutable: bool },
    Expansion,
    Deref,
    FunctionCall,
    Loop,
    Outlives { equal: bool },
    InitialBorrows,
    Move,
    Copy,
    Const,
    Future(FutureClass),
    Aggregate,
    Coupled,
    Delegation,
    RawPtrDeref,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum FutureClass {
    FromExpansion,
    FromBorrow,
    ToFutureSelf,
}

impl EdgeClass {
    pub(crate) fn name(self) -> &'static str {
        match self {
            EdgeClass::Borrow { mutable: true } => "borrow_mut",
            EdgeClass::Borrow { mutable: false } => "borrow_shared",
            EdgeClass::Expansion => "expansion",
            EdgeClass::Deref => "deref",
            EdgeClass::FunctionCall => "call",
            EdgeClass::Loop => "loop",
            EdgeClass::Outlives { equal: true } => "equals",
            EdgeClass::Outlives { equal: false } => "outlives",
            EdgeClass::InitialBorrows => "initial",
            EdgeClass::Move => "move",
            EdgeClass::Copy => "copy",
            EdgeClass::Const => "const",
            EdgeClass::Future(FutureClass::FromExpansion) => "future_from_expansion",
            EdgeClass::Future(FutureClass::FromBorrow) => "future_from_borrow",
            EdgeClass::Future(FutureClass::ToFutureSelf) => "future_to_self",
            EdgeClass::Aggregate => "aggregate",
            EdgeClass::Coupled => "coupled",
            EdgeClass::Delegation => "delegation",
            EdgeClass::RawPtrDeref => "rawptr_deref",
        }
    }

    pub(crate) fn is_future(self) -> bool {
        matches!(self, EdgeClass::Future(_))
    }
}

/// An edge of the borrow graph as the replay sees it: its kind, the nodes it
/// blocks (its sources) and the nodes that block them (its targets).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Edge<'tcx> {
    pub(crate) class: EdgeClass,
    pub(crate) sources: Vec<Node<'tcx>>,
    pub(crate) targets: Vec<Node<'tcx>>,
}

impl<'tcx> Edge<'tcx> {
    pub(crate) fn new(kind: &BorrowPcgEdgeKind<'tcx>, ctxt: CompilerCtxt<'_, 'tcx>) -> Self {
        let class = match kind {
            BorrowPcgEdgeKind::Borrow(borrow) => EdgeClass::Borrow {
                mutable: borrow.is_mut(),
            },
            BorrowPcgEdgeKind::BorrowPcgExpansion(_) => EdgeClass::Expansion,
            BorrowPcgEdgeKind::Deref(_) => EdgeClass::Deref,
            BorrowPcgEdgeKind::Abstraction(FunctionCallOrLoop::FunctionCall(_)) => {
                EdgeClass::FunctionCall
            }
            BorrowPcgEdgeKind::Abstraction(FunctionCallOrLoop::Loop(_)) => EdgeClass::Loop,
            BorrowPcgEdgeKind::BorrowFlow(flow) => match flow.kind {
                BorrowFlowEdgeKind::BorrowOutlives { regions_equal } => EdgeClass::Outlives {
                    equal: regions_equal,
                },
                BorrowFlowEdgeKind::InitialBorrows => EdgeClass::InitialBorrows,
                BorrowFlowEdgeKind::Assignment(data) => match data.operand_type() {
                    OperandType::Move => EdgeClass::Move,
                    OperandType::Copy => EdgeClass::Copy,
                    OperandType::Const => EdgeClass::Const,
                },
                BorrowFlowEdgeKind::Future(kind) => EdgeClass::Future(match kind {
                    FutureEdgeKind::FromExpansion => FutureClass::FromExpansion,
                    FutureEdgeKind::FromBorrow => FutureClass::FromBorrow,
                    FutureEdgeKind::ToFutureSelf => FutureClass::ToFutureSelf,
                }),
            },
            BorrowPcgEdgeKind::Aggregate(_) => EdgeClass::Aggregate,
            BorrowPcgEdgeKind::Coupled(_) => EdgeClass::Coupled,
            BorrowPcgEdgeKind::Delegation(_) => EdgeClass::Delegation,
            BorrowPcgEdgeKind::RawPtrDeref(_) => EdgeClass::RawPtrDeref,
        };
        Edge {
            class,
            sources: kind.blocked_nodes(ctxt).collect(),
            targets: kind.blocked_by_nodes(ctxt).map(Into::into).collect(),
        }
    }

    pub(crate) fn renamed(&self, renames: &HashMap<Node<'tcx>, Node<'tcx>>) -> Self {
        let rename = |n: &Node<'tcx>| *renames.get(n).unwrap_or(n);
        Edge {
            class: self.class,
            sources: self.sources.iter().map(rename).collect(),
            targets: self.targets.iter().map(rename).collect(),
        }
    }

    pub(crate) fn nodes(&self) -> impl Iterator<Item = Node<'tcx>> + '_ {
        self.sources.iter().chain(self.targets.iter()).copied()
    }

    /// Whether the edge blocks its sources: it does unless all its targets
    /// are future nodes.
    pub(crate) fn blocks(&self) -> bool {
        self.targets.iter().any(|t| !is_future(*t))
    }

    /// Whether the edge is an `outlives` edge whose targets that are not
    /// future nodes are all lifetime projections of the body that the replay
    /// does not track: they cannot hold a mutable loan, so the edge (e.g. of
    /// a shared reborrow) takes no contents from its sources.
    pub(crate) fn only_into_untracked(&self, tracked: &impl Fn(Node<'tcx>) -> bool) -> bool {
        matches!(self.class, EdgeClass::Outlives { .. })
            && self
                .targets
                .iter()
                .filter(|t| !is_future(**t))
                .all(|t| !is_outside(*t) && !tracked(*t))
    }

    pub(crate) fn display(&self, ctxt: CompilerCtxt<'_, 'tcx>) -> String {
        let show = |ns: &[Node<'tcx>]| {
            ns.iter()
                .map(|n| n.display_string(ctxt))
                .collect::<Vec<_>>()
                .join(", ")
        };
        format!(
            "{{{}}} -{}-> {{{}}}",
            show(&self.sources),
            self.class.name(),
            show(&self.targets)
        )
    }
}

pub(crate) fn is_lp(n: Node<'_>) -> bool {
    matches!(n, PcgNode::LifetimeProjection(_))
}

pub(crate) fn is_future(n: Node<'_>) -> bool {
    matches!(n, PcgNode::LifetimeProjection(lp) if lp.label() == Some(LifetimeProjectionLabel::Future))
}

/// Whether `lifetime` occurs in `ty` as the lifetime of a mutable reference
/// reached through mutable references only, or may (see
/// [`Tracking::carries_mutable_loan`]).
pub(crate) fn mutable_occurrence<'tcx>(
    ty: ty::Ty<'tcx>,
    lifetime: GeneralizedLifetime<'tcx>,
    tcx: ty::TyCtxt<'tcx>,
    visited: &mut HashSet<DefId>,
) -> bool {
    let rec =
        |ty: ty::Ty<'tcx>, visited: &mut HashSet<_>| mutable_occurrence(ty, lifetime, tcx, visited);
    match ty.kind() {
        ty::TyKind::Ref(region, inner, mutability) => {
            mutability.is_mut()
                && (lifetime == GeneralizedLifetime::Region((*region).into())
                    || rec(*inner, visited))
        }
        // What a raw pointer points to has no predicate.
        ty::TyKind::RawPtr(..) => false,
        ty::TyKind::Adt(def, args) => {
            if def.is_box() {
                return rec(args.type_at(0), visited);
            }
            if !visited.insert(def.did()) {
                return false;
            }
            def.all_fields()
                .any(|field| rec(crate::rustc_interface::field_ty(field, tcx, args), visited))
        }
        ty::TyKind::Tuple(tys) => tys.iter().any(|ty| rec(ty, visited)),
        ty::TyKind::Array(elem, _) | ty::TyKind::Slice(elem) => rec(*elem, visited),
        ty::TyKind::Closure(_, args) => rec(args.as_closure().tupled_upvars_ty(), visited),
        ty::TyKind::Param(_) => OpaqueTy::try_from(ty)
            .is_ok_and(|opaque| lifetime == GeneralizedLifetime::RegionsIn(opaque)),
        ty::TyKind::Bool
        | ty::TyKind::Char
        | ty::TyKind::Int(_)
        | ty::TyKind::Uint(_)
        | ty::TyKind::Float(_)
        | ty::TyKind::Str
        | ty::TyKind::Never
        | ty::TyKind::FnDef(..)
        | ty::TyKind::FnPtr(..) => false,
        // Aliases, trait objects and the rest: conservatively.
        _ => true,
    }
}

/// `n` without the labels of `loop_head`'s join and of the loop head itself.
pub(crate) fn strip_loop_labels<'tcx>(
    n: Node<'tcx>,
    loop_head: BasicBlock,
    ctxt: CompilerCtxt<'_, 'tcx>,
) -> Node<'tcx> {
    let at_head = |location: Option<SnapshotLocation>| {
        matches!(
            location,
            Some(SnapshotLocation::BeforeJoin(b) | SnapshotLocation::Loop(b)) if b == loop_head
        )
    };
    let unlabel = |p: MaybeLabelledPlace<'tcx>| {
        if at_head(p.location()) {
            MaybeLabelledPlace::Current(p.place())
        } else {
            p
        }
    };
    match n {
        PcgNode::Place(p) => PcgNode::Place(unlabel(p)),
        PcgNode::LifetimeProjection(mut lp) => {
            if let PlaceOrConst::Place(MaybeRemotePlace::Local(p)) = lp.base {
                lp.base = PlaceOrConst::Place(MaybeRemotePlace::Local(unlabel(p)));
            }
            if let Some(LifetimeProjectionLabel::Location(location)) = lp.label()
                && at_head(Some(location))
            {
                lp = lp.with_label(None, ctxt);
            }
            PcgNode::LifetimeProjection(lp)
        }
    }
}

/// The node with its place's label removed.
pub(crate) fn strip_place_label(n: Node<'_>) -> Node<'_> {
    match n {
        PcgNode::Place(p) => PcgNode::Place(MaybeLabelledPlace::Current(p.place())),
        PcgNode::LifetimeProjection(mut lp) => {
            if let PlaceOrConst::Place(MaybeRemotePlace::Local(p)) = lp.base {
                lp.base = PlaceOrConst::Place(MaybeRemotePlace::Local(
                    MaybeLabelledPlace::Current(p.place()),
                ));
            }
            PcgNode::LifetimeProjection(lp)
        }
    }
}

/// Whether the node is a lifetime projection of a labelled place.
pub(crate) fn has_labelled_base(n: Node<'_>) -> bool {
    matches!(
        n,
        PcgNode::LifetimeProjection(lp)
            if matches!(lp.base, PlaceOrConst::Place(MaybeRemotePlace::Local(p)) if p.is_old())
    )
}

pub(crate) fn is_remote(n: Node<'_>) -> bool {
    matches!(
        n,
        PcgNode::LifetimeProjection(lp)
            if matches!(lp.base, PlaceOrConst::Place(MaybeRemotePlace::Remote(_)))
    )
}

pub(crate) fn is_const(n: Node<'_>) -> bool {
    matches!(n, PcgNode::LifetimeProjection(lp) if matches!(lp.base, PlaceOrConst::Const(_)))
}

/// Whether the node holds contents outside the borrow graph: a place, a node
/// of the caller, or a lifetime projection of a constant.
pub(crate) fn is_outside(n: Node<'_>) -> bool {
    !is_lp(n) || is_remote(n) || is_const(n)
}

/// Whether the lifetime projection carries a label (other than the future
/// label), or its base is a labelled place.
pub(crate) fn is_labelled(n: Node<'_>) -> bool {
    match n {
        PcgNode::LifetimeProjection(lp) => {
            matches!(lp.label(), Some(LifetimeProjectionLabel::Location(_)))
                || matches!(
                    lp.base,
                    PlaceOrConst::Place(MaybeRemotePlace::Local(p)) if p.is_old()
                )
        }
        PcgNode::Place(p) => p.is_old(),
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Graph<'tcx> {
    pub(crate) edges: HashSet<Edge<'tcx>>,
    /// The places that hold no value (only write capability) in the state of
    /// the graph: their lifetime projections hold nothing.
    pub(crate) without_value: HashSet<Place<'tcx>>,
}

impl<'tcx> Graph<'tcx> {
    pub(crate) fn of(
        graph: &BorrowsGraph<'tcx>,
        without_value: HashSet<Place<'tcx>>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Self {
        Graph {
            edges: graph.edges().map(|e| Edge::new(e.kind(), ctxt)).collect(),
            without_value,
        }
    }

    /// The graph on entry to `to` coming from `from`, whose path conditions
    /// are `path`: without the edges that are valid only on other paths into
    /// `to` (e.g. those of the other branch at a join).
    pub(crate) fn on_cfg_edge(
        graph: &BorrowsGraph<'tcx>,
        without_value: HashSet<Place<'tcx>>,
        path: &ValidityConditions,
        from: BasicBlock,
        to: BasicBlock,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Self {
        let body = ctxt.body();
        // The blocks from which `from` can be reached: a branch choice of an
        // edge that leads only elsewhere is not on a path to `from`, also
        // where the join of the paths into `from` no longer records the
        // choice.
        let mut reaching: HashSet<BasicBlock> = HashSet::from([from]);
        let mut todo = vec![from];
        while let Some(block) = todo.pop() {
            for pred in &body.basic_blocks.predecessors()[block] {
                if reaching.insert(*pred) {
                    todo.push(*pred);
                }
            }
        }
        let valid = |conditions: &ValidityConditions| {
            conditions.all_branch_choices().all(|choice| {
                let chosen = choice.successors(body);
                if choice.from() == from {
                    return chosen.contains(&to);
                }
                if !chosen.iter().any(|s| reaching.contains(s)) {
                    return false;
                }
                path.all_branch_choices()
                    .find(|taken| taken.from() == choice.from())
                    .is_none_or(|taken| taken.successors(body).iter().any(|s| chosen.contains(s)))
            })
        };
        // A join labels the places whose versions differ between the paths
        // into it after the predecessor of each version. Such a node is on a
        // path through that predecessor only, and on the edge from it, it is
        // the place's current version.
        let join_label = |n: Node<'tcx>| {
            match n {
                PcgNode::Place(p) => p.location(),
                PcgNode::LifetimeProjection(lp) => match lp.base {
                    PlaceOrConst::Place(MaybeRemotePlace::Local(p)) => p.location(),
                    _ => None,
                },
            }
            .and_then(|location| match location {
                SnapshotLocation::After(b) => Some(b),
                _ => None,
            })
        };
        let on_path = |e: &Edge<'tcx>| {
            e.nodes()
                .all(|n| join_label(n).is_none_or(|b| reaching.contains(&b)))
        };
        let current = |n: Node<'tcx>| {
            if join_label(n) == Some(from) {
                strip_place_label(n)
            } else {
                n
            }
        };
        Graph {
            edges: graph
                .edges()
                .filter(|e| valid(e.conditions))
                .map(|e| Edge::new(e.kind(), ctxt))
                .filter(on_path)
                .map(|e| Edge {
                    class: e.class,
                    sources: e.sources.iter().map(|n| current(*n)).collect(),
                    targets: e.targets.iter().map(|n| current(*n)).collect(),
                })
                .collect(),
            without_value,
        }
    }

    pub(crate) fn of_state(pcg: &Pcg<'_, 'tcx>, ctxt: CompilerCtxt<'_, 'tcx>) -> Self {
        Self::of(pcg.borrow_pcg().graph(), without_value(pcg), ctxt)
    }

    /// Whether the node is a lifetime projection of a place without a value.
    pub(crate) fn has_no_value(&self, n: Node<'tcx>) -> bool {
        matches!(
            n,
            PcgNode::LifetimeProjection(lp)
                if matches!(
                    lp.base,
                    PlaceOrConst::Place(MaybeRemotePlace::Local(MaybeLabelledPlace::Current(p)))
                        if self.without_value.contains(&p)
                )
        )
    }

    pub(crate) fn nodes(&self) -> HashSet<Node<'tcx>> {
        self.edges.iter().flat_map(Edge::nodes).collect()
    }

    pub(crate) fn blocked(&self) -> HashSet<Node<'tcx>> {
        self.edges
            .iter()
            .filter(|e| e.blocks())
            .flat_map(|e| e.sources.iter().copied())
            .collect()
    }

    /// The lifetime projections blocked by a dereference into a place.
    pub(crate) fn dereferenced_into_place(&self) -> HashSet<Node<'tcx>> {
        self.edges
            .iter()
            .filter(|e| e.class == EdgeClass::Deref && e.targets.iter().any(|t| !is_lp(*t)))
            .flat_map(|e| e.sources.iter().copied())
            .filter(|n| is_lp(*n))
            .collect()
    }

    /// Whether the node is an output of a function call's edge.
    pub(crate) fn is_call_output(&self, n: Node<'tcx>) -> bool {
        self.edges.iter().any(|e| {
            matches!(e.class, EdgeClass::Coupled | EdgeClass::FunctionCall)
                && e.targets.contains(&n)
        })
    }

    pub(crate) fn has_incoming(&self, n: Node<'tcx>) -> bool {
        self.edges.iter().any(|e| e.targets.contains(&n))
    }

    /// Whether the node appears in an edge that is not a future edge.
    pub(crate) fn in_non_future_edge(&self, n: Node<'tcx>) -> bool {
        self.edges
            .iter()
            .any(|e| !e.class.is_future() && e.nodes().any(|m| m == n))
    }

    /// Whether the node is a current lifetime projection that is only the
    /// source of future edges, with no edge into it: it stands for the value its place gets next, e.g. the projection
    /// of a dropped place that a write gives a new value, which the future
    /// node of the place's parent takes when it becomes current.
    pub(crate) fn is_placeholder(&self, n: Node<'tcx>) -> bool {
        matches!(n, PcgNode::LifetimeProjection(lp) if lp.label().is_none())
            && !has_labelled_base(n)
            && self.edges.iter().all(|e| {
                !e.targets.contains(&n) && (e.class.is_future() || !e.sources.contains(&n))
            })
    }

    /// The nodes that hold their contents according to the graph's shape.
    /// An edge into lifetime projections that are all untracked (e.g. of a
    /// shared reborrow) freezes its sources, which keep their contents.
    pub(crate) fn leaves(&self, tracked: &impl Fn(Node<'tcx>) -> bool) -> HashSet<Node<'tcx>> {
        let blocked = self
            .edges
            .iter()
            .filter(|e| e.blocks() && !e.only_into_untracked(tracked))
            .flat_map(|e| e.sources.iter().copied())
            .collect::<HashSet<_>>();
        self.nodes()
            .into_iter()
            .filter(|n| {
                tracked(*n)
                    && !is_future(*n)
                    && !blocked.contains(n)
                    && !self.has_no_value(*n)
                    && !self.is_placeholder(*n)
            })
            .collect()
    }

    pub(crate) fn rename(&mut self, renames: &HashMap<Node<'tcx>, Node<'tcx>>) {
        self.edges = self.edges.iter().map(|e| e.renamed(renames)).collect();
    }
}

/// Which lifetime projections can hold contents: those that carry a mutable
/// loan. The others hold contents outside the tracked graph.
pub(crate) struct Tracking<'a, 'tcx> {
    pub(crate) ctxt: CompilerCtxt<'a, 'tcx>,
    /// Whether a lifetime projection carries a mutable loan, by node.
    cache: std::cell::RefCell<HashMap<Node<'tcx>, bool>>,
}

impl<'a, 'tcx> Tracking<'a, 'tcx> {
    pub(crate) fn new(ctxt: CompilerCtxt<'a, 'tcx>) -> Self {
        Tracking {
            ctxt,
            cache: Default::default(),
        }
    }

    /// Whether the node holds contents outside the tracked part of the
    /// borrow graph: a place, a node of the caller, a lifetime projection of
    /// a constant, or a lifetime projection that carries no mutable loan
    /// (e.g. of a shared reference: its predicate is `true`).
    pub(crate) fn is_owned(&self, n: Node<'tcx>) -> bool {
        is_outside(n) || !self.carries_mutable_loan(n)
    }

    /// A lifetime projection whose contents the replay tracks.
    pub(crate) fn is_tracked(&self, n: Node<'tcx>) -> bool {
        is_lp(n) && !self.is_owned(n)
    }

    /// Whether the lifetime projection's lifetime is that of a mutable
    /// reference in its place's type, reached through mutable references
    /// only (a mutable reference behind a shared one is frozen). Nothing
    /// reached through a raw pointer carries one: it has no predicate. A type
    /// parameter's `RegionsIn(T)`, an alias and a trait object may hold
    /// mutable references and count as carrying one.
    pub(crate) fn carries_mutable_loan(&self, n: Node<'tcx>) -> bool {
        let PcgNode::LifetimeProjection(lp) = n else {
            return false;
        };
        let PlaceOrConst::Place(MaybeRemotePlace::Local(base)) = lp.base else {
            return false;
        };
        if let Some(known) = self.cache.borrow().get(&n) {
            return *known;
        }
        let lifetime: GeneralizedLifetime<'tcx> = lp.region(self.ctxt);
        let ty = base.place().ty(self.ctxt).ty;
        let result = !base.place().contains_unsafe_deref(self.ctxt)
            && mutable_occurrence(ty, lifetime, self.ctxt.tcx(), &mut HashSet::default());
        self.cache.borrow_mut().insert(n, result);
        result
    }
}
