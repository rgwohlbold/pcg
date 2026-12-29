struct Pair<'b> {
    f: &'b mut i32,
    g: &'b mut i32,
}

fn set<'a, 'b>(x: &'a mut Pair<'b>) {
    // Packing `x` after `*x.f = 1` removes the expansion of `*x`'s lifetime
    // projection once. The expansion `{*x} -> {(*x).f, (*x).g}` and then the
    // deref `{x} -> {*x}` are removed first, which labels `*x`, so the
    // lifetime projection's expansion is forgotten under its relabelled name,
    // not removed a second time under its old one.
    // PCG: bb0[1] pre_operands: Forget Edge {*x before bb0[1]:PreOperands↓'?6 before bb0[0]:PreMain} -> {(*x).f↓'?6 before bb0[1]:PreOperands, (*x).g↓'?6 before bb0[1]:PreOperands}
    // ~PCG: bb0[1] pre_operands: Forget Edge {*x↓'?6 before bb0[0]:PreMain} -> {(*x).f↓'?6, (*x).g↓'?6}
    // ~PCG: bb0[1] pre_operands: Remove Edge {*x before bb0[1]:PreOperands↓'?6 before bb0[0]:PreMain} -> {(*x).f↓'?6 before bb0[1]:PreOperands, (*x).g↓'?6 before bb0[1]:PreOperands}
    *x.f = 1;
}

fn main() {}
