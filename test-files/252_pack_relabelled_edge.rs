struct Pair<'b> {
    f: &'b mut i32,
    g: &'b mut i32,
}

fn set<'a, 'b>(x: &'a mut Pair<'b>) {
    // Removing the deref edge `{x} -> {*x}` labels `*x`, which renames the
    // expansion of `*x`'s lifetime projection. What the caller is still owed
    // through `x` stays until `x` is packed, so the expansion is removed after
    // that, under the new name, and only once.
    // PCG: bb0[1] pre_operands: Remove Edge {*x before bb0[1]:PreOperands↓'?6 before bb0[0]:PreMain} -> {(*x).f↓'?6 before bb0[1]:PreOperands, (*x).g↓'?6 before bb0[1]:PreOperands}
    // ~PCG: bb0[1] pre_operands: Remove Edge {*x↓'?6 before bb0[0]:PreMain} -> {(*x).f↓'?6, (*x).g↓'?6}
    *x.f = 1;
}

fn main() {}
