// Aggregate edges connect each operand's lifetime projections only to the
// target lifetime projections that correspond to it structurally, not to
// unrelated target lifetimes that happen to be outlived in NLL.

struct Two<'a, 'b> {
    first: &'a mut i32,
    second: &'b mut i32,
}

fn two_mut_refs() {
    let mut a = 1;
    let mut b = 2;
    let r1 = &mut a;
    let r2 = &mut b;
    // PCG: bb0[17] post_main: Fold aggregate {_6 before bb0[17]:PostOperands↓'?12} -> _t↓'?10
    // ~PCG: bb0[17] post_main: Add Edge aggregate {_6 before bb0[17]:PostOperands↓'?12} -> _t↓'?10
    // PCG: bb0[17] post_main: Fold aggregate {_7 before bb0[17]:PostOperands↓'?13} -> _t↓'?11
    // ~PCG: bb0[17] post_main: Add Edge aggregate {_7 before bb0[17]:PostOperands↓'?13} -> _t↓'?11
    let _t = Two {
        first: r1,
        second: r2,
    };
}

fn mixed_tuple() {
    let a = 0;
    let mut b = 1;
    // PCG: bb0[14] post_main: Add Edge aggregate {_4 before bb0[14]:PostOperands↓'?6} -> _c↓'?4
    // PCG: bb0[14] post_main: Fold aggregate {_6 before bb0[14]:PostOperands↓'?8} -> _c↓'?5
    // ~PCG: bb0[14] post_main: Add Edge aggregate {_6 before bb0[14]:PostOperands↓'?8} -> _c↓'?5
    let _c = ((0, &a), &mut b);
}

fn main() {}
