struct Pair<'a> {
    left: &'a mut i32,
    right: &'a mut i32,
}

fn make_pair<'a>(a: &'a mut i32, b: &'a mut i32) -> Pair<'a> {
    Pair { left: a, right: b }
}

fn consume_pair<'a>(_p: Pair<'a>) {}

// Expanding `p` and then re-packing it for `consume_pair(p)` moves the
// permissions of `p.left` and `p.right` into the current `p`, so the
// earlier-version expansion of `p` is marked superseded and forgotten when
// `make_pair` expires.
fn repack_call_result() {
    let mut a = 1;
    let mut b = 2;
    let p = make_pair(&mut a, &mut b);
    *p.left = 10;
    consume_pair(p);
    // PCG: bb2[0] pre_operands: Forget Edge {p before bb1[8]:PostOperands↓'?7 before bb1[5]:PreMain} -> {p.left before bb1[6]:PreOperands↓'?7, p.right before bb1[6]:PreOperands↓'?7}
    // ~PCG: bb2[0] pre_operands: Remove Edge {p before bb1[8]:PostOperands↓'?7 before bb1[5]:PreMain} -> {p.left before bb1[6]:PreOperands↓'?7, p.right before bb1[6]:PreOperands↓'?7}
    let _ = (a, b);
}

// Nested expansion: both `*h`'s and `h`'s earlier-version expansions are
// marked superseded when their respective future nodes become current.
struct Holder<'b> {
    r: &'b mut i32,
}

fn nested_expansion<'a, 'b>(h: &'a mut Holder<'b>) {
    // PCG: bb0[1] pre_operands: Forget Edge {*h before bb0[1]:PreOperands↓'?6 before bb0[0]:PreMain} -> {(*h).r↓'?6 before bb0[1]:PreOperands}
    // PCG: bb0[1] pre_operands: Forget Edge {h↓'?6 before bb0[0]:PreMain} -> {*h before bb0[1]:PreOperands↓'?6 before bb0[0]:PreMain}
    // ~PCG: bb0[1] pre_operands: Remove Edge {*h before bb0[1]:PreOperands↓'?6 before bb0[0]:PreMain} -> {(*h).r↓'?6 before bb0[1]:PreOperands}
    // ~PCG: bb0[1] pre_operands: Remove Edge {h↓'?6 before bb0[0]:PreMain} -> {*h before bb0[1]:PreOperands↓'?6 before bb0[0]:PreMain}
    *h.r = 3;
}

// When `*x` is overwritten, the old `*x` is a different labelled place from
// the new `*x` that feeds `FromExpansion` into `x`, so the earlier-version
// expansion to the old `*x` is not marked superseded.
fn swap_inner<'a, 'b>(x: &'a mut &'b mut i32, y: &'b mut i32) {
    // ~PCG: bb0[3] pre_operands: Forget Edge {x↓'?6 before bb0[2]:PreMain} -> {*x before bb0[2]:PreMain↓'?6}
    *x = y;
}

// Overwriting one field of a multi-field struct leaves the untouched field's
// permissions in `FromExpansion` into the repacked struct, so the
// earlier-version expansion is still marked superseded.
fn partial_overwrite() {
    let mut a = 1;
    let mut b = 2;
    let mut c = 3;
    let mut p = Pair {
        left: &mut a,
        right: &mut b,
    };
    // PCG: bb0[33] pre_operands: Forget Edge {p before bb0[32]:PostOperands↓'?11 before bb0[28]:PreMain} -> {p.left before bb0[28]:PreMain↓'?11, p.right before bb0[29]:PreOperands↓'?11}
    // ~PCG: bb0[33] pre_operands: Remove Edge {p before bb0[32]:PostOperands↓'?11 before bb0[28]:PreMain} -> {p.left before bb0[28]:PreMain↓'?11, p.right before bb0[29]:PreOperands↓'?11}
    p.left = &mut c;
    let q = p;
    *q.left = 4;
}

fn main() {}
