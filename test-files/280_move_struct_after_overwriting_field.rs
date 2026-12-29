struct Pair<'a> {
    left: &'a mut i32,
    right: &'a mut i32,
}

// `p`'s contents before the write to `p.left` have passed to the later versions
// of `p`, and `q` holds them after the move. So removing the expansion of `p`'s
// earlier version returns nothing to it.
fn f<'a>(mut p: Pair<'a>, c: &'a mut i32) {
    // PCG: bb0[8] pre_operands: Forget Edge {p before bb0[5]:PostOperands↓'?6 before bb0[2]:PreMain} -> {p.left before bb0[2]:PreMain↓'?6, p.right before bb0[3]:PreOperands↓'?6}
    p.left = c;
    let q = p;
    *q.left = 1;
}

fn main() {}
