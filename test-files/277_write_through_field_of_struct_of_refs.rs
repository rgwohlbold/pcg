// The write through `p.left` expands `p`, which is then collapsed again. The
// borrows whose references are stored in `p.left` and `p.right` are blocked by
// the lifetime projections of these parts while `p` is expanded, and by the
// current one of `p` after the collapse, not by an outdated version of it.
struct Pair<'a> {
    left: &'a mut i32,
    right: &'a mut i32,
}

fn read_back() {
    let mut a = 5;
    let mut b = 6;
    let p = Pair {
        left: &mut a,
        right: &mut b,
    };
    *p.left = 50;
    // PCG: bb0[21] post_main: borrow: p.right in p.right = &mut  (*_7) before bb0[19]:PreMain
    // PCG: bb0[22] pre_operands: borrow: p.left in p = &mut  (*_5) before bb0[20]:PreMain
    // PCG: bb0[22] pre_operands: borrow: p.right in p = &mut  (*_7) before bb0[19]:PreMain
    // ~PCG: bb0[22] pre_operands: borrow: p.left in p <before bb0[21]:PreMain> = &mut  (*_5) before bb0[20]:PreMain
    let _x = *p.left;
    // The borrow ends at the reference: `p` is expanded down to it first.
    // PCG: bb0[24] pre_operands: Remove Edge borrow: p.left in p.left = &mut  (*_5) before bb0[20]:PreMain
    // PCG: bb0[24] pre_operands: Restore capability E to a
    let _y = a;
}

fn main() {}
