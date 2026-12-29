// `p.left = p.right` assigns a borrow directly to a part of `p`. When `p` is
// collapsed, the borrow is blocked by the lifetime projection of `p`, so that
// it does not end before the write through `p.left`, which still uses it.
struct Pair<'a> {
    left: &'a mut i32,
    right: &'a mut i32,
}

fn swap_fields() {
    let mut a = 1;
    let mut b = 2;
    let mut p = Pair {
        left: &mut a,
        right: &mut b,
    };
    let t = p.left;
    p.left = p.right;
    p.right = t;
    // PCG: bb0[32] pre_main: Replace Edge borrow: p.left in p = &mut  *p.right before bb0[30]:PreMain by borrow: p.left in p.left = &mut  *p.right before bb0[30]:PreMain
    // ~PCG: bb0[32] pre_operands: Remove Edge borrow: p.left before bb0[31]:PreOperands = &mut  *p.right before bb0[30]:PreMain
    // ~PCG: bb0[32] pre_operands: Restore capability E to b
    *p.left = 20;
    // PCG: bb0[33] pre_operands: Restore capability E to b
    let _y = b;
}

fn main() {}
