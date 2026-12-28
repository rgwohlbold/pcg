// The call stores what the caller lent `y` in `*x`. When the reborrow `_4` of
// `*x` passed to the call dies, `*x` has already been restored, so the call's
// post-state for `_4` stays where it flows into `*x`: the call's edge and the
// caller's edges into `x` and `y` are kept until the return.
fn store<'a, 'b>(x: &'a mut &'b mut i32, y: &'b mut i32) {
    *x = y;
}

fn pass_on<'a, 'b>(x: &'a mut &'b mut i32, y: &'b mut i32) {
    store(x, y);
    // PCG: bb1[4] pre_operands: Remote(_1)↓'?7 -> x↓'?7 before bb0[2]:PreOperands
    // PCG: bb1[4] pre_operands: Remote(_2)↓'?8 -> y↓'?8 before bb0[4]:PreOperands
}

// The same through a local reborrow `r` of `*x`: when `r` dies, what flows
// from it into `*x` is still owed to the caller.
fn store_through_reborrow<'a, 'b>(x: &'a mut &'b mut i32, y: &'b mut i32) {
    let r = &mut *x;
    *r = y;
    // PCG: bb0[9] pre_operands: Remote(_1)↓'?7 -> x↓'?7 before bb0[1]:PreOperands
    // PCG: bb0[9] pre_operands: Remote(_2)↓'?8 -> y↓'?8 before bb0[4]:PreOperands
}

fn main() {}
