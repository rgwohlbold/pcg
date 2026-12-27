// `_x` is moved out of the call's result, which then holds the borrow of
// `e.0` only through its own future node. That node does not go back to the
// caller, so the borrow ends with `_x` and `e.0` can be read again.
fn f<'b>(_: &'b mut &u32) -> (&'b mut u32,) {
    todo!()
}

fn g(mut e: (&u32,)) {
    // PCG: bb1[4] pre_operands: Restore capability E to e.0
    let (_x,) = f(&mut e.0);
    let _y = e.0;
}

fn main() {}
