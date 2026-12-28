// The call to `take` moves a reborrow of the local `a`, not a reference
// behind an argument, so nothing it holds is owed to the caller: the call
// ends when the reborrow dies and `a` can be moved out again.
pub struct Z<T> {
    a: T,
}

fn consume<I>(it: &mut I) -> &mut I {
    it
}

fn take<I>(_it: I) {}

pub fn f<T>(z: Z<T>) -> T {
    let Z { mut a } = z;
    take(consume(&mut a));
    // PCG: bb2[3] pre_operands: a: E
    a
}

fn main() {}
