// Borrows inside `x` flow into the returned `impl Debug`, whose hidden type is
// `T`. Normalizing opaque types in the body's locals replaces `impl Debug`
// with `T`, so the edge into `RETURN` is added.
fn f<T: std::fmt::Debug>(x: T) -> impl std::fmt::Debug {
    // PCG: bb0[0] post_main: Add Edge x before bb0[0]:PostOperands↓RegionsIn(T) -> RETURN↓RegionsIn(T)
    x
}

fn main() {}
