// Normalization of opaque types in body locals and of associated types in
// function signatures.

// --- Opaque types in body locals ---

fn make_closure_ref<'a>(x: &'a mut i32) -> impl FnOnce() -> &'a mut i32 {
    // PCG: bb0[0] post_main: Add Edge x before bb0[0]:PostOperands↓'?6 -> RETURN↓'?5
    move || x
}

fn make_closure_generic<T>(x: T) -> impl FnOnce() -> T {
    // PCG: bb0[0] post_main: Add Edge x before bb0[0]:PostOperands↓RegionsIn(T) -> RETURN↓RegionsIn(T)
    move || x
}

fn nested_opaque<T: std::fmt::Debug>(x: T) -> Option<impl std::fmt::Debug> {
    // PCG: bb0[2] post_main: Add Edge _2 before bb0[2]:PostOperands↓RegionsIn(T) -> RETURN↓RegionsIn(T)
    Some(x)
}

// --- Associated types in function signatures ---

trait First {
    type Out;
}

struct S<'a>(&'a u32);

impl<'a> First for S<'a> {
    type Out = &'a u32;
}

fn first_assoc<'a, 'b>(x: S<'a>, _y: std::cell::Cell<&'b u32>) -> <S<'a> as First>::Out {
    x.0
}

// `first_assoc`'s normalized signature returns `&'a u32`, so `'b` cannot flow
// into the result even though `Cell` forces both caller lifetimes to `'c`.
fn call_first_assoc<'c>(x: S<'c>, y: std::cell::Cell<&'c u32>) -> &'c u32 {
    // PCG: bb0[5] post_main: Add Edge call first_assoc at bb0[5]: _4 before bb0[5]:PostOperands↓'?8 before bb0[5]:PostMain -> _3↓'?7
    // ~PCG: bb0[5] post_main: Add Edge call first_assoc at bb0[5]: _5 before bb0[5]:PostOperands↓'?9 before bb0[5]:PostMain -> _3↓'?7
    // ~PCG: bb0[5] post_main: Add Edge call first_assoc at bb0[5]: [_4 before bb0[5]:PostOperands↓'?8 before bb0[5]:PostMain, _5 before bb0[5]:PostOperands↓'?9 before bb0[5]:PostMain] -> [_3↓'?7]
    first_assoc(x, y)
}

fn main() {}
