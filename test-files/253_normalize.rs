// Normalization of opaque types in body locals and of associated types in
// function signatures.

// --- Opaque types in body locals ---

fn make_closure_ref<'a>(x: &'a mut i32) -> impl FnOnce() -> &'a mut i32 {
    // PCG: bb0[0] post_main: Add Edge aggregate {x before bb0[0]:PostOperands↓'?6} -> RETURN↓'?5
    move || x
}

fn make_closure_generic<T>(x: T) -> impl FnOnce() -> T {
    // PCG: bb0[0] post_main: Add Edge aggregate {x before bb0[0]:PostOperands↓RegionsIn(T)} -> RETURN↓RegionsIn(T)
    move || x
}

fn nested_opaque<T: std::fmt::Debug>(x: T) -> Option<impl std::fmt::Debug> {
    // PCG: bb0[2] post_main: Add Edge aggregate {_2 before bb0[2]:PostOperands↓RegionsIn(T)} -> RETURN↓RegionsIn(T)
    Some(x)
}

// --- Associated types in function signatures ---

trait Id {
    type Out;
}
impl<'a> Id for &'a u32 {
    type Out = &'a u32;
}

fn shorten<'a, 'b: 'a>(x: &'b u32) -> <&'a u32 as Id>::Out {
    x
}

// `shorten`'s normalized signature returns `&'a u32`, so `'b: 'a` connects
// `x`'s lifetime to the result.
fn call_shorten<'a, 'b: 'a>(x: &'b u32) -> &'a u32 {
    // PCG: bb0[3] post_main: Add Edge call shorten at bb0[3]: _3 before bb0[3]:PostOperands↓'?11 before bb0[3]:PostMain -> _2↓'?10
    shorten(x)
}

fn out<T: Id>(x: T) -> T::Out {
    unimplemented!()
}

// `T::Out` is normalized with the impl for `&'a u32`. The impl's `'a` is `x`'s
// lifetime, so `x` flows into the result.
fn call_out<'a>(x: &'a u32) -> &'a u32 {
    // PCG: bb0[3] post_main: Add Edge call out at bb0[3]: _3 before bb0[3]:PostOperands↓'?8 before bb0[3]:PostMain -> _2↓'?7
    out(x)
}

fn main() {}
