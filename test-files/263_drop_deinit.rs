// Overwriting `*x` on a `Drop` type lowers to `drop(*x)` in `bb0[2]` followed
// by `*x = y` in `bb1[0]`. The drop weakens `*x` from `E` to `W`, and `*x`
// stays unpacked (`{x} -> {*x}` is not removed between the two) until `*x = y`
// writes the new value and restores `E`.
fn overwrite_drop(x: &mut String, y: String) {
    // PCG: bb0[2] pre_main: Weaken *x from E to W
    // PCG: bb1[0] pre_operands: *x: W
    // ~PCG: bb1[0] pre_operands: Remove Edge {x} -> {*x}
    // PCG: bb1[0] post_main: *x: E
    // PCG: bb1[1] pre_operands: Remove Edge {x} -> {*x}
    *x = y;
}

fn main() {}
