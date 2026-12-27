struct S;

fn f(mut opt: Option<S>, mut other: Option<S>, c: bool) {
    let _r = if c {
        &mut opt
    } else {
        if let Some(_s) = opt {}
        &mut other
    };
    // Moving `_s` out of `opt` makes `opt` uninitialized on the else path, so
    // when `_r` expires after the join, `opt` is restored to `W` (not `E`).
    // PCG: bb7[2] pre_operands: Restore capability W to opt
}

fn main() {}
