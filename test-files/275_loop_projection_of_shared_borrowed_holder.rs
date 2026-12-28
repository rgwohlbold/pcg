// `this` has only read capability at the loop head, yet the loop writes
// `*this.0`, so `this↓'?5` must be reported at `E`, not capped to `R`.
fn f(this: (&mut u8, u8)) {
    // PCG: bb1[0] pre_operands: this: R
    // PCG: bb1 loop invariant: this: R
    // PCG: bb1 loop invariant: this↓'?5: E
    // ~PCG: bb1 loop invariant: this↓'?5: R
    loop {
        let _a = this.1;
        let _r = &this;
        *this.0 = 0;
    }
}

fn main() {}
