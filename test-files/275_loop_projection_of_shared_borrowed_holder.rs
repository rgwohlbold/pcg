// `_r` borrows all of `this`, so `this` is live at the loop head although
// `this.1` is read before that. The loop writes `*this.0`, so it needs `this`
// at `E` at its head and must report `this↓'?5` at `E`. The write expands
// `this`, which is collapsed again before the next iteration.
fn f(this: (&mut u8, u8)) {
    // PCG: bb1[0] pre_operands: this: E
    // ~PCG: bb2 -> bb1: unpack this with capability R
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
