// At a loop head, a lifetime projection is reported with what the loop does to
// its referents, not lowered to the holder's capability there. Here `this` has
// only read capability at the head, but the shared borrow `_r` ends before the
// loop writes what `this.0` refers to.
fn f(this: (&mut u8, u8), b: bool) {
    // PCG: bb1 loop invariant: this: R
    // PCG: bb1 loop invariant: this↓'?5: E
    // ~PCG: bb1 loop invariant: this↓'?5: R
    loop {
        let _a = this.1;
        let _r = &this;
        if b {
            *this.0 = 0;
        }
    }
}

fn main() {}
