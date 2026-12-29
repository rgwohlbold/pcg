// `_r` borrows `this` on the way back to the loop head, and only one branch
// writes `*this.0`, which expands `this`. `this` is collapsed again before the
// join, so reading `this.1` after it does not expand `this` a second time.
pub fn f(this: (&mut u8, &u8), b: bool) {
    loop {
        let _a = *this.1;
        let _r = &this;
        if b {
            *this.0 = 0;
        }
        if *this.1 == 0 {
            return;
        }
    }
}

fn main() {}
