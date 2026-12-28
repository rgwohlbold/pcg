// `this` has read capability at the loop head, because `_r` borrows it on
// the way back. Writing `*this.0` expands it with exclusive capability, which
// gives `this`'s lifetime projection a future node. The collapse to read
// capability after the join makes that node current, so reading `this.1`
// does not expand `this` next to it.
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
