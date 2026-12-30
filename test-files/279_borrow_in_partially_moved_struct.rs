// Moving `w.other` out expands `w`, and the borrow of `x` ends while `w` is
// still expanded. The lifetime projection of `w` is expanded down to `w.r` to
// end the borrow, and collapsed again before `w.r`, now dead, is weakened.
struct W<'a> {
    r: &'a mut i32,
    other: Box<i32>,
}

fn f(b: Box<i32>) {
    let mut x = 0;
    let w = W {
        r: &mut x,
        other: b,
    };
    *w.r = 5;
    let _other = w.other;
    // PCG: bb1[7] pre_operands: Restore capability E to x
    x = 1;
}

fn main() {}
