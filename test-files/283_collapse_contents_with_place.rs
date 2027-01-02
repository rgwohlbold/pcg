struct T<'a> {
    r: &'a i32,
    n: i32,
}

// Copying `t.r` leaves `t` its lifetime contents, so they are collapsed along
// with `t` while `y` is live. What `y` holds flows out of `t` from then on.
fn write_after_copy<'a>(t: &mut T<'a>, o: &'a i32) -> i32 {
    // PCG_LIFETIME_DISPLAY: t 1 'a
    // PCG_LIFETIME_DISPLAY: y 0 'y
    // PCG: bb0[2] pre_operands: Fold {t↓'a} -> {*t before bb0[2]:PreOperands↓'a}
    // PCG: bb0[3] pre_operands: t↓'a -> y↓'y
    // PCG: bb0[6] pre_operands: t↓'a before bb0[5]:PreMain -> y↓'y
    let y = t.r;
    t.r = o;
    *y
}

fn use_whole<'a>(_t: &mut T<'a>) {}

// The call needs all of `t`, including its lifetime contents.
fn call_after_copy<'a>(t: &mut T<'a>) -> i32 {
    let y = t.r;
    use_whole(t);
    *y
}

fn write_back<'a>(t: &mut T<'a>) {
    let y = t.r;
    t.r = y;
}

fn owned<'a>(mut t: T<'a>) -> i32 {
    // PCG_LIFETIME_DISPLAY: t 0 'a
    // PCG_LIFETIME_DISPLAY: y 0 'y
    // PCG: bb0[2] pre_operands: Fold {t↓'a} -> {t.r↓'a}
    // PCG: bb0[3] pre_operands: t↓'a -> y↓'y
    let y = t.r;
    t.r = y;
    *y
}

fn main() {}
