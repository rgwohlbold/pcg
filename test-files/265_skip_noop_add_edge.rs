struct T<'a> {
    r: &'a i32,
}

fn read_twice<'a>(t: T<'a>) -> &'a i32 {
    // PCG: bb0[1] pre_operands: Add Edge {t↓'?7} -> {t.r↓'?7}
    let _x = t.r;
    let _p = &t;
    // `t` was collapsed for `&t` while `{t↓'?7} -> {t.r↓'?7}` stayed in the
    // borrow graph; unpacking `t` again must not record a duplicate `Add Edge`.
    // ~PCG: bb0[6] pre_operands: Add Edge {t↓'?7} -> {t.r↓'?7}
    t.r
}

fn main() {}
