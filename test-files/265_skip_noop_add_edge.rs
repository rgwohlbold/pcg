struct T<'a> {
    r: &'a i32,
}

fn read_twice<'a>(t: T<'a>) -> &'a i32 {
    // PCG: bb0[1] pre_operands: Add Edge {t↓'?7} -> {t.r↓'?7}
    let _x = t.r;
    let _p = &t;
    // Collapsing `t` for `&t` also collapsed `t↓'?7`, so unpacking `t` again
    // expands it again.
    // PCG: bb0[2] pre_operands: Remove Edge {t↓'?7} -> {t.r↓'?7}
    // PCG: bb0[6] pre_operands: Add Edge {t↓'?7} -> {t.r↓'?7}
    t.r
}

fn main() {}
