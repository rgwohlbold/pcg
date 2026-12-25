// A view that one path to a join has (`t`'s projection expanded by reading
// `t.r`) and the other cannot have (writing `t.r` gives `t`'s projection a
// future node) is removed at the join, so that the read after it expands
// `t`'s projection once on every path.

struct T<'a> {
    n: i32,
    r: &'a i32,
}

fn write_on_one_path_read_on_other<'a>(mut t: T<'a>, y: &'a i32, c: bool) -> &'a i32 {
    let n = &mut t.n;
    if c {
        t.r = y;
    } else {
        let _x = t.r;
    }
    // PCG: bb2 -> bb3: Remove Edge {t↓'?9} -> {t.r↓'?9} under conditions bb0 -> bb2
    *n += 1;
    let z = t.r;
    // PCG: bb4[2] post_main: {t↓'?9} -> {t.r↓'?9}
    // ~PCG: bb4[2] post_main: {t↓'?9} -> {t.r before bb4[1]:PreOperands↓'?9} under conditions bb0 -> bb2
    z
}

fn main() {}
