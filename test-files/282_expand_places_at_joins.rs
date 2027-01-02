// A place that one path to a join has expanded for reading, and that the other
// path can read, is expanded on both paths.

struct Container<'a> {
    original: &'a i32,
    data: i32,
}

// `r` may still borrow from `*c.original` after the join, so `c` stays
// expanded on the path that borrows.
fn expand_unexpanded_local<'a>(c: &mut Container<'a>, b: bool) -> i32 {
    // PCG: bb2 -> bb3: Add Edge {c} -> {*c} under conditions bb0 -> bb2
    // PCG: bb2 -> bb3: Add Edge {*c} -> {(*c).original, (*c).data} under conditions bb0 -> bb2
    // PCG: bb2 -> bb3: Add Edge {(*c).original} -> {*(*c).original} under conditions bb0 -> bb2
    // PCG: bb3[0] pre_operands: {(*c).original} -> {*(*c).original}
    // PCG: bb3[0] pre_operands: *(*c).original: R
    let r: &i32 = if b { &*c.original } else { &5 };
    let y = *c.original;
    *r + y
}

// `m` keeps `c` expanded on both paths, but only one expands `c.original`.
fn expand_unexpanded_field<'a>(c: &mut Container<'a>, b: bool) -> i32 {
    // PCG: bb2 -> bb3: Add Edge {(*c).original} -> {*(*c).original} under conditions bb0 -> bb2
    // PCG: bb3[0] pre_operands: {(*c).original} -> {*(*c).original}
    // PCG: bb3[0] pre_operands: *(*c).original: R
    let m = &mut c.data;
    let r: &i32 = if b { &*c.original } else { &5 };
    *m = 1;
    *r
}

struct Flagged<'a> {
    data: &'a mut i32,
    flag: &'a mut bool,
}

fn has_flag(f: &Flagged<'_>) -> bool {
    *f.flag
}

// The loop uses all of `f`, so its head collapses `f`, and only an older version
// of `f.data` is still expanded to `*f.data`, from which `r` borrows.
fn expand_after_loop<'a>(f: Flagged<'a>, b: bool) -> i32 {
    // PCG: bb5 -> bb7: Add Edge {f.data} -> {*f.data} under conditions bb0 -> bb1, bb3 -> bb5
    // PCG: bb7[0] pre_operands: *f.data: R
    let r = &*f.data;
    *f.flag = true;
    if b {
        while has_flag(&f) {
            *f.flag = false;
        }
    }
    let y = *f.data;
    *r + y
}

enum Value {
    Left(i32),
    Right(i32),
}

// On the other path, `v` is `Right`, which cannot be expanded to `Left`.
fn keep_variant_on_one_path(v: &mut Value) -> i32 {
    let r: &i32 = match *v {
        Value::Left(ref x) => x,
        Value::Right(_) => &5,
    };
    let y = match *v {
        Value::Left(x) | Value::Right(x) => x,
    };
    *r + y
}

fn main() {}
