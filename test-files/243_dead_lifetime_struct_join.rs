// A struct whose lifetime is dead on one branch must still join with a branch
// that reads through it.
struct Ctx {
    r: i32,
}

impl Ctx {
    fn row(&self) -> &i32 {
        &self.r
    }
}

struct T<'a> {
    ctx: &'a mut Ctx,
    valid: bool,
}

fn arg<'a>(t: T<'a>) -> Option<&'a i32> {
    // PCG: bb3[0] pre_operands: Weaken t from E to W
    if t.valid { Some(t.ctx.row()) } else { None }
}

fn local<'a>(t: T<'a>) -> Option<&'a i32> {
    // `u` is W on the `else` branch and read-expanded on the other, so the
    // join leaves it without capability until its StorageDead.
    // PCG: bb3[0] pre_operands: Weaken u from E to W
    // ~PCG: bb4[0] pre_operands: u: W
    // ~PCG: bb4[0] pre_operands: u: R
    // PCG: bb4[1] pre_main: Restore capability W to u.ctx
    // PCG: bb4[1] pre_main: Restore capability W to u.valid
    let u = t;
    if u.valid { Some(u.ctx.row()) } else { None }
}

struct W<'a> {
    f: &'a mut i32,
}

fn written(w: W<'_>, c: bool) {
    // What the caller is still owed stays in the graph until the return, so
    // the loans of `w.f` are not handed back here and `w.f` is packed back
    // into `w` with E, without an aggregate claiming that `w` holds them.
    // PCG: bb1[1] pre_operands: Restore capability E to w.f
    // ~PCG: bb1[1] pre_operands: aggregate
    if c {
        *w.f = 1;
    }
}

fn main() {}
