struct Pair<'a>(&'a mut i32, &'a mut i32);

fn borrow_aggregate_target(mut x: i32, mut y: i32) {
    let mut p = Pair(&mut x, &mut y);
    // Borrowing `p` mutably redirects the aggregate edge into `p`'s `FUTURE`
    // node so loans return from `p`'s post-borrow value.
    // PCG: bb0[16] post_main: aggregate {_4 before bb0[9]:PostOperands↓'?12, _6 before bb0[9]:PostOperands↓'?14} -> p↓'?11 FUTURE
    let q = &mut p;
    *q.0 += 1;
    let _ = (x, y);
}

struct Two<'a, 'b>(&'a mut i32, &'b i32);

fn borrow_second<'a, 'b>(p: &Two<'a, 'b>) -> &'b i32 {
    p.1
}

fn keep_place_while_aggregate_targets_it(mut x: i32, y: i32, c: bool) -> i32 {
    let p = Two(&mut x, &y);
    let r = borrow_second(&p);
    if c {
        let _ = p;
    } else {
        // `p`'s first lifetime expires here, but an aggregate edge still
        // targets `p`'s second lifetime (kept alive by `r`), so `p` must stay
        // `E` until that aggregate edge is removed.
        // PCG: bb3[0] pre_operands: p: E
        // ~PCG: bb3[0] pre_operands: Weaken p from E to W
        x += 1;
    }
    *r
}

fn main() {}
