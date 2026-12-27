fn borrow_aggregate_target(mut x: i32) {
    let mut p = (&mut x,);
    // Borrowing `p` mutably redirects the aggregate edge into `p`'s `FUTURE`
    // node so loans return from `p`'s post-borrow value.
    // PCG: bb0[7] post_main: aggregate {_3 before bb0[3]:PostOperands↓'?8} -> p↓'?7 FUTURE
    let q = &mut p;
    *q.0 += 1;
    let _ = x;
}

fn borrow_second<'a, 'b>(p: &(&'a mut i32, &'b i32)) -> &'b i32 {
    p.1
}

fn keep_place_while_aggregate_targets_it(mut x: i32, y: i32, c: bool) -> i32 {
    let p = (&mut x, &y);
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
