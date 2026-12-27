fn borrow_aggregate_target(mut x: i32) {
    let mut p = (&mut x,);
    // Borrowing `p` mutably redirects the aggregate edge into `p`'s `FUTURE`
    // node so loans return from `p`'s post-borrow value.
    // PCG: bb0[7] post_main: aggregate {_3 before bb0[3]:PostOperands↓'?5} -> p↓'?4 FUTURE
    let _q = &mut p;
}

fn borrow_second<'a, 'b>(p: &(&'a mut i32, &'b i32)) -> &'b i32 {
    p.1
}

fn keep_place_while_aggregate_targets_it(mut x: i32, y: i32) -> i32 {
    let p = (&mut x, &y);
    let r = borrow_second(&p);
    // `p`'s first lifetime expires after `let _ = p`, while an aggregate edge
    // still targets its second lifetime (kept alive by `r`), so `p` stays `E`
    // until the second aggregate edge is removed at `bb1[5]`.
    // PCG: bb1[4] pre_operands: p: E
    // ~PCG: bb1[4] pre_operands: Weaken p from E to W
    // PCG: bb1[5] pre_operands: Weaken p from E to W
    let _ = p;
    *r
}

fn main() {}
