// `s` is reborrowed through `pair` before an `if` and again on one branch.
// After the join, the edges of the two branches share node names (`pair` is
// current on the path that skips the branch and labelled on the other), so
// following them from the loop head without their conditions ran into a cycle.
// No execution takes edges of both branches.

fn split<'a>(s: &'a [u8]) -> (&'a [u8], &'a [u8]) {
    (s, s)
}

pub fn f(mut s: &[u8], c: bool) {
    let mut pair: (&[u8], &[u8]);
    pair = split(s);
    s = pair.1;
    if c {
        pair = split(s);
        s = pair.1;
    }
    while c {
        s = split(s).1;
    }
}
