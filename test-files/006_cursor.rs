pub(crate) struct Reject;
type PResult<'a, O> = Result<(Cursor<'a>, O), Reject>;
#[derive(Copy, Clone)]
pub(crate) struct Cursor<'a> {
    pub(crate) rest: &'a str,
    pub(crate) off: u32,
}
fn ident_not_raw<'a>(input: Cursor<'a>) -> PResult<&'a str> {
    todo!()
}

fn literal_suffix<'a>(input: Cursor<'a>) -> Cursor<'a> {
    match ident_not_raw(input) {
        Ok((input, _)) => input,
        Err(Reject) => input,
    }
    // On the `Err` path the result was only written, so the join adds no
    // view of its `Ok` variant there.
    // ~PCG: bb4 -> bb6: Add Edge {_2↓'?8} -> {(_2@Ok)↓'?8} (guide=Downcast(Some("Ok"), 0)) under conditions bb1 -> bb4
}

fn main() {}
