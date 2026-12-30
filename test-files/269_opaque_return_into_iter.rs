// The call's result type is `<Option<u32> as IntoIterator>::IntoIter`, an
// associated type of the revealed opaque type, and the signature's is
// `option::IntoIter<u32>`. They are compared after normalizing both.
fn g() -> impl IntoIterator {
    None::<u32>
}

pub fn f() {
    g().into_iter();
}

fn main() {}
