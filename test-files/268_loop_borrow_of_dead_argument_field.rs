// `c` is dead, so `(*c).0`'s future node is kept for the caller. When the
// loop abstraction that blocks `(*c).0` is removed, only that future node is
// left, so `(*c).0` gets no capability back: it is no longer a node.
pub fn f<A>(c: &mut (Option<A>,)) {
    for _ in &mut c.0 {}
}

fn main() {}
