struct Node<'a> {
    val: i32,
    next: Option<&'a mut Node<'a>>,
}

// The lifetime contents of `n2` have an edge to both lifetime projections of
// `n3`, the one for the reference and the one for the contents, but are passed
// on to the latter only. When the edge to the former is removed, `n3` still
// holds the reference, which it needs to give back the borrow of `n2`.
fn move_option() {
    let mut n2 = Node { val: 2, next: None };
    let n1 = Some(&mut n2);
    let n3 = n1;
}

fn main() {}
