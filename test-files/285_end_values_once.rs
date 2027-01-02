// When a value ends, it gives back all the borrows whose references are stored
// in it at once: it is expanded to all the references, they give back their
// borrows, and only then the expansions are removed. Before, it was expanded and
// collapsed once per borrow, although it held nothing after the first time.

struct Node<'a> {
    val: i32,
    next: Option<&'a mut Node<'a>>,
}

struct Pair<'a> {
    a: &'a mut i32,
    b: &'a mut i32,
}

// `n1` and `n2` each hold a reference and the contents of the node behind it
// with the same lifetime.
fn read_through_head() {
    // `n2` gets its contents back from the reference stored in `n1`, and `n3`
    // from the one stored in `n2`.
    // PCG: bb5[0] pre_operands: Replace Edge n1↓'?34 -> (*_10) before bb0[29]:PreMain↓'?40 FUTURE under conditions bb0 -> bb5 by n1.next@Some.0↓'?34 -> (*_10) before bb0[29]:PreMain↓'?40 FUTURE under conditions bb0 -> bb5
    // PCG: bb5[0] pre_operands: Replace Edge n2↓'?27 -> (*_6) before bb0[17]:PreMain↓'?33 FUTURE under conditions bb0 -> bb5 by n2.next@Some.0↓'?27 -> (*_6) before bb0[17]:PreMain↓'?33 FUTURE under conditions bb0 -> bb5
    let mut n3 = Node { val: 3, next: None };
    let mut n2 = Node {
        val: 2,
        next: Some(&mut n3),
    };
    let n1 = Node {
        val: 1,
        next: Some(&mut n2),
    };
    if let Some(r) = n1.next {
        assert!(r.val == 2);
    }
}

// Reading `n1.val` expands `n1`, so the value that ends is the part `n1.next`,
// while the edge that gives `n2` its contents back starts at `n1`.
fn read_head() {
    // PCG: bb0[20] pre_operands: Replace Edge n1↓'?13 -> (*_6) before bb0[17]:PreMain↓'?19 FUTURE by n1.next@Some.0↓'?13 -> (*_6) before bb0[17]:PreMain↓'?19 FUTURE
    let mut n2 = Node { val: 2, next: None };
    let n1 = Node {
        val: 1,
        next: Some(&mut n2),
    };
    let a = n1.val;
}

// `p` holds two references with the same lifetime.
fn two_references() {
    let mut x = 1;
    let mut y = 2;
    let p = Pair {
        a: &mut x,
        b: &mut y,
    };
    *p.a = 5;
    *p.b = 6;
    assert!(x == 5);
    assert!(y == 6);
}

fn main() {}
