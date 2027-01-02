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

// Where `set` ends, the borrows of `written` and `n` are in the graph twice:
// blocked by `set`'s current contents on the paths without a call, and by a
// snapshot of them on those with one. Each is given back once, on all paths.
fn called_on_some_paths(s: &[bool; 3], n: &mut i32) -> Result<(), ()> {
    let mut written = false;
    {
        let mut set = |x: i32| {
            *n = x;
            written = true;
            Ok(())
        };
        if s[0] {
            set(1)?
        }
        if s[1] {
            set(2)?
        }
        if s[2] {
            set(3)?
        }
    }
    if written {
        return Err(());
    }
    Ok(())
}

fn main() {}
