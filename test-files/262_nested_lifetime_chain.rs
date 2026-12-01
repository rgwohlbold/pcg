// A chain of nodes, each holding a reborrow of the previous one through a
// lifetime that also appears in the referent's type. All loans end at
// `StorageDead(_10)`, and their edges expire in that step. When the future
// node of a dereferenced reference was kept, it blocked the future node of
// its referent, which in turn blocked the node holding the reborrow: the
// edges stayed a step longer than the loans, while `n1` and `n2` already had
// their capability back.
struct Node<'a> {
    val: i32,
    next: Option<&'a mut Node<'a>>,
}

fn main() {
    let mut n1 = Node { val: 1, next: None };
    let mut n2 = Node { val: 2, next: Some(&mut n1) };
    // PCG: bb0[29] pre_operands: Remove Edge borrow: _6 before bb0[17]:PreMain <before bb0[11]:PreOperands> = &mut  n1
    // PCG: bb0[29] pre_operands: Remove Edge borrow: _10 <before bb0[23]:PreOperands> = &mut  n2
    // ~PCG: bb0[29] post_main: borrow: _6 before bb0[17]:PreMain <before bb0[11]:PreOperands> = &mut  n1
    // ~PCG: bb0[29] post_main: borrow: _10 before bb0[29]:PreMain <before bb0[23]:PreOperands> = &mut  n2
    let n3 = Node { val: 3, next: Some(&mut n2) };
}
