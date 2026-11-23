struct List<T> {
    head: T,
    tail: Option<Box<List<T>>>,
}

fn f<'a>(mut list: List<&'a mut i32>, s: &'a mut i32) -> List<&'a mut i32> {
    let h1 = list.head;
    list.head = s;

    // After list is re-packed, its memory comes from _4 after bb0[4]↓'?10
    // (reborrow of s for list.head) and the old version of list for list.tail


// PCG: bb0[6] pre_operands: _4 before bb0[5]:PostOperands↓'?10 -> list.head before bb0[6]:PreOperands↓'?7
// PCG: bb0[6] pre_operands: borrow: _4 before bb0[5]:PostOperands = &mut  *s
// PCG: bb0[6] pre_operands: list.tail before bb0[6]:PreOperands↓'?7 -> list↓'?7
// PCG: bb0[6] pre_operands: list↓'?7 before bb0[1]:PreOperands -> list↓'?7
// PCG: bb0[6] pre_operands: {list↓'?7 before bb0[1]:PreOperands} -> {list.head before bb0[1]:PostOperands↓'?7, list.tail before bb0[6]:PreOperands↓'?7}

    // PCG: bb0[7] post_main: Add Edge list before bb0[7]:PostOperands↓'?7 -> RETURN↓'?6
    list
}

fn main(){}
