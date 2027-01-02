struct Pair<'a> {
    a: &'a mut i32,
    b: &'a mut i32,
}

fn store(p: &mut Pair<'_>, x: i32) -> Result<(), ()> {
    *p.a = x;
    *p.b = x;
    Ok(())
}

// Where `p` ends, the borrows of `x` and `y` are in the graph twice: blocked by
// `p`'s current contents on the paths without a call, and by a snapshot of them
// on those with one. Each is given back once, on all paths.
fn lent_on_some_paths(s: &[bool; 3]) -> Result<(), ()> {
    let mut x = 1;
    let mut y = 2;
    {
        let mut p = Pair {
            a: &mut x,
            b: &mut y,
        };
        if s[0] {
            store(&mut p, 1)?
        }
        if s[1] {
            store(&mut p, 2)?
        }
        if s[2] {
            store(&mut p, 3)?
        }
    }
    x = 3;
    Ok(())
}

fn main() {}
