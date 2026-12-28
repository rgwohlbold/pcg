pub enum Pair<T, P> {
    Punctuated(T, P),
    End(T),
}

impl<T, P> Pair<T, P> {
    /// Extracts the syntax tree node from this punctuated pair, discarding the
    /// following punctuation.
    pub fn into_value(self) -> T {
        // `t` is moved out of `self`, so the collapse of `self` to write
        // capability does not make its future node current.
        // ~PCG: bb3[2] pre_operands: Unlabel lifetime projection self↓RegionsIn(T) FUTURE
        // ~PCG: bb4[2] pre_operands: Unlabel lifetime projection self↓RegionsIn(T) FUTURE
        match self {
            Pair::Punctuated(t, _) | Pair::End(t) => t,
        }
    }
}

fn main() {}
