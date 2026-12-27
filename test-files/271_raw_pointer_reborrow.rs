// A raw pointer can be used while its target is reborrowed, so its lifetime
// projection gets no future node when `*p` is expanded. Otherwise `p↓` is
// given back nothing when the reborrow ends, and copying `p` makes its current
// version while the future node still exists.
pub fn f<T>(p: *mut T) -> *mut T {
    // ~PCG: bb0[2] pre_operands: Add Edge *p↓RegionsIn(T) -> p↓RegionsIn(T) FUTURE
    let _r = unsafe { &mut *p };
    p
}
