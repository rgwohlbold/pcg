pub(crate) struct BitsBuffer {
    bit_buffer: u32,
    bits_in_buffer: i32,
}

pub(crate) struct InputBuffer<'a> {
    pub bits: BitsBuffer,
    pub buffer: &'a [u8],
    pub read_bytes: usize,
}

impl<'a> InputBuffer<'a> {
    fn advance(&mut self, buf: usize) {
        // *(*self).buffer should be R because `buffer` is a shared reference
        // PCG: bb1[3] post_main: *(*self).buffer: R
        // `self` is used again after the write, so it gets its contents back
        // from `*self`, although `self` itself is an owned place.
        // PCG: bb1[4] pre_main: Add Edge *self↓'?10 FUTURE -> self↓'?10 FUTURE
        self.buffer = &self.buffer[buf..];
        self.read_bytes += buf;
    }
}

fn main() {
}
