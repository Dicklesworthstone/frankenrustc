//! Filling one vector from several threads.
//!
//! [`fill`] hands out the empty memory of a vector as a [`Gap`]. A gap can be split, and each part goes to another
//! thread. What a thread has written it holds as [`Filled`]. Neighbours join, and only the whole becomes the vector.
//! If anything panics, the values written so far are dropped, each once.

use std::marker::PhantomData;
use std::mem;
use std::ptr;

/// Ties gaps and filled parts to one call of [`fill`]: this type is invariant in `'v`.
type Brand<'v> = PhantomData<fn(&'v ()) -> &'v ()>;

/// Neighbouring places without values.
pub struct Gap<'v, R> {
    start: *mut R,
    len: usize,
    brand: Brand<'v>,
}

/// Neighbouring places with values.
pub struct Filled<'v, R> {
    start: *mut R,
    len: usize,
    brand: Brand<'v>,
    values: PhantomData<R>,
}

/// Fills a gap from its start.
pub struct Writer<'v, R> {
    filled: Filled<'v, R>,
    room: usize,
}

// SAFETY: a gap is the only access to its places, and gives away values of `R` only.
unsafe impl<R: Send> Send for Gap<'_, R> {}
// SAFETY: as above, and it owns its values.
unsafe impl<R: Send> Send for Filled<'_, R> {}

/// Makes a vector of `len` values. `body` has to fill the whole gap.
pub fn fill<R>(len: usize, body: impl for<'v> FnOnce(Gap<'v, R>) -> Filled<'v, R>) -> Vec<R> {
    let mut values = Vec::with_capacity(len);
    let start: *mut R = values.as_mut_ptr();
    let filled = body(Gap { start, len, brand: PhantomData });
    assert!(filled.start == start && filled.len == len, "{} of {len} places are filled", filled.len);
    mem::forget(filled);
    // SAFETY: the brand shows that `filled` came from this gap. It covered `len` places from the start, so all of them
    // hold values, which now belong to the vector.
    unsafe { values.set_len(len) };
    values
}

impl<'v, R> Gap<'v, R> {
    /// Splits off the places from `at` on.
    pub fn split_at(self, at: usize) -> (Self, Self) {
        assert!(at <= self.len, "split at {at} of {}", self.len);
        // SAFETY: `at` is inside the gap or at its end.
        let middle = unsafe { self.start.add(at) };
        let right = Gap { start: middle, len: self.len - at, brand: PhantomData };
        (Gap { start: self.start, len: at, brand: PhantomData }, right)
    }

    /// Starts to fill the gap.
    pub fn writer(self) -> Writer<'v, R> {
        let filled = Filled { start: self.start, len: 0, brand: PhantomData, values: PhantomData };
        Writer { filled, room: self.len }
    }
}

impl<'v, R> Writer<'v, R> {
    /// Fills the next place.
    #[inline]
    pub fn push(&mut self, value: R) {
        assert!(self.room > 0, "the gap is full");
        // SAFETY: there is room, so the place after the filled ones belongs to this writer and holds no value.
        unsafe { self.filled.start.add(self.filled.len).write(value) };
        self.filled.len += 1;
        self.room -= 1;
    }

    /// Returns what is filled and what is left.
    pub fn finish(self) -> (Filled<'v, R>, Gap<'v, R>) {
        // SAFETY: the filled places and the room are parts of one gap.
        let start = unsafe { self.filled.start.add(self.filled.len) };
        (self.filled, Gap { start, len: self.room, brand: PhantomData })
    }
}

impl<R> Filled<'_, R> {
    /// Joins this part with the one that follows it.
    pub fn join(mut self, right: Self) -> Self {
        assert!(self.start.wrapping_add(self.len) == right.start, "the parts are no neighbours");
        self.len += right.len;
        mem::forget(right);
        self
    }
}

impl<R> Drop for Filled<'_, R> {
    fn drop(&mut self) {
        // SAFETY: the places hold values that belong to `self`.
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(self.start, self.len)) }
    }
}
