//! Handles, and the mark by which builds with debug assertions tell the arenas apart.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::num::NonZero;

/// The handle of a value in an arena. Four bytes, also inside an `Option`, in builds without debug assertions.
///
/// Handles have no order: which value got which number depends on the schedule, so no output may depend on it.
pub struct Id<T> {
    /// The index plus one.
    number: NonZero<u32>,
    mark: Mark,
    of: PhantomData<fn() -> T>,
}

/// The handle of consecutive values in an arena.
pub struct Slice<T> {
    /// Means nothing if `len` is zero.
    pub(crate) first: Id<T>,
    pub(crate) len: u32,
}

impl<T> Id<T> {
    /// `index` is less than `u32::MAX`.
    pub(crate) fn new(index: u32, mark: Mark) -> Self {
        Id { number: NonZero::new(index.wrapping_add(1)).expect("an arena is full"), mark, of: PhantomData }
    }

    /// The number of the value in its arena, for tables beside it.
    pub fn index(self) -> u32 {
        self.number.get() - 1
    }

    /// The number of the value, after a check that `arena` is its arena.
    #[track_caller]
    pub(crate) fn index_in(self, arena: Mark) -> u32 {
        self.mark.check(arena);
        self.index()
    }
}

impl<T> Slice<T> {
    /// How many values there are.
    pub fn len(self) -> usize {
        self.len as usize
    }

    /// Whether there are none.
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

// Derived implementations would ask the same of `T`.
impl<T> Clone for Id<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Id<T> {}
impl<T> PartialEq for Id<T> {
    fn eq(&self, other: &Self) -> bool {
        self.number == other.number && self.mark == other.mark
    }
}
impl<T> Eq for Id<T> {}
impl<T> Hash for Id<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.number.hash(state);
    }
}
impl<T> fmt::Debug for Id<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.index())
    }
}

impl<T> Clone for Slice<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Slice<T> {}
impl<T> fmt::Debug for Slice<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}+{}", self.first.index(), self.len)
    }
}

/// Tells an arena from others, and from itself before a reset. Empty without debug assertions.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Mark(#[cfg(debug_assertions)] u32);

impl Mark {
    #[cfg(debug_assertions)]
    pub fn new() -> Mark {
        use std::sync::atomic::{AtomicU32, Ordering};
        static NEXT: AtomicU32 = AtomicU32::new(0);
        Mark(NEXT.fetch_add(1, Ordering::Relaxed))
    }

    #[cfg(not(debug_assertions))]
    pub fn new() -> Mark {
        Mark()
    }

    #[track_caller]
    fn check(self, arena: Mark) {
        // Always true without debug assertions.
        assert!(self == arena, "a handle of another arena, or from before a reset");
    }
}
