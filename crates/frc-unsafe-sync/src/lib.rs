//! What the compute lane needs below the level of safe Rust.
//!
//! - [`Task`] is a piece of work behind one thin pointer. [`lend`] makes one from a closure on the caller's stack, and
//!   [`scope`] makes many on the heap. Both may borrow from their caller, because neither returns before every task has
//!   run or was given back.
//! - [`chase_lev`] and [`locked`] are two deques with one interface. The first is fast. The second is obviously right,
//!   serves as reference in the tests, and is the fallback.
//! - [`Sleep`] lets idle threads sleep without losing a wake-up.
//! - [`fill()`] fills one vector from several threads, each value at its own place.
//!
//! A slot of a deque is an atomic pointer, so even a mistake in the deque's protocol is no data race. But [`Task`] relies
//! on the deques to hand out each pointer once, and that is what the loom tests check.

mod chase_lev_deque;
mod fill;
mod locked_deque;
mod primitives;
mod sleep;
mod task;

/// The deque of Chase and Lev, with the memory orderings of Lê, Pop, Cohen and Zappa Nardelli (PPoPP 2013).
pub mod chase_lev {
    pub use crate::chase_lev_deque::{Owner, Thief, deque, deque_with_capacity};
}

/// A deque behind a mutex, with the interface of [`chase_lev`](crate::chase_lev).
pub mod locked {
    pub use crate::locked_deque::{Owner, Thief, deque, deque_with_capacity};
}

pub use fill::{Filled, Gap, Writer, fill};
#[cfg(feature = "loom-tests")]
pub use primitives::without_fences;
pub use sleep::{Accepts, MAX_WORKERS, Sleep};
pub use task::{Latch, Outcome, Payload, Scope, Task, lend, scope};

/// The answer to an attempt to take a task from another thread's deque.
#[derive(Debug)]
pub enum Steal<T> {
    /// There was nothing to take.
    Empty,
    /// Another thread was faster. Trying again may succeed.
    Retry,
    /// The oldest task.
    Taken(T),
}

/// Keeps values that different threads write apart. 128 bytes is the cache line of Apple's processors, and the pair of
/// lines that x86-64 processors fetch together.
#[derive(Debug, Default)]
#[repr(align(128))]
pub struct Padded<T>(pub T);
