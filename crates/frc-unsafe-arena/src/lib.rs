//! Typed arenas. A value goes in, a 32-bit handle comes out, and the value never moves.
//!
//! - [`chunked`] keeps values in chunks of 2 MiB from a [`Pool`], which takes them from large reservations, asks for
//!   huge pages, and can touch them ahead of use.
//! - [`plain`] has the same interface and no unsafe code. It serves as reference in the tests, and is the fallback.
//!
//! Each has an `Arena` for one owner, who may change values and reset it for reuse. [`chunked::Arena::share`] turns it
//! into a `Writer`, which still adds values, and `Reader`s on other threads, which look them up without a lock.
//!
//! A handle is a number, so the wrong arena may be asked for it. Builds with debug assertions refuse that. Other builds
//! return another value or panic, as for a wrong index of a slice.

/// Lets these types look values up by handle, through the `get` and `get_slice` of their table.
macro_rules! lookups {
    ($($one:ident),+) => {$(
        impl<T> std::ops::Index<crate::Id<T>> for $one<T> {
            type Output = T;
            #[track_caller]
            fn index(&self, id: crate::Id<T>) -> &T {
                self.table.get(id)
            }
        }

        impl<T> std::ops::Index<crate::Slice<T>> for $one<T> {
            type Output = [T];
            #[track_caller]
            fn index(&self, slice: crate::Slice<T>) -> &[T] {
                self.table.get_slice(slice)
            }
        }
    )+};
}

mod chunked_arena;
mod handle;
mod plain_arena;
mod pool;

/// Arenas in chunks that never move.
pub mod chunked {
    pub use crate::chunked_arena::{Arena, Reader, Writer};
}

/// Arenas without unsafe code, with the interface of [`chunked`](crate::chunked).
pub mod plain {
    pub use crate::plain_arena::{Arena, Reader, Writer};
}

pub use handle::{Id, Slice};
pub use pool::{CHUNK, Pool};
