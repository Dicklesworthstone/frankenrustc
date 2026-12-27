//! What all parts of the compiler share: handles, and the interner that hands them out.
//!
//! [`Terms`] holds the types, regions and constants of a session. Every worker has an [`Interner`] of its own, which
//! turns a [`Head`] and arguments into a [`Term`]. Equal terms get equal handles, on all workers.

mod primitives;
mod store;
mod table;
mod terms;

#[cfg(feature = "loom-tests")]
pub use primitives::relax_publication;
pub use terms::{Base, Counts, Flags, Head, Interner, Layer, Term, Terms, View};
