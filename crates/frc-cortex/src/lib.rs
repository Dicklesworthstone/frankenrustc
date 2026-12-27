//! Cortex, the front end: here the part that finds the types of a function body (plan §11).
//!
//! [`check::Checker`] takes a body as a [`tree::Body`], in which names are resolved, and asks [`facts::World`] for
//! everything it has to know about items. It reports no errors to users yet, and does not look at lifetimes, at what a
//! closure captures, or at whether a type is well formed. Spike K7 measures what it costs and compares its types with
//! those of rustc (plan §26.3).

pub mod check;
mod coerce;
pub mod facts;
pub mod infer;
mod method;
mod pattern;
mod solve;
pub mod tree;
pub mod types;
