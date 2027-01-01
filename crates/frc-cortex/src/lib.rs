//! Cortex, the front end: here the parts that make signatures of written items and find the types of a function body (plan
//! §11).
//!
//! [`read::read`] reads the items of a crate off Scalpel's tree. [`collect::Collector`] takes them as [`written::Written`] and makes their generics, clauses, signatures
//! and bounds, with their lifetimes. [`wellformed::Checker`] checks what can be checked without bodies, and
//! [`home::Home`] makes facts for the solver from what was collected. [`exact::Exact`] makes the same facts with their
//! lifetimes, for the few places where these matter. Spike K10 measures all of this.
//!
//! [`check::Checker`] takes a body as a [`tree::Body`], in which names are resolved, and asks [`facts::World`] for
//! everything it has to know about items. It reports no errors to users yet, and does not look at lifetimes or at what a
//! closure captures. Spike K7 measures what it costs and compares its types with those of rustc (plan §26.3).
//! [`nature::Nature`] then says about these types what building the body asks.

pub mod check;
mod coerce;
mod coherence;
pub mod collect;
mod dynamic;
pub mod exact;
pub mod facts;
pub mod home;
pub mod infer;
mod lifetimes;
mod method;
pub mod nature;
mod pattern;
pub mod read;
mod settle;
mod solve;
pub mod tree;
pub mod types;
pub mod variance;
mod well;
pub mod wellformed;
pub mod written;
