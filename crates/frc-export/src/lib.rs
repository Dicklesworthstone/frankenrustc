//! The file Igor writes for each crate: what the pinned rustc decided about it.
//!
//! [`record`] declares the contents, [`file`] the container, and [`text`] prints an export for people. Files are treated
//! as untrusted: reading never panics, [`Export::check`] validates every identifier, and [`places::check`] whether the
//! types and layouts explain every place. [`Equal`] says which constants are the same one.

mod equal;
pub mod file;
pub mod places;
pub mod record;
pub mod text;
pub mod wire;

pub use equal::Equal;
pub use file::{Builder, Export, Record, Table};
pub use record::*;
pub use wire::*;
