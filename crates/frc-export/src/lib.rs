//! The file Igor writes for each crate: what the pinned rustc decided about it.
//!
//! [`record`] declares the contents, [`file`] the container, and [`text`] prints an export for people. Files are treated
//! as untrusted: reading never panics, [`Export::check`] validates every identifier, and [`places::check`] whether the
//! types and layouts explain every place. [`Equal`] says which constants are the same one. [`Tables`] holds what whoever
//! makes code from an export needs all the time.

mod equal;
pub mod file;
pub mod places;
pub mod record;
mod tables;
pub mod text;
pub mod wire;

pub use equal::Equal;
pub use file::{Builder, Export, Record, Table};
pub use record::*;
pub use tables::Tables;
pub use wire::*;
