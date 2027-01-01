//! The file Igor writes for each crate: what the pinned rustc decided about it.
//!
//! These declarations are the specification, and the code is made from them: [`file`] says what a file consists of,
//! [`mod@wire`] how a value is written, [`record`] what is in the tables, and [`Rule`] what has to be true of them
//! together.
//!
//! Files are treated as untrusted: reading never panics, [`Export::check`] validates every identifier, and
//! [`Tables::checked`] asks for every [`Rule`]. Whoever makes code from a file starts there. [`Tables`] holds what they
//! need all the time, [`Equal`] says which constants are the same one, and [`text`] prints an export for people.

mod check;
mod equal;
pub mod file;
mod places;
pub mod record;
mod tables;
pub mod text;
pub mod wire;

pub use check::{At, Checker, Flaw, Found, Rule};
pub use equal::Equal;
pub use file::{Builder, Export, Record, Table};
pub use record::*;
pub use tables::Tables;
pub use wire::*;
