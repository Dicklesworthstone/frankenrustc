//! The command `frc` against Cargo: the same projects, the same arguments, and the same results, messages and exit codes.

#![cfg(unix)]

mod both;
mod builds;
mod checks;
mod common;
mod falls;
mod parts;
// A workspace with everything that changes command lines, in a folder of its own.
#[allow(dead_code, reason = "these tests do not need all of it")]
#[path = "../../../frc-cargo/tests/cargo/place.rs"]
mod place;
mod starts;
