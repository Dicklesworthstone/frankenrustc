//! Sinew: the form that a function's body has between checking and machine code.
//!
//! A [`Body`] is a list of instructions of 32 bytes, in blocks. A value is the number of the instruction that computes
//! it, and is never changed (SSA). Blocks have arguments, which the edges to them supply. A call or a check that unwinds
//! leaves its block on the side, by a cold edge, and does not end it.
//!
//! There are two states. A *Generic* body may have types with parameters, and structs and enums as values. In a
//! *Concrete* one, sizes and offsets are known, a value is a number, an address, a vector or a few of these, and all else
//! lies in the frame. What comes before, with places, borrows and lifetimes, is `frc_custody::Body`.
//!
//! - [`ops`] is the closed list of operations.
//! - [`Builder`] writes a body, and [`verify()`] says whether it means something.
//! - [`import`] makes bodies from what `rustc` exports.
//! - [`interpret`] carries it out, and [`run`] does so with a whole program.
//! - [`by_lane`] takes operations on vectors apart, for targets that do not have them.
//! - [`print`] and [`parse`] turn it into text and back.
//!
//! A body knows functions, statics and types with parameters only by numbers of whoever made it.

pub mod assembly;
mod body;
pub mod import;
pub mod interpret;
mod lanes;
pub mod ops;
pub mod run;
mod text;
mod types;
mod verify;

pub use body::{
    Block, BlockData, Body, Builder, Cases, Convention, Edge, Home, Inst, Link, List, NONE, Panic, PanicData, Pass,
    Range, Scope, ScopeData, Signature, SignatureData, Slot, SlotData, State, Value, Variable, mask,
};
pub use lanes::by_lane;
pub use text::{Error, Named, Names, Numbered, parse, print, same};
pub use types::{Kind, PARTS, Scalar, Type};
pub use verify::{Fault, Flaw, verify};
