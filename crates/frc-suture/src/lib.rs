//! Suture turns finished machine code into an executable, without object files and without another linker.
//!
//! 1. [`lay_out`] gives every [`Piece`] an address.
//! 2. [`elf`] or [`mach_o`] makes the headers. So far these are the smallest that the systems accept, without imports.
//! 3. [`write()`] fills the file in units of [`UNIT`] bytes. One worker copies the pieces of a unit, applies their
//!    relocations, hashes the pages and hands the unit to the file, all while the bytes are in its cache.
//! 4. [`patch`] changes some bytes of an executable by way of a clone, so that running copies are not affected.
//!
//! The bytes of the output depend on the input alone, and not on the number of workers.
//!
//! [`object`] and [`archive`] read what other compilers made. Nothing links it yet.

pub mod archive;
pub mod elf;
mod image;
mod layout;
pub mod mach_o;
pub mod object;
mod output;
mod sign;

pub use image::{Image, Piece, Relocation, RelocationKind};
pub use layout::{Layout, lay_out};
pub use output::{Costs, Edit, UNIT, Way, patch, write};
pub use sign::{Signature, page_hashes};

use std::{fmt, io};

/// Why there is no new executable. If there was an old one, it is still there.
#[derive(Debug)]
pub enum Error {
    /// The system refused something.
    Io {
        /// What we tried to do.
        what: &'static str,
        /// What the system said.
        error: io::Error,
    },
    /// A relocation has no result.
    Relocation {
        /// The number of the piece that contains it.
        piece: usize,
        /// Which byte of the piece it changes.
        at: u32,
        /// Why it fails.
        why: &'static str,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io { what, error } => write!(f, "cannot {what}: {error}"),
            Error::Relocation { piece, at, why } => write!(f, "relocation at byte {at} of piece {piece}: {why}"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Io { error, .. } => Some(error),
            Error::Relocation { .. } => None,
        }
    }
}

/// Says what we tried to do when the system refused it.
trait Trying<T> {
    fn trying_to(self, what: &'static str) -> Result<T, Error>;
}

impl<T> Trying<T> for io::Result<T> {
    fn trying_to(self, what: &'static str) -> Result<T, Error> {
        self.map_err(|error| Error::Io { what, error })
    }
}
