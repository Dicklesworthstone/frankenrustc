//! What the link of an operation [`Assembly`](crate::ops::Op::Assembly) stands for: a text of the program, and how its
//! operands travel.
//!
//! The operation's list has first the value of each operand that takes one, and then the address for each one that gives one
//! back, both in the order of the operands. The names of registers and of their classes are those of `asm!`. Only whoever
//! makes code for a processor knows what they mean.

use std::fmt;

use crate::types::Type;

#[derive(Clone, PartialEq, Eq, Default, Debug)]
pub struct Assembly {
    pub text: Vec<Piece>,
    pub operands: Vec<Operand>,
    /// What the program promises, with the numbers of `rustc`.
    pub options: u32,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Piece {
    Text(String),
    /// The register of an operand. The modifier says how to write it.
    Operand(u32, Option<char>),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Operand {
    pub register: Register,
    /// Whether it has a value when the text begins.
    pub takes: bool,
    pub changes: Changes,
    /// The type of the value that somebody wants when the text ends.
    pub gives: Option<Type>,
}

/// When the text changes the register of an operand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Changes {
    Never,
    /// Perhaps before it has read all operands.
    Early,
    /// Only after that.
    Late,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Register {
    Fixed(String),
    /// Any register of a class that the text gets no other operand in.
    Class(String),
}

/// The text, with operands as in `asm!`.
impl fmt::Display for Assembly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.text.iter().try_for_each(|piece| match piece {
            Piece::Text(text) => f.write_str(text),
            Piece::Operand(number, None) => write!(f, "{{{number}}}"),
            Piece::Operand(number, Some(modifier)) => write!(f, "{{{number}:{modifier}}}"),
        })
    }
}

impl Operand {
    pub fn read(register: Register) -> Operand {
        Operand { register, takes: true, changes: Changes::Never, gives: None }
    }

    /// A register that the text uses for itself, perhaps before it has read all operands.
    pub fn changed(register: Register) -> Operand {
        Operand { register, takes: false, changes: Changes::Early, gives: None }
    }
}

impl Assembly {
    /// Without any effect besides the values that it gives back.
    pub const PURE: u32 = 1 << 0;
    /// It neither reads nor changes memory.
    pub const NO_MEMORY: u32 = 1 << 1;
    /// It changes no memory.
    pub const READS_ONLY: u32 = 1 << 2;
    pub const KEEPS_FLAGS: u32 = 1 << 3;
    /// It never comes to its end.
    pub const NO_RETURN: u32 = 1 << 4;
    /// It puts nothing on the stack.
    pub const NO_STACK: u32 = 1 << 5;
    pub const ATT_SYNTAX: u32 = 1 << 6;
    /// The braces in the text had no meaning for `asm!`.
    pub const RAW: u32 = 1 << 7;
    pub const MAY_UNWIND: u32 = 1 << 8;

    pub fn has(&self, option: u32) -> bool {
        self.options & option != 0
    }
}
