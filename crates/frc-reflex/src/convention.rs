//! Which register or stack slot each part of each argument travels in.
//!
//! rustc has already decided how a value is passed (directly, as integers, or by address). What is left is what LLVM does
//! with that decision: it hands out registers from left to right.

use frc_export::{Abi, AbiRepr, PassMode, RegKind};

use crate::program::{Prim, PrimKind, Program};

/// How many registers a target has for arguments and results.
#[derive(Clone, Copy, Debug)]
pub struct Rules {
    pub ints: u8,
    pub floats: u8,
    /// Whether the address of a result in memory takes the first argument register.
    pub result_address_is_argument: bool,
    /// The rules of AArch64: a value that no longer fits into registers as a whole goes to the stack as a whole, and with
    /// it all that follow. A 128-bit integer starts at an even register.
    pub whole_values: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spot {
    Int(u8),
    Float(u8),
    /// This many bytes into the area for arguments on the stack.
    Stack(u32),
}

/// Some bytes of a value, in one register or stack slot.
#[derive(Clone, Copy, Debug)]
pub struct Piece {
    pub offset: i32,
    pub prim: Prim,
    pub spot: Spot,
}

#[derive(Clone, Copy, Debug)]
pub enum Way {
    Ignore,
    /// The pieces from `first` on. If they are `loose`, no load has their size, so the value goes through a slot that is
    /// large enough for whole registers.
    Pieces {
        first: u32,
        count: u32,
        loose: bool,
    },
    /// The address of the value.
    Pointer(Spot),
    /// The value itself, on the stack.
    Block {
        at: u32,
        size: u32,
    },
    Unsupported(&'static str),
}

#[derive(Debug)]
pub struct Convention {
    pub args: Vec<Way>,
    pub result: Way,
    pub pieces: Vec<Piece>,
    /// Bytes of the area for arguments on the stack.
    pub stack: u32,
    /// Float registers in use, for variadic functions.
    pub floats: Option<u8>,
}

struct Cursor<'a> {
    rules: Rules,
    ints: u8,
    floats: u8,
    stack: u32,
    pieces: &'a mut Vec<Piece>,
}

impl Cursor<'_> {
    fn stack(&mut self, bytes: u32, align: u32) -> u32 {
        let at = self.stack.next_multiple_of(align.max(8));
        self.stack = at + bytes.next_multiple_of(8);
        at
    }

    fn int(&mut self) -> Spot {
        if self.ints < self.rules.ints {
            self.ints += 1;
            return Spot::Int(self.ints - 1);
        }
        Spot::Stack(self.stack(8, 8))
    }

    fn float(&mut self) -> Spot {
        if self.floats < self.rules.floats {
            self.floats += 1;
            return Spot::Float(self.floats - 1);
        }
        Spot::Stack(self.stack(8, 8))
    }

    fn scalar(&mut self, prim: Prim, offset: i32) -> Result<(), &'static str> {
        if prim.float() {
            if prim.kind == PrimKind::Float && !matches!(prim.bytes, 4 | 8) {
                return Err("a float of 16 or 128 bits as an argument");
            }
            let spot = if prim.kind == PrimKind::Vector && self.floats == self.rules.floats {
                // x86-64 fills up short vectors.
                let bytes = if self.rules.whole_values { prim.bytes.into() } else { 16 };
                Spot::Stack(self.stack(bytes, bytes))
            } else {
                self.float()
            };
            self.pieces.push(Piece { offset, prim, spot });
        } else if prim.bytes == 16 {
            if self.rules.whole_values {
                self.ints = self.ints.next_multiple_of(2);
            }
            // Both halves travel the same way.
            let spots = if self.ints + 2 <= self.rules.ints {
                [self.int(), self.int()]
            } else {
                if self.rules.whole_values {
                    self.ints = self.rules.ints;
                }
                let at = self.stack(16, 16);
                [Spot::Stack(at), Spot::Stack(at + 8)]
            };
            for (part, spot) in [0, 8].into_iter().zip(spots) {
                self.pieces.push(Piece { offset: offset + part, prim: Prim::WORD, spot });
            }
        } else {
            let spot = self.int();
            self.pieces.push(Piece { offset, prim, spot });
        }
        Ok(())
    }

    fn way(&mut self, p: &Program<'_>, pass: &frc_export::Pass) -> Way {
        let first = self.pieces.len() as u32;
        let Some(class) = p.class(pass.ty) else { return Way::Unsupported("an argument without a layout") };
        let done = match &pass.mode {
            PassMode::Ignore => return Way::Ignore,
            PassMode::Direct { .. } | PassMode::Pair { .. } => match p.layout(pass.ty).map(|layout| layout.repr) {
                Some(AbiRepr::Scalar { value }) => self.scalar(Prim::of(value.kind), 0),
                // The receiver of a call through a vtable: only its first half travels.
                Some(AbiRepr::Pair { a, .. }) if matches!(pass.mode, PassMode::Direct { .. }) => {
                    self.scalar(Prim::of(a.kind), 0)
                }
                Some(AbiRepr::Pair { a, b, b_offset }) => {
                    self.scalar(Prim::of(a.kind), 0).and_then(|()| self.scalar(Prim::of(b.kind), b_offset as i32))
                }
                // The half registers of AArch64 count like whole ones. On x86-64 a short vector is the start of a long one, and
                // LLVM takes a single lane for a number.
                Some(AbiRepr::Vector { lanes, .. })
                    if class.size == 16
                        || class.size == 8 && (self.rules.whole_values || lanes > 1)
                        || class.size == 4 && !self.rules.whole_values && lanes > 1 =>
                {
                    self.scalar(Prim { bytes: class.size as u8, kind: PrimKind::Vector }, 0)
                }
                _ => Err("a vector of an unusual size as an argument"),
            },
            PassMode::Cast { prefix, rest_offset, rest, total, .. } => {
                let (mut offset, mut loose) = (0, false);
                let mut result = Ok(());
                if !prefix.is_empty() || rest_offset.is_some() {
                    result = Err("a C struct of mixed registers as an argument");
                }
                let parts = total.div_ceil(rest.bytes.max(1));
                if rest.kind == RegKind::Integer && rest.bytes > 8 {
                    result = Err("a C struct with the alignment of 128 bits");
                } else if self.rules.whole_values {
                    if rest.kind == RegKind::Integer && u64::from(self.ints) + parts > self.rules.ints.into() {
                        self.ints = self.rules.ints;
                    } else if rest.kind == RegKind::Float && u64::from(self.floats) + parts > self.rules.floats.into() {
                        result = Err("a C struct of floats on the stack");
                    }
                }
                while result.is_ok() && offset < *total {
                    let bytes = rest.bytes.min(total - offset);
                    let kind = match rest.kind {
                        RegKind::Integer => PrimKind::Unsigned,
                        RegKind::Float => PrimKind::Float,
                        RegKind::Vector => {
                            result = Err("a C struct in vector registers");
                            break;
                        }
                    };
                    loose |= !matches!(bytes, 1 | 2 | 4 | 8);
                    result = self.scalar(Prim { bytes: bytes.min(8) as u8, kind }, offset as i32);
                    offset += rest.bytes.max(1);
                }
                if let Err(why) = result {
                    return Way::Unsupported(why);
                }
                return Way::Pieces { first, count: self.pieces.len() as u32 - first, loose };
            }
            PassMode::Indirect { on_stack: None, .. } => return Way::Pointer(self.int()),
            // The stack is only aligned to 16 bytes before a call.
            PassMode::Indirect { on_stack: Some(_), .. } if class.align > 16 => {
                Err("an argument on the stack that is aligned to more than 16 bytes")
            }
            PassMode::Indirect { on_stack: Some(_), .. } => {
                let size = class.size as u32;
                return Way::Block { at: self.stack(size, class.align as u32), size };
            }
            PassMode::IndirectUnsized { .. } => Err("an unsized argument"),
        };
        match done {
            Ok(()) => Way::Pieces { first, count: self.pieces.len() as u32 - first, loose: false },
            Err(why) => Way::Unsupported(why),
        }
    }
}

impl Convention {
    pub fn of(p: &Program<'_>, abi: &Abi, rules: Rules) -> Convention {
        let mut pieces = Vec::new();
        let mut result = Cursor { rules, ints: 0, floats: 0, stack: 0, pieces: &mut pieces };
        let way = match p.str(abi.convention) {
            "Rust" | "rust-cold" | "C" | "sysv64" => result.way(p, &abi.ret),
            _ => Way::Unsupported("an unusual calling convention"),
        };
        let mut cursor = Cursor { rules, ints: 0, floats: 0, stack: 0, pieces: &mut pieces };
        if matches!(way, Way::Pointer(_)) && rules.result_address_is_argument {
            cursor.ints = 1;
        }
        let args = abi.args.iter().map(|pass| cursor.way(p, pass)).collect();
        let (stack, floats) = (cursor.stack.next_multiple_of(16), abi.variadic.then_some(cursor.floats));
        Convention { args, result: way, pieces, stack, floats }
    }
}
