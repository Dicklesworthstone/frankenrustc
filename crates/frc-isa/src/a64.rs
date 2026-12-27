//! AArch64: operands and the conversion of immediates. The encoders themselves are generated from `tables/aarch64.isa`.

use crate::{Access, Flags, Why};

/// A general register. Its width comes from the row that uses it.
///
/// The number 31 means the zero register in some fields and the stack pointer in others. Here they are two registers,
/// and a field refuses the one that it cannot name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Gpr(u8);

impl Gpr {
    pub const ZR: Gpr = Gpr(31);
    pub const SP: Gpr = Gpr(32);
    /// The register that `bl` puts the return address in.
    pub const LR: Gpr = Gpr(30);
    pub const FP: Gpr = Gpr(29);

    /// `x0` to `x30`. A larger number is a mistake in the caller, and in a constant it stops the build.
    pub const fn x(number: u8) -> Gpr {
        assert!(number <= 30, "the general registers are x0 to x30");
        Gpr(number)
    }

    #[inline]
    fn or_zero(self) -> Result<u32, Why> {
        if self.0 <= 31 { Ok(self.0.into()) } else { Err(Why::StackPointer) }
    }

    #[inline]
    fn or_sp(self) -> Result<u32, Why> {
        match self.0 {
            31 => Err(Why::ZeroRegister),
            32 => Ok(31),
            n => Ok(n.into()),
        }
    }
}

/// A vector register, `v0` to `v31`. As a scalar it is called `s`, `d` or `q` with the same number.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Vector(u8);

impl Vector {
    pub const fn new(number: u8) -> Option<Vector> {
        if number < 32 { Some(Vector(number)) } else { None }
    }

    #[inline]
    pub const fn number(self) -> u8 {
        self.0
    }
}

/// A condition, numbered as in the instruction. The sixteenth number means "always" once more and is not used.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Cond {
    EQ,
    NE,
    HS,
    LO,
    MI,
    PL,
    VS,
    VC,
    HI,
    LS,
    GE,
    LT,
    GT,
    LE,
    AL,
}

impl Cond {
    pub const ALL: [Cond; 15] = [
        Cond::EQ,
        Cond::NE,
        Cond::HS,
        Cond::LO,
        Cond::MI,
        Cond::PL,
        Cond::VS,
        Cond::VC,
        Cond::HI,
        Cond::LS,
        Cond::GE,
        Cond::LT,
        Cond::GT,
        Cond::LE,
        Cond::AL,
    ];

    /// The condition that holds exactly when this one does not. "Always" has none.
    pub const fn negated(self) -> Option<Cond> {
        match self {
            Cond::AL => None,
            _ => Some(Cond::ALL[self as usize ^ 1]),
        }
    }
}

/// An operand that is only known at run time, for [`encode`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operand {
    Gpr(Gpr),
    Vector(Vector),
    Imm(i64),
    Cond(Cond),
}

/// What an operand of a row can be.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// 64 and 32 bits, where number 31 is the zero register.
    X,
    W,
    /// 64 and 32 bits, where number 31 is the stack pointer.
    Xsp,
    Wsp,
    B,
    S,
    D,
    Q,
    /// Eight bytes in one register.
    V8b,
    Cond,
    /// A multiple of `scale` whose quotient has `bits` bits.
    Unsigned {
        bits: u32,
        scale: u32,
    },
    Signed {
        bits: u32,
        scale: u32,
    },
    /// A distance in bytes from this instruction. With a scale of 4096, from the start of its page.
    Relative {
        bits: u32,
        scale: u32,
    },
    /// A run of ones, rotated and repeated. For a width of 32, bits 32 and up of the value must be zero.
    Logical {
        width: u32,
    },
    /// The distance of a left shift, below `width`.
    ShiftLeft {
        width: u32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OperandInfo {
    pub kind: Kind,
    pub access: Access,
}

/// Everything the table says about a row.
#[derive(Debug)]
pub struct RowInfo {
    pub row: Row,
    pub name: &'static str,
    /// The instruction as the disassembler prints it, with operands in braces.
    pub template: &'static str,
    pub encoding: &'static str,
    pub operands: &'static [OperandInfo],
    pub flags_read: Flags,
    pub flags_written: Flags,
    /// Registers that are used without being written as operands.
    pub fixed_in: &'static [Gpr],
    pub fixed_out: &'static [Gpr],
    pub feature: Option<Feature>,
    /// The line in `tables/aarch64.isa`.
    pub line: u32,
}

impl Row {
    #[inline]
    pub fn info(self) -> &'static RowInfo {
        &ROWS[self as usize]
    }
}

pub type Refused = crate::Refused<Row>;
pub type Code = crate::Code<Feature>;

/// Whether `value` can be the immediate of a logical instruction of `width` bits.
pub fn is_logical_immediate(value: u64, width: u32) -> bool {
    match width {
        64 => field::logical::<64>(value as i64).is_ok(),
        _ => field::logical::<32>(value as i64).is_ok(),
    }
}

/// Conversions of values to the bits of their fields. Each one refuses what does not fit.
mod field {
    use crate::Why;

    fn quotient(value: i64, min: i64, max: i64, scale: u32) -> Result<i64, Why> {
        let multiple = i64::from(scale);
        if value < min * multiple || value > max * multiple {
            return Err(Why::OutOfRange { value, min: min * multiple, max: max * multiple });
        }
        if value % multiple != 0 {
            return Err(Why::NotAMultiple { value, multiple });
        }
        Ok(value / multiple)
    }

    #[inline]
    pub fn unsigned<const BITS: u32, const SCALE: u32>(value: i64) -> Result<u32, Why> {
        quotient(value, 0, (1 << BITS) - 1, SCALE).map(|q| q as u32)
    }

    #[inline]
    pub fn signed<const BITS: u32, const SCALE: u32>(value: i64) -> Result<u32, Why> {
        let half = 1 << (BITS - 1);
        quotient(value, -half, half - 1, SCALE).map(|q| q as u32 & ((1 << BITS) - 1))
    }

    /// `lsl` is a bit-field move: rotate right by `-n`, keep the bits up to `width - 1 - n`.
    #[inline]
    pub fn shift_left<const WIDTH: u32>(value: i64) -> Result<u32, Why> {
        let max = i64::from(WIDTH) - 1;
        let n = quotient(value, 0, max, 1)? as u32;
        Ok(((WIDTH - n) % WIDTH) << 6 | (WIDTH - 1 - n))
    }

    /// N, immr and imms of a logical immediate.
    pub fn logical<const WIDTH: u32>(value: i64) -> Result<u32, Why> {
        let refused = Err(Why::NotALogicalImmediate { value });
        let mut bits = value as u64;
        if WIDTH == 32 {
            if bits >> 32 != 0 {
                return refused;
            }
            bits |= bits << 32;
        }
        if bits == 0 || bits == u64::MAX {
            return refused;
        }
        // The shortest element whose repetition gives the value.
        let mut size = 64;
        while size > 2 {
            let half = size / 2;
            let mask = (1_u64 << half) - 1;
            if bits & mask != bits >> half & mask {
                break;
            }
            size = half;
        }
        let mask = u64::MAX >> (64 - size);
        let element = bits & mask;
        // Rotated until the run of ones starts at bit 0, the element has to be that run and nothing else.
        let start = if element & 1 == 0 {
            element.trailing_zeros()
        } else {
            // The run wraps around the end, or starts at bit 0 already.
            let zeros = !element & mask;
            (64 - zeros.leading_zeros()) % size
        };
        let rotated = (element >> start | element << ((size - start) % size)) & mask;
        let ones = rotated.count_ones();
        if rotated != u64::MAX >> (64 - ones) {
            return refused;
        }
        let rotation = (size - start) % size;
        // imms announces the element size with leading ones and carries the length of the run below them.
        let length = !(2 * size - 1) & 0x3F | (ones - 1);
        Ok(u32::from(size == 64) << 12 | rotation << 6 | length)
    }
}

/// Operands of [`encode`], taken out by the kind that the row wants.
struct Operands<'a> {
    row: Row,
    operands: &'a [Operand],
}

impl Operands<'_> {
    fn count(&self, wanted: usize) -> Result<(), Refused> {
        let given = self.operands.len();
        if given == wanted {
            return Ok(());
        }
        Err(Refused { row: self.row, operand: None, why: Why::WrongCount { given, wanted } })
    }

    fn wrong<T>(&self, at: u8) -> Result<T, Refused> {
        Err(Refused::new(self.row, at, Why::WrongKind))
    }

    fn gpr(&self, at: u8) -> Result<Gpr, Refused> {
        if let Operand::Gpr(r) = self.operands[usize::from(at)] { Ok(r) } else { self.wrong(at) }
    }

    fn vector(&self, at: u8) -> Result<Vector, Refused> {
        if let Operand::Vector(r) = self.operands[usize::from(at)] { Ok(r) } else { self.wrong(at) }
    }

    fn imm(&self, at: u8) -> Result<i64, Refused> {
        if let Operand::Imm(i) = self.operands[usize::from(at)] { Ok(i) } else { self.wrong(at) }
    }

    fn cond(&self, at: u8) -> Result<Cond, Refused> {
        if let Operand::Cond(c) = self.operands[usize::from(at)] { Ok(c) } else { self.wrong(at) }
    }
}

include!(concat!(env!("OUT_DIR"), "/aarch64.rs"));
