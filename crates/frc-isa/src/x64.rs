//! x86-64: operands, prefixes and address bytes. The encoders themselves are generated from `tables/x86_64.isa`.

mod text;

use crate::{Access, Flags, Why};
pub use text::{Wrong, assemble};

/// A general register. Its width comes from the row that uses it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Gpr {
    RAX,
    RCX,
    RDX,
    RBX,
    RSP,
    RBP,
    RSI,
    RDI,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
}

impl Gpr {
    pub const ALL: [Gpr; 16] = [
        Gpr::RAX,
        Gpr::RCX,
        Gpr::RDX,
        Gpr::RBX,
        Gpr::RSP,
        Gpr::RBP,
        Gpr::RSI,
        Gpr::RDI,
        Gpr::R8,
        Gpr::R9,
        Gpr::R10,
        Gpr::R11,
        Gpr::R12,
        Gpr::R13,
        Gpr::R14,
        Gpr::R15,
    ];

    #[inline]
    pub const fn number(self) -> u8 {
        self as u8
    }

    /// What an assembler calls the lowest 8, 16, 32 or 64 bits.
    pub const fn name(self, bits: u32) -> &'static str {
        const NAMES: [[&str; 16]; 4] = [
            [
                "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b",
                "r14b", "r15b",
            ],
            [
                "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w",
                "r15w",
            ],
            [
                "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d",
                "r14d", "r15d",
            ],
            [
                "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14",
                "r15",
            ],
        ];
        let size = match bits {
            8 => 0,
            16 => 1,
            32 => 2,
            _ => 3,
        };
        NAMES[size][self as usize]
    }

    /// The register with this name, and how many of its bits the name means. `ah`, `ch`, `dh` and `bh` are not known.
    pub fn named(name: &str) -> Option<(Gpr, u32)> {
        let all = [64, 32, 16, 8].into_iter().flat_map(|bits| Gpr::ALL.map(|register| (register, bits)));
        all.into_iter().find(|(register, bits)| register.name(*bits) == name)
    }

    /// Without a REX prefix, the numbers 4 to 7 of a byte register mean `ah`, `ch`, `dh` and `bh`.
    #[inline]
    const fn needs_rex_as_byte(self) -> bool {
        matches!(self, Gpr::RSP | Gpr::RBP | Gpr::RSI | Gpr::RDI)
    }
}

/// A vector register, `xmm0` to `xmm15`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Xmm(u8);

impl Xmm {
    pub const fn new(number: u8) -> Option<Xmm> {
        if number < 16 { Some(Xmm(number)) } else { None }
    }

    #[inline]
    pub const fn number(self) -> u8 {
        self.0
    }
}

/// A condition, numbered as in the opcode.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Cond {
    O,
    NO,
    B,
    AE,
    E,
    NE,
    BE,
    A,
    S,
    NS,
    P,
    NP,
    L,
    GE,
    LE,
    G,
}

impl Cond {
    pub const ALL: [Cond; 16] = [
        Cond::O,
        Cond::NO,
        Cond::B,
        Cond::AE,
        Cond::E,
        Cond::NE,
        Cond::BE,
        Cond::A,
        Cond::S,
        Cond::NS,
        Cond::P,
        Cond::NP,
        Cond::L,
        Cond::GE,
        Cond::LE,
        Cond::G,
    ];

    /// The condition that holds exactly when this one does not.
    pub const fn negated(self) -> Cond {
        Cond::ALL[self as usize ^ 1]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Scale {
    One,
    Two,
    Four,
    Eight,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Segment {
    Fs,
    Gs,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Base {
    /// Only a displacement, sign-extended from 32 bits.
    Absolute,
    /// Relative to the end of the instruction.
    Rip,
    Register(Gpr),
}

/// An address.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Mem {
    base: Base,
    index: Option<(Gpr, Scale)>,
    displacement: i32,
    segment: Option<Segment>,
}

impl Mem {
    pub const fn base(base: Gpr, displacement: i32) -> Mem {
        Mem { base: Base::Register(base), index: None, displacement, segment: None }
    }

    pub const fn indexed(base: Gpr, index: Gpr, scale: Scale, displacement: i32) -> Mem {
        Mem { base: Base::Register(base), index: Some((index, scale)), displacement, segment: None }
    }

    /// An index without a base.
    pub const fn scaled(index: Gpr, scale: Scale, displacement: i32) -> Mem {
        Mem { base: Base::Absolute, index: Some((index, scale)), displacement, segment: None }
    }

    pub const fn absolute(address: i32) -> Mem {
        Mem { base: Base::Absolute, index: None, displacement: address, segment: None }
    }

    /// `displacement` counts from the end of the whole instruction, immediates included.
    pub const fn rip(displacement: i32) -> Mem {
        Mem { base: Base::Rip, index: None, displacement, segment: None }
    }

    pub const fn in_segment(self, segment: Segment) -> Mem {
        Mem { segment: Some(segment), ..self }
    }
}

/// An operand that is only known at run time, for [`encode`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operand {
    Gpr(Gpr),
    Xmm(Xmm),
    Mem(Mem),
    Imm(i64),
    Cond(Cond),
}

/// What an operand of a row can be.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    R8,
    R16,
    R32,
    R64,
    X,
    M8,
    M16,
    M32,
    M64,
    M128,
    Address,
    Cond,
    I8,
    U8,
    U5,
    U6,
    I16,
    I32,
    U32,
    I64,
    Rel8,
    Rel32,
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
    /// Flags that are undefined after the instruction are in here too.
    pub flags_written: Flags,
    /// Registers that are used without being written as operands.
    pub fixed_in: &'static [Gpr],
    pub fixed_out: &'static [Gpr],
    /// Whether the last two operands may change places.
    pub either: bool,
    pub feature: Option<Feature>,
    /// The line in `tables/x86_64.isa`.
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

/// The fixed part of a row.
#[derive(Clone, Copy)]
struct Op {
    lock: bool,
    /// 0x66, 0xF2, 0xF3 or 0 for none.
    legacy: u8,
    /// 0 for one-byte opcodes, then 0F, 0F 38 and 0F 3A.
    map: u8,
    w: bool,
    vex: bool,
    opcode: u8,
}

impl Op {
    #[inline]
    const fn with_condition(self, condition: Cond) -> Op {
        Op { opcode: self.opcode + condition as u8, ..self }
    }
}

/// One instruction. The longest one that the processor accepts has 15 bytes.
///
/// It is made in registers and not in memory, where a processor waits if it reads 16 bytes that it has just written one
/// by one.
struct Encoded {
    /// The first byte is the lowest.
    bytes: u128,
    len: u32,
}

impl Encoded {
    #[inline]
    fn put<const N: usize>(&mut self, bytes: &[u8; N]) {
        const { assert!(N <= 8) };
        debug_assert!(self.len as usize + N <= 16, "an instruction of more than 16 bytes");
        let mut low = [0; 8];
        low[..N].copy_from_slice(bytes);
        self.bytes |= u128::from(u64::from_le_bytes(low)) << (8 * self.len);
        self.len += N as u32;
    }

    #[inline]
    fn append_to(&self, c: &mut Code) {
        c.append_low(self.bytes, self.len as usize);
    }

    /// Prefixes and opcode. `r`, `x` and `b` are whole register numbers, of which bit 3 goes into the prefix.
    #[inline]
    fn start(op: &Op, segment: Option<Segment>, r: u8, x: u8, b: u8, vex: u8, rex: bool) -> Encoded {
        let mut e = Encoded { bytes: 0, len: 0 };
        // The processor takes these prefixes in any order. This is that of LLVM.
        match segment {
            None => {}
            Some(Segment::Fs) => e.put(&[0x64]),
            Some(Segment::Gs) => e.put(&[0x65]),
        }
        let (r, x, b, w) = (r >> 3, x >> 3, b >> 3, u8::from(op.w));
        if op.vex {
            let pp = match op.legacy {
                0x66 => 1,
                0xF3 => 2,
                0xF2 => 3,
                _ => 0,
            };
            // R, X, B and the extra register are stored inverted.
            if op.map == 1 && !op.w && x == 0 && b == 0 {
                // The short form of the prefix has no room for these.
                e.put(&[0xC5, (r ^ 1) << 7 | (vex ^ 15) << 3 | pp, op.opcode]);
                return e;
            }
            e.put(&[
                0xC4,
                (r ^ 1) << 7 | (x ^ 1) << 6 | (b ^ 1) << 5 | op.map,
                w << 7 | (vex ^ 15) << 3 | pp,
                op.opcode,
            ]);
            return e;
        }
        if op.legacy != 0 {
            e.put(&[op.legacy]);
        }
        if op.lock {
            e.put(&[0xF0]);
        }
        let bits = w << 3 | r << 2 | x << 1 | b;
        if bits != 0 || rex {
            e.put(&[0x40 | bits]);
        }
        match op.map {
            0 => e.put(&[op.opcode]),
            1 => e.put(&[0x0F, op.opcode]),
            2 => e.put(&[0x0F, 0x38, op.opcode]),
            _ => e.put(&[0x0F, 0x3A, op.opcode]),
        }
        e
    }

    #[inline]
    fn plain(op: &Op) -> Encoded {
        Encoded::start(op, None, 0, 0, 0, 0, false)
    }

    #[inline]
    fn in_opcode(op: &Op, register: u8, rex: bool) -> Encoded {
        Encoded::start(&Op { opcode: op.opcode + (register & 7), ..*op }, None, 0, 0, register, 0, rex)
    }

    #[inline]
    fn register(op: &Op, reg: u8, vex: u8, rm: u8, rex: bool) -> Encoded {
        let mut e = Encoded::start(op, None, reg, 0, rm, vex, rex);
        e.put(&[0xC0 | (reg & 7) << 3 | rm & 7]);
        e
    }

    #[inline]
    fn memory(op: &Op, reg: u8, vex: u8, mem: Mem, rex: bool) -> Result<Encoded, Why> {
        let index = match mem.index {
            // Number 4 in the index field means that there is no index.
            Some((Gpr::RSP, _)) => return Err(Why::StackPointer),
            Some((index, _)) => index.number(),
            None => 0,
        };
        let base = if let Base::Register(base) = mem.base { base.number() } else { 0 };
        let mut e = Encoded::start(op, mem.segment, reg, index, base, vex, rex);
        let reg = (reg & 7) << 3;
        let sib = |base: u8| match mem.index {
            Some((index, scale)) => (scale as u8) << 6 | (index.number() & 7) << 3 | base,
            None => 4 << 3 | base,
        };
        let wide = mem.displacement.to_le_bytes();
        match mem.base {
            Base::Rip => {
                e.put(&[reg | 5]);
                e.put(&wide);
            }
            Base::Absolute => {
                e.put(&[reg | 4, sib(5)]);
                e.put(&wide);
            }
            Base::Register(_) => {
                let low = base & 7;
                // rbp and r13 have no form without a displacement: those bits mean rip or no base.
                let short = i8::try_from(mem.displacement);
                let mode = match short {
                    Ok(0) if low != 5 => 0x00,
                    Ok(_) => 0x40,
                    Err(_) => 0x80,
                };
                // rsp and r12 always need the second address byte: their number announces it.
                if mem.index.is_some() || low == 4 {
                    e.put(&[mode | reg | 4, sib(low)]);
                } else {
                    e.put(&[mode | reg | low]);
                }
                match (mode, short) {
                    (0x40, Ok(short)) => e.put(&short.to_le_bytes()),
                    (0x80, _) => e.put(&wide),
                    _ => {}
                }
            }
        }
        Ok(e)
    }
}

/// Conversions to the width of a field. Each one refuses what does not fit.
mod fit {
    use crate::Why;

    macro_rules! ranges {
        ($($name:ident: $ty:ty, $min:expr, $max:expr;)*) => {$(
            #[inline]
            pub fn $name(value: i64) -> Result<$ty, Why> {
                const MIN: i64 = $min;
                const MAX: i64 = $max;
                if !(MIN..=MAX).contains(&value) {
                    return Err(Why::OutOfRange { value, min: MIN, max: MAX });
                }
                Ok(value as $ty)
            }
        )*};
    }

    ranges! {
        i8: i8, i8::MIN as i64, i8::MAX as i64;
        u8: u8, 0, u8::MAX as i64;
        u5: u8, 0, 31;
        u6: u8, 0, 63;
        i16: i16, i16::MIN as i64, i16::MAX as i64;
        i32: i32, i32::MIN as i64, i32::MAX as i64;
        u32: u32, 0, u32::MAX as i64;
        i64: i64, i64::MIN, i64::MAX;
        rel8: i8, i8::MIN as i64, i8::MAX as i64;
        rel32: i32, i32::MIN as i64, i32::MAX as i64;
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

    fn xmm(&self, at: u8) -> Result<Xmm, Refused> {
        if let Operand::Xmm(r) = self.operands[usize::from(at)] { Ok(r) } else { self.wrong(at) }
    }

    fn mem(&self, at: u8) -> Result<Mem, Refused> {
        if let Operand::Mem(m) = self.operands[usize::from(at)] { Ok(m) } else { self.wrong(at) }
    }

    fn imm(&self, at: u8) -> Result<i64, Refused> {
        if let Operand::Imm(i) = self.operands[usize::from(at)] { Ok(i) } else { self.wrong(at) }
    }

    fn cond(&self, at: u8) -> Result<Cond, Refused> {
        if let Operand::Cond(c) = self.operands[usize::from(at)] { Ok(c) } else { self.wrong(at) }
    }
}

include!(concat!(env!("OUT_DIR"), "/x86_64.rs"));
