//! What the walk over a body asks of a target.
//!
//! Every value that crosses a statement lives in memory. Within a statement it is in one of a few fixed registers, which
//! the target names here. A loaded integer always fills its register, with zeros or with its sign, and what an operation
//! leaves above the width of its type means nothing.

use frc_export::{AllocId, DefId, InstId, SpanId, StrId};

/// Why a function was left out. Nothing of it remains in the output.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Skip(pub &'static str);

pub type Result<T = ()> = std::result::Result<T, Skip>;

/// An address: a register and a distance.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mem<R> {
    pub base: R,
    pub offset: i32,
}

impl<R: Copy> Mem<R> {
    pub fn plus(self, offset: i64) -> Result<Self> {
        match i32::try_from(i64::from(self.offset) + offset) {
            Ok(offset) => Ok(Mem { base: self.base, offset }),
            Err(_) => Err(Skip("an offset beyond 2 GiB")),
        }
    }
}

/// Something with an address that only the linker knows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Symbol {
    Function(InstId),
    Static(DefId),
    /// Constant memory of this crate.
    Memory(AllocId),
    /// The `Location` that a call at this span hands on.
    Caller(SpanId),
    /// A function that only has a name in the export.
    Named(StrId),
    /// A function of the C library or of `compiler_builtins`.
    Runtime(&'static str),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Distance {
    /// In the same output, so its distance from here is known.
    Here,
    /// Perhaps in another library, so its address is read from a table that the linker makes.
    Elsewhere,
    /// For thread-locals: this code may become part of a library that is loaded late, so a function finds the address.
    /// For a program, the linker replaces the call.
    Loaded,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Relocation {
    /// Where the field is, in bytes from the start of the function.
    pub at: u32,
    pub kind: RelocationKind,
    pub to: Symbol,
    pub addend: i64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RelocationKind {
    X64Call,
    X64Relative,
    X64Table,
    X64ThreadLocal,
    X64ThreadLocalTable,
    X64ThreadLocalFinder,
    X64ThreadLocalFind,
    A64Call,
    A64Page,
    A64PageOffset,
    A64TablePage,
    A64TablePageOffset,
    A64ThreadLocalHigh,
    A64ThreadLocalLow,
    A64ThreadLocalTablePage,
    A64ThreadLocalTableOffset,
    A64ThreadLocalFinderPage,
    A64ThreadLocalFinderLoad,
    A64ThreadLocalFinderAdd,
    A64ThreadLocalFind,
}

/// The outcome of a comparison, for integers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cond {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Below,
    BelowEq,
    Above,
    AboveEq,
    Overflow,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
}

/// What an atomic operation does to memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Atomic {
    Swap,
    Add,
    Sub,
    And,
    Or,
    Xor,
}

/// A place in the function that is being written. The first ones are its blocks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Label(pub u32);

/// Registers for one value of up to two parts.
#[derive(Clone, Copy, Debug)]
pub struct Set<R, F> {
    pub ints: [R; 2],
    pub floats: [F; 2],
}

pub trait Machine {
    type Reg: Copy + PartialEq + std::fmt::Debug + 'static;
    type Float: Copy + PartialEq + std::fmt::Debug + 'static;

    /// Locals are addressed from here.
    const FRAME: Self::Reg;
    /// The first operand and every result.
    const A: Set<Self::Reg, Self::Float>;
    /// The second operand.
    const B: Set<Self::Reg, Self::Float>;
    /// Address and metadata of a place that is read. No argument travels in these.
    const FROM: [Self::Reg; 2];
    /// Address and metadata of a place that is written.
    const TO: [Self::Reg; 2];
    /// Integer and float registers of a call, in order.
    const ARGS: &'static [Self::Reg];
    const FLOAT_ARGS: &'static [Self::Float];
    const RESULTS: &'static [Self::Reg];
    const FLOAT_RESULTS: &'static [Self::Float];
    /// Where the address of a result in memory goes, if not into the first argument register.
    const RESULT_ADDRESS: Option<Self::Reg>;
    /// Fills the space between functions.
    const FILLER: u8;

    // ------------------------------------------------ a function

    /// Starts a function with this many blocks.
    fn start(&mut self, blocks: usize);
    /// Space in the frame.
    fn slot(&mut self, size: u64, align: u64) -> Result<Mem<Self::Reg>>;
    fn prologue(&mut self) -> Result;
    /// Where the caller put the argument at this offset of the stack area. May use the registers of [`Machine::TO`], and
    /// holds until something else uses them.
    fn incoming(&mut self, offset: u32) -> Result<Mem<Self::Reg>>;
    /// Where to put the argument at this offset for a function that this one calls.
    fn outgoing(&mut self, offset: u32, bytes: u32) -> Mem<Self::Reg>;
    fn epilogue(&mut self) -> Result;
    /// Resolves all jumps and settles the size of the frame.
    fn finish(&mut self) -> Result;
    fn code(&self) -> &[u8];
    /// How far the caller's frame is above [`Machine::FRAME`]. Known after [`Machine::finish`].
    fn above(&self) -> u32;
    fn relocations(&self) -> &[Relocation];

    // ------------------------------------------------ integers

    fn load(&mut self, to: Self::Reg, at: Mem<Self::Reg>, bytes: u8, signed: bool) -> Result;
    fn store(&mut self, at: Mem<Self::Reg>, from: Self::Reg, bytes: u8) -> Result;
    fn store_constant(&mut self, at: Mem<Self::Reg>, value: u64, bytes: u8) -> Result;
    /// Leaves the flags alone.
    fn constant(&mut self, to: Self::Reg, value: u64) -> Result;
    fn copy(&mut self, to: Self::Reg, from: Self::Reg) -> Result;
    /// Fills the register from its low bytes, with zeros or with their sign. Leaves the flags alone.
    fn extend(&mut self, register: Self::Reg, bytes: u8, signed: bool) -> Result;
    fn address(&mut self, to: Self::Reg, at: Mem<Self::Reg>) -> Result;
    /// `to = base + index * scale + offset`. `index` is lost.
    fn scaled(&mut self, to: Self::Reg, base: Self::Reg, index: Self::Reg, scale: u64, offset: i64) -> Result;
    fn symbol(&mut self, to: Self::Reg, symbol: Symbol, addend: i64, distance: Distance) -> Result;
    /// The address of a thread-local static. May use the registers of [`Machine::A`] and [`Machine::B`].
    fn thread_local(&mut self, to: Self::Reg, symbol: Symbol, distance: Distance) -> Result;
    /// `to = to op by`. Division and right shifts need operands as loaded. Shifts take the distance as it is.
    fn binary(&mut self, op: Op, to: Self::Reg, by: Self::Reg, bytes: u8, signed: bool) -> Result;
    /// The same with a constant, which must be below the width if it is a distance. There is no division. A constant that
    /// no instruction can hold goes through the second register of [`Machine::FROM`].
    fn binary_constant(&mut self, op: Op, to: Self::Reg, by: u64, bytes: u8, signed: bool) -> Result;
    /// The same for addition, subtraction and multiplication, and the condition that holds if the result did not fit.
    fn checked(&mut self, op: Op, to: Self::Reg, by: Self::Reg, bytes: u8, signed: bool) -> Result<Cond>;
    fn negate(&mut self, to: Self::Reg, bytes: u8) -> Result;
    fn invert(&mut self, to: Self::Reg, bytes: u8) -> Result;
    /// Both operands are as loaded.
    fn compare(&mut self, a: Self::Reg, b: Self::Reg, bytes: u8) -> Result;
    /// The constant is as if loaded. If it is large, it goes through the second register of [`Machine::FROM`].
    fn compare_constant(&mut self, a: Self::Reg, b: u64, bytes: u8) -> Result;
    /// Compares the bytes in memory with the low bytes of `b`, but only for equality. May use the second operand's
    /// register.
    fn compare_memory(&mut self, at: Mem<Self::Reg>, b: u64, bytes: u8) -> Result;
    /// 0 or 1.
    fn set(&mut self, to: Self::Reg, cond: Cond) -> Result;
    fn select(&mut self, to: Self::Reg, cond: Cond, yes: Self::Reg, no: Self::Reg) -> Result;

    // ------------------------------------------------ integers of 128 bits, in two registers, low half first

    fn wide(&mut self, op: Op, to: [Self::Reg; 2], by: [Self::Reg; 2], signed: bool) -> Result;
    /// Addition and subtraction with the condition that holds if the result did not fit.
    fn wide_checked(&mut self, op: Op, to: [Self::Reg; 2], by: [Self::Reg; 2], signed: bool) -> Result<Cond>;
    /// Compares and says which condition stands for `cond` afterwards. The operands are lost.
    fn wide_compare(&mut self, cond: Cond, a: [Self::Reg; 2], b: [Self::Reg; 2]) -> Result<Cond>;

    // ------------------------------------------------ bits

    /// The number of zeros above the highest one, or below the lowest. The value was loaded without its sign. These may
    /// use the registers of [`Machine::B`] and [`Machine::FROM`].
    fn leading_zeros(&mut self, to: Self::Reg, bytes: u8) -> Result;
    fn trailing_zeros(&mut self, to: Self::Reg, bytes: u8) -> Result;
    fn ones(&mut self, to: Self::Reg, bytes: u8) -> Result;
    fn swap_bytes(&mut self, to: Self::Reg, bytes: u8) -> Result;
    fn reverse_bits(&mut self, to: Self::Reg, bytes: u8) -> Result;

    // ------------------------------------------------ floats

    fn load_float(&mut self, to: Self::Float, at: Mem<Self::Reg>, bytes: u8) -> Result;
    fn store_float(&mut self, at: Mem<Self::Reg>, from: Self::Float, bytes: u8) -> Result;
    fn float_bits(&mut self, to: Self::Float, from: Self::Reg, bytes: u8) -> Result;
    fn float(&mut self, op: FloatOp, to: Self::Float, by: Self::Float, bytes: u8) -> Result;
    /// 0 or 1. Comparisons with NaN are false, except [`Cond::Ne`].
    fn float_compare(&mut self, cond: Cond, to: Self::Reg, a: Self::Float, b: Self::Float, bytes: u8) -> Result;
    fn float_resize(&mut self, to: Self::Float, from: Self::Float, bytes: u8) -> Result;
    fn float_root(&mut self, to: Self::Float, bytes: u8) -> Result;
    /// Rounds to zero, stops at the limits of the integer type, and makes NaN 0.
    fn float_to_int(&mut self, to: Self::Reg, from: Self::Float, float: u8, bytes: u8, signed: bool) -> Result;
    /// The integer is as loaded and may be lost.
    fn int_to_float(&mut self, to: Self::Float, from: Self::Reg, float: u8, bytes: u8, signed: bool) -> Result;

    // ------------------------------------------------ memory

    /// Copies between places that do not overlap. Uses the registers of [`Machine::A`].
    fn copy_memory(&mut self, to: Mem<Self::Reg>, from: Mem<Self::Reg>, size: u64) -> Result;
    /// The first `unit` bytes are there. Fills the rest up to `size` with copies of them. Uses the registers of
    /// [`Machine::A`].
    fn repeat(&mut self, at: Mem<Self::Reg>, unit: u64, size: u64) -> Result;
    fn atomic_load(&mut self, to: Self::Reg, at: Self::Reg, bytes: u8) -> Result;
    fn atomic_store(&mut self, at: Self::Reg, from: Self::Reg, bytes: u8) -> Result;
    /// `to`, the first register, gets what was in memory. `with` is the other operand and is lost.
    fn atomic(&mut self, op: Atomic, to: Self::Reg, at: Self::Reg, with: Self::Reg, bytes: u8) -> Result;
    /// Stores `new` if memory holds `expected`, the first register, which gets what was there. The condition holds if it
    /// was stored.
    fn atomic_exchange(&mut self, at: Self::Reg, expected: Self::Reg, new: Self::Reg, bytes: u8) -> Result<Cond>;
    fn fence(&mut self) -> Result;
    fn pause(&mut self) -> Result;

    // ------------------------------------------------ control flow

    fn label(&mut self) -> Label;
    fn bind(&mut self, label: Label);
    fn jump(&mut self, to: Label) -> Result;
    fn jump_if(&mut self, cond: Cond, to: Label) -> Result;
    /// `floats` is the number of float registers in use, which variadic functions want to know.
    fn call(&mut self, to: Symbol, floats: Option<u8>) -> Result;
    fn call_register(&mut self, to: Self::Reg) -> Result;
    fn call_memory(&mut self, at: Mem<Self::Reg>) -> Result;
    fn trap(&mut self) -> Result;
}
