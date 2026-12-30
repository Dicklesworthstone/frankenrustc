//! Runs generated functions for real: writes them into a small program of their own that needs no linker and no library,
//! starts it, and reads what each call left in the registers.
//!
//! The arguments are placed here once more, after the text of the System V convention, and not by the code under test:
//! those that a function gets, and those that it has to hand on to others. Whoever it calls leaves nothing as it was that
//! a callee may change.
//!
//! There is a small unwinder as well. It finds its way with what the generator says about calls that may panic and about
//! registers that a function saves, and it leaves garbage wherever the real one promises nothing. How the real one gets to
//! know these things is not tested here.

use std::fs::{File, OpenOptions};
use std::ops::Range;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use frc_export::StrId;
use frc_isa::x64::{self as isa, Code, Cond, Gpr, Mem, Scale, Xmm};
use frc_reflex::machine::{RelocationKind, Symbol};
use frc_reflex::sinew::Code as Function;
use frc_sinew::interpret::memory::Piece;
use frc_sinew::{Pass, Scalar, SignatureData, Type};

use crate::world::{ANSWERS, ENDS, EXCEPTION, FIXED, PANICS, ROOM, known};

/// Functions that call each other by their places here, and the signatures of those that [`known`] knows.
pub struct Unit<'c> {
    pub codes: Vec<Function>,
    pub called: &'c [SignatureData],
}

/// How the registers are before a call.
#[derive(Clone, Debug)]
pub struct Run {
    /// The unit whose first function is called.
    pub unit: usize,
    /// As in [`GENERAL`].
    pub general: [u64; 9],
    pub floats: [u64; 8],
    /// Those that a function has to give back, as in [`KEPT`].
    pub kept: [u64; 6],
    pub stack: Vec<u64>,
    /// Which calls panic, as in the world of the interpreter.
    pub throws: u64,
}

/// How a call ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    Returned,
    /// A panic has left the function.
    Unwound,
    /// The function was called that ends the program.
    Ended,
    /// The unwinder does not know where to go, or something was wrong with what it got.
    Lost,
}

/// How the registers are after a call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Left {
    pub how: How,
    /// `rax`, `rdx`, `xmm0` and `xmm1`.
    pub general: [u64; 2],
    pub floats: [u64; 2],
    /// Those that a function has to give back. A panic brings them back as well.
    pub kept: [u64; 6],
    /// How far the stack pointer is from where it was.
    pub moved: u64,
    /// What the function has handed on to others, as [`heard`] adds it up, and how often it has called one.
    pub sum: u64,
    pub count: u64,
    /// What the last check that failed has handed on.
    pub panic: [u64; 3],
}

const GENERAL: [Gpr; 9] = [Gpr::RDI, Gpr::RDX, Gpr::RCX, Gpr::R8, Gpr::R9, Gpr::RAX, Gpr::R10, Gpr::R11, Gpr::RSI];
/// Where the arguments go one after the other, as places in [`GENERAL`].
const ARGS: [usize; 6] = [0, 8, 1, 2, 3, 4];
const FLOATS: usize = 8;
const KEPT: [Gpr; 6] = [Gpr::RBX, Gpr::RBP, Gpr::R12, Gpr::R13, Gpr::R14, Gpr::R15];

const BASE: u64 = 0x40_0000;
/// Where [`FIXED`] is in the program, then words that change, and then the driver.
pub const FIXED_AT: u64 = BASE + 0x80;
/// Where the next call is, the address of its function, and the stack pointer. Behind them is what is written after each
/// call, and then what a stand-in has found.
const OWN_AT: u64 = BASE + 0x100;
/// The stack of a program that has a small one, or 0.
const STACK_AT: u64 = BASE + 0x2f0;
/// Where [`ROOM`] is. Unlike in the interpreter, whatever one call leaves there is still there for the next one. It is also
/// the thread's own memory, which ends where the thread pointer points to, at the address of that place.
const ROOM_AT: u64 = BASE + 0x300;
const THREAD_AT: u64 = ROOM_AT + 64;
const DRIVER_AT: u64 = THREAD_AT + 16;

/// A page that nobody may touch, with others around it that hold zeros. A small stack lies behind it. The next multiple of
/// more than a page lies before it, so that whoever rounds the stack pointer down can step over it.
pub const GUARD_AT: u64 = 0x2000_1000;
const AROUND: u64 = 64 * 4096;

/// Words of a call before those for its stack.
const WORDS: i32 = 2 + 9 + 8 + 6 + 2;
/// Words that are written after a call.
const OUT: usize = 2 + 2 + 6 + 3 + 4;
const MOVED: usize = 10;
const SUM: usize = 11;
const COUNT: usize = 12;
const HOW: usize = 13;
const PANIC: usize = 14;

/// Words that a stand-in looks at before those on the stack: the registers for arguments, `rax` and the stack pointer.
const LOOKS: usize = ARGS.len() + FLOATS + 2;
/// Words of the driver behind those: which calls panic, the calls of the present unit, where a panic goes, and the
/// registers of the frame that the unwinder looks at.
const THROWS: usize = 3 + OUT + LOOKS;
const SITES: usize = THROWS + 1;
const PAD: usize = THROWS + 2;
const FRAME: usize = THROWS + 3;
const FACTOR: u64 = 0x9e37_79b9_7f4a_7c15;
/// No address, and as a float neither small nor a NaN.
const GARBAGE: u64 = 0xdead_beef_0bad_f00d;

type Written<T = ()> = Result<T, isa::Refused>;

// -------------------------------------------------------------------- arguments

/// Where a word of an argument goes: to one of the six registers, to one of the eight for floats, or to the stack.
#[derive(Clone, Copy, Debug)]
enum Spot {
    General(usize),
    Float(usize),
    Stack(usize),
}

impl Spot {
    /// Which of the words this is that a stand-in looks at.
    fn look(self) -> usize {
        match self {
            Spot::General(n) => n,
            Spot::Float(n) => ARGS.len() + n,
            Spot::Stack(n) => LOOKS + n,
        }
    }
}

/// A word of an argument, and which of its bits mean something.
struct Word {
    spot: Spot,
    bits: u64,
}

/// Where the words of each argument go, and how many there are on the stack.
fn travel(signature: &SignatureData) -> (Vec<Vec<Word>>, usize) {
    let of = |ty: Type| ty.as_scalar().expect("an argument that is a scalar");
    let params = &signature.params;
    let (mut ints, mut floats, mut stack) = (0, 0, 0_usize);
    let mut all = Vec::new();
    while all.len() < params.len() {
        // A struct goes to registers as a whole, or not at all.
        let rest = &params[all.len()..];
        let group = &rest[..=rest.iter().take_while(|(_, pass)| matches!(pass, Pass::WithNext)).count()];
        let (mut more_ints, mut more_floats) = (0, 0);
        for (ty, pass) in group {
            match of(*ty) {
                _ if matches!(pass, Pass::Stack { .. }) => {}
                Scalar::I128 => more_ints += 2,
                of if of.is_float() => more_floats += 1,
                _ => more_ints += 1,
            }
        }
        let fits = ints + more_ints <= ARGS.len() && floats + more_floats <= FLOATS;
        for (ty, pass) in group {
            let mut words = Vec::new();
            if let Pass::Stack { size, align } = *pass {
                stack = stack.next_multiple_of((align as usize / 8).max(1));
                for at in (0..size).step_by(8) {
                    words.push(Word { spot: Spot::Stack(stack), bits: u64::MAX >> (64 - 8 * (size - at).min(8)) });
                    stack += 1;
                }
                all.push(words);
                continue;
            }
            let of = of(*ty);
            let bits = match pass {
                // Whoever calls extends up to 32 bits.
                Pass::Zeros | Pass::Sign => 0xffff_ffff,
                _ => u64::MAX >> (64 - 8 * of.bytes().min(8)),
            };
            if !fits && of == Scalar::I128 {
                stack = stack.next_multiple_of(2);
            }
            for _ in 0..if of == Scalar::I128 { 2 } else { 1 } {
                let (count, spot): (_, fn(usize) -> Spot) = match () {
                    () if !fits => (&mut stack, Spot::Stack),
                    () if of.is_float() => (&mut floats, Spot::Float),
                    () => (&mut ints, Spot::General),
                };
                words.push(Word { spot: spot(*count), bits });
                *count += 1;
            }
            all.push(words);
        }
    }
    (all, stack)
}

/// An argument in words, with its sign as far as it goes.
fn halves(ty: Type, pass: Pass, arg: u128) -> [u64; 2] {
    let above = 64 - 8 * ty.bytes().map_or(8, |bytes| bytes.min(8));
    let low = arg as u64;
    [if pass == Pass::Sign { ((low << above) as i64 >> above) as u64 } else { low }, (arg >> 64) as u64]
}

/// For each word that a stand-in looks at, which of its bits mean something.
fn masks(signature: &SignatureData) -> Vec<u64> {
    let (all, stack) = travel(signature);
    let mut masks = vec![0; LOOKS + stack];
    for word in all.iter().flatten() {
        masks[word.spot.look()] = word.bits;
    }
    if signature.variadic.is_some() {
        masks[LOOKS - 2] = 0xff;
    }
    masks[LOOKS - 1] = aligned(signature) - 1;
    masks
}

/// The arguments on the stack begin at a multiple of this.
fn aligned(signature: &SignatureData) -> u64 {
    let each = signature.params.iter().map(|(_, pass)| match pass {
        Pass::Stack { align, .. } => u64::from(*align),
        _ => 16,
    });
    each.fold(16, u64::max)
}

/// Adds up what a stand-in finds if it gets what the interpreter has noted.
pub fn heard(sum: u64, signature: &SignatureData, noted: &[Piece]) -> Result<u64, String> {
    let (all, stack) = travel(signature);
    let mut words = vec![0; LOOKS + stack];
    let mut noted = noted.iter();
    let mut next = |bytes: u64| {
        let piece = noted.next().ok_or("too few arguments")?;
        piece.as_number(bytes).map_err(|stop| format!("{stop:?} for an argument"))
    };
    let mut floats = 0;
    for ((ty, pass), places) in signature.params.iter().zip(&all) {
        let mut put = |word: &Word, value: u64| {
            words[word.spot.look()] = value & word.bits;
            floats += u64::from(matches!(word.spot, Spot::Float(_)));
        };
        if let Pass::Stack { .. } = pass {
            for word in places {
                put(word, next(u64::from(8 - word.bits.leading_zeros() / 8))? as u64);
            }
        } else {
            let arg = next(ty.bytes().ok_or("an argument without a size")?)?;
            places.iter().zip(halves(*ty, *pass, arg)).for_each(|(word, value)| put(word, value));
        }
    }
    if signature.variadic.is_some() {
        words[LOOKS - 2] = floats;
    }
    // After a call, the return address lies below the arguments.
    words[LOOKS - 1] = aligned(signature) - 8;
    Ok(words.iter().fold(sum, |sum, word| (sum ^ word).wrapping_mul(FACTOR).rotate_right(29)))
}

/// The same for the function that a failed check calls. Its arguments are in [`Left::panic`].
pub fn failed(sum: u64) -> u64 {
    (sum ^ 8).wrapping_mul(FACTOR).rotate_right(29)
}

impl Run {
    /// A call with these arguments. Whatever does not matter gets a random value: other registers, and the upper bits of
    /// small arguments whose convention says nothing about them.
    pub fn new(unit: usize, signature: &SignatureData, args: &[u128], mut random: impl FnMut() -> u64) -> Run {
        let (all, stack) = travel(signature);
        let mut run = Run {
            unit,
            general: std::array::from_fn(|_| random()),
            floats: std::array::from_fn(|_| random()),
            kept: std::array::from_fn(|_| random()),
            stack: (0..stack.next_multiple_of(2)).map(|_| random()).collect(),
            throws: 0,
        };
        for (((ty, pass), arg), words) in signature.params.iter().zip(args).zip(&all) {
            assert!(!matches!(pass, Pass::Stack { .. }), "only functions here hand on copies");
            for (word, value) in words.iter().zip(halves(*ty, *pass, *arg)) {
                let to = match word.spot {
                    Spot::General(n) => &mut run.general[ARGS[n]],
                    Spot::Float(n) => &mut run.floats[n],
                    Spot::Stack(n) => &mut run.stack[n],
                };
                *to = value & word.bits | *to & !word.bits;
            }
        }
        run
    }

    fn words(&self, at: u64, sites: u64) -> impl Iterator<Item = u64> {
        let first = [at, self.stack.len() as u64];
        let registers = self.general.into_iter().chain(self.floats).chain(self.kept);
        first.into_iter().chain(registers).chain([self.throws, sites]).chain(self.stack.iter().copied())
    }
}

// -------------------------------------------------------------------- code

fn own(n: usize) -> Mem {
    Mem::absolute((OWN_AT + 8 * n as u64) as i32)
}

fn out(n: usize) -> Mem {
    own(3 + n)
}

fn xmm(n: u8) -> Xmm {
    Xmm::new(n).expect("there are 16")
}

/// How far it is back to a place, for a jump that ends so many bytes behind the present end.
fn back(c: &Code, to: usize, length: i64) -> i64 {
    to as i64 - (c.bytes().len() as i64 + length)
}

/// The jump that ends at `end` leads here.
fn patch(c: &mut Code, end: usize) {
    let distance = (c.bytes().len() - end) as i32;
    c.bytes_mut()[end - 4..end].copy_from_slice(&distance.to_le_bytes());
}

/// The program that makes all calls, and where its other functions begin.
struct Driver {
    code: Vec<u8>,
    /// What a failed check calls.
    panics: usize,
    /// Ends the program because a panic must not go on.
    ends: usize,
    /// `_Unwind_Resume`.
    resumes: usize,
    /// Unwinds as if the function had panicked that called whoever jumps here.
    throws: usize,
}

/// Calls everything up to a call without a function.
fn driver() -> Written<Driver> {
    let mut code = Code::new(&[]);
    let c = &mut code;
    // prctl(PR_SET_DUMPABLE, 0): a crash is a result like any other here. With a report about each one, it takes a second
    // instead of a millisecond, and making a function small takes hundreds of them.
    isa::mov_r32_u32(c, Gpr::RAX, 157)?;
    isa::mov_r32_u32(c, Gpr::RDI, 4)?;
    isa::mov_r32_u32(c, Gpr::RSI, 0)?;
    isa::syscall(c)?;
    // arch_prctl(ARCH_SET_FS, THREAD_AT)
    isa::mov_r32_u32(c, Gpr::RAX, 158)?;
    isa::mov_r32_u32(c, Gpr::RDI, 0x1002)?;
    isa::mov_r64_i32(c, Gpr::RSI, THREAD_AT as i64)?;
    isa::syscall(c)?;
    // mmap(.., PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED | MAP_ANONYMOUS, -1, 0), then mprotect(GUARD_AT, 4096, 0)
    isa::mov_r32_u32(c, Gpr::RAX, 9)?;
    isa::mov_r64_i32(c, Gpr::RDI, (GUARD_AT - AROUND) as i64)?;
    isa::mov_r64_i32(c, Gpr::RSI, 2 * AROUND as i64)?;
    isa::mov_r32_u32(c, Gpr::RDX, 3)?;
    isa::mov_r32_u32(c, Gpr::R10, 0x32)?;
    isa::mov_r64_i32(c, Gpr::R8, -1)?;
    isa::mov_r32_u32(c, Gpr::R9, 0)?;
    isa::syscall(c)?;
    isa::mov_r32_u32(c, Gpr::RAX, 10)?;
    isa::mov_r64_i32(c, Gpr::RDI, GUARD_AT as i64)?;
    isa::mov_r64_i32(c, Gpr::RSI, 4096)?;
    isa::mov_r32_u32(c, Gpr::RDX, 0)?;
    isa::syscall(c)?;
    isa::mov_r64_m64(c, Gpr::RAX, Mem::absolute(STACK_AT as i32))?;
    isa::test_r64_r64(c, Gpr::RAX, Gpr::RAX)?;
    isa::cmovcc_r64_r64(c, Cond::NE, Gpr::RSP, Gpr::RAX)?;
    let again = c.bytes().len();
    for n in [SUM, COUNT, HOW, PANIC, PANIC + 1, PANIC + 2] {
        isa::mov_m64_i32(c, out(n), 0)?;
    }
    isa::mov_r64_m64(c, Gpr::RSI, own(0))?;
    isa::mov_r64_m64(c, Gpr::RAX, Mem::base(Gpr::RSI, 0))?;
    isa::mov_m64_r64(c, own(1), Gpr::RAX)?;
    isa::test_r64_r64(c, Gpr::RAX, Gpr::RAX)?;
    isa::jcc_rel32(c, Cond::E, 0)?;
    let done = c.bytes().len();
    for (n, to) in (2 + 9 + 8 + 6..).zip([THROWS, SITES]) {
        isa::mov_r64_m64(c, Gpr::RAX, Mem::base(Gpr::RSI, 8 * n))?;
        isa::mov_m64_r64(c, own(to), Gpr::RAX)?;
    }

    // The stack, the last word first.
    isa::mov_r64_m64(c, Gpr::RCX, Mem::base(Gpr::RSI, 8))?;
    let push = c.bytes().len();
    isa::test_r64_r64(c, Gpr::RCX, Gpr::RCX)?;
    isa::jcc_rel32(c, Cond::E, 0)?;
    let pushed = c.bytes().len();
    isa::mov_r64_m64(c, Gpr::RAX, Mem::indexed(Gpr::RSI, Gpr::RCX, Scale::Eight, 8 * (WORDS - 1)))?;
    isa::push_r64(c, Gpr::RAX)?;
    isa::add_r64_i8(c, Gpr::RCX, -1)?;
    isa::jmp_rel32(c, back(c, push, 5))?;
    patch(c, pushed);

    for n in 0..8 {
        isa::movsd_x_m64(c, xmm(n), Mem::base(Gpr::RSI, 8 * (2 + 9 + i32::from(n))))?;
    }
    for (n, register) in (2 + 9 + 8..).zip(KEPT) {
        isa::mov_r64_m64(c, register, Mem::base(Gpr::RSI, 8 * n))?;
    }
    isa::mov_m64_r64(c, own(2), Gpr::RSP)?;
    // `rsi` is the last one.
    for (n, register) in (2..).zip(GENERAL) {
        isa::mov_r64_m64(c, register, Mem::base(Gpr::RSI, 8 * n))?;
    }
    isa::call_m64(c, own(1))?;

    // Here a panic ends as well.
    let left = c.bytes().len();
    isa::mov_m64_r64(c, out(0), Gpr::RAX)?;
    isa::mov_m64_r64(c, out(1), Gpr::RDX)?;
    for n in 0..2 {
        isa::movsd_m64_x(c, out(2 + usize::from(n)), xmm(n))?;
    }
    for (n, register) in (4..).zip(KEPT) {
        isa::mov_m64_r64(c, out(n), register)?;
    }
    isa::sub_r64_m64(c, Gpr::RSP, own(2))?;
    isa::mov_m64_r64(c, out(MOVED), Gpr::RSP)?;
    let next = c.bytes().len();
    isa::mov_r64_m64(c, Gpr::RSP, own(2))?;

    // On to the next call, without what this one had on the stack.
    isa::mov_r64_m64(c, Gpr::RSI, own(0))?;
    isa::mov_r64_m64(c, Gpr::RCX, Mem::base(Gpr::RSI, 8))?;
    isa::lea_r64_mem(c, Gpr::RSP, Mem::indexed(Gpr::RSP, Gpr::RCX, Scale::Eight, 0))?;
    isa::lea_r64_mem(c, Gpr::RSI, Mem::indexed(Gpr::RSI, Gpr::RCX, Scale::Eight, 8 * WORDS))?;
    isa::mov_m64_r64(c, own(0), Gpr::RSI)?;
    // write(1, out, ..)
    isa::mov_r32_u32(c, Gpr::RAX, 1)?;
    isa::mov_r32_u32(c, Gpr::RDI, 1)?;
    isa::mov_r64_i32(c, Gpr::RSI, OWN_AT as i64 + 24)?;
    isa::mov_r32_u32(c, Gpr::RDX, 8 * OUT as i64)?;
    isa::syscall(c)?;
    isa::jmp_rel32(c, back(c, again, 5))?;
    patch(c, done);
    // exit(0)
    isa::mov_r32_u32(c, Gpr::RAX, 60)?;
    isa::mov_r32_u32(c, Gpr::RDI, 0)?;
    isa::syscall(c)?;

    let lost = c.bytes().len();
    isa::mov_m64_i32(c, out(HOW), How::Lost as i64)?;
    isa::jmp_rel32(c, back(c, next, 5))?;
    // After a call, the stack pointer is 8 more than a multiple of 16.
    let is_aligned = |c: &mut Code| {
        isa::mov_r64_r64(c, Gpr::RAX, Gpr::RSP)?;
        isa::and_r64_i8(c, Gpr::RAX, 15)?;
        isa::cmp_r64_i8(c, Gpr::RAX, 8)?;
        isa::jcc_rel32(c, Cond::NE, back(c, lost, 6))
    };

    let ends = c.bytes().len();
    is_aligned(c)?;
    isa::mov_m64_i32(c, out(HOW), How::Ended as i64)?;
    isa::jmp_rel32(c, back(c, next, 5))?;

    let panics = c.bytes().len();
    for (n, register) in [Gpr::RDI, Gpr::RSI, Gpr::RDX].into_iter().enumerate() {
        isa::mov_m64_r64(c, out(PANIC + n), register)?;
    }
    isa::mov_r64_r64(c, Gpr::RAX, Gpr::RSP)?;
    isa::and_r64_i8(c, Gpr::RAX, 15)?;
    isa::xor_r64_m64(c, Gpr::RAX, out(SUM))?;
    isa::movabs_r64_i64(c, Gpr::R8, FACTOR as i64)?;
    isa::imul_r64_r64(c, Gpr::RAX, Gpr::R8)?;
    isa::ror_r64_u6(c, Gpr::RAX, 29)?;
    isa::mov_m64_r64(c, out(SUM), Gpr::RAX)?;
    isa::mov_r64_m64(c, Gpr::RAX, out(COUNT))?;
    isa::add_r64_i8(c, Gpr::RAX, 1)?;
    isa::mov_m64_r64(c, out(COUNT), Gpr::RAX)?;
    isa::jmp_rel32(c, 0)?;
    let thrown = c.bytes().len();

    let resumes = c.bytes().len();
    is_aligned(c)?;
    isa::cmp_r64_i32(c, Gpr::RDI, EXCEPTION as i64)?;
    isa::jcc_rel32(c, Cond::NE, back(c, lost, 6))?;

    patch(c, thrown);
    let throws = c.bytes().len();
    unwinder(c, left, lost)?;
    Ok(Driver { code: code.into_bytes(), panics, ends, resumes, throws })
}

/// Goes from one function to its caller until a call has a landing pad, or up to the driver, where the first call returns
/// to `left`. For the functions of a unit, there is a table with four words for each call that may panic: where it begins
/// and ends, its landing pad or 0, and the address of a list with the registers that its function saves.
fn unwinder(c: &mut Code, left: usize, lost: usize) -> Written {
    let frame = |n: usize| own(FRAME + n);
    let restore = |c: &mut Code| {
        for (n, register) in KEPT.into_iter().enumerate() {
            isa::mov_r64_m64(c, register, frame(n))?;
        }
        Written::Ok(())
    };
    let rbp = KEPT.iter().position(|register| *register == Gpr::RBP).expect("a function gives it back");

    // `rdi` is where the return address is.
    for (n, register) in KEPT.into_iter().enumerate() {
        isa::mov_m64_r64(c, frame(n), register)?;
    }
    isa::mov_r64_r64(c, Gpr::RDI, Gpr::RSP)?;
    let further = c.bytes().len();
    isa::mov_r64_m64(c, Gpr::RAX, Mem::base(Gpr::RDI, 0))?;
    isa::add_r64_i8(c, Gpr::RDI, 8)?;
    isa::cmp_r64_i32(c, Gpr::RAX, (DRIVER_AT + left as u64) as i64)?;
    isa::jcc_rel32(c, Cond::E, 0)?;
    let is_out = c.bytes().len();

    // The return address may belong to what comes behind the call. As in the real one, the calls are in the order of
    // their addresses, and the first one that begins further up ends the search.
    isa::add_r64_i8(c, Gpr::RAX, -1)?;
    isa::mov_r64_m64(c, Gpr::RSI, own(SITES))?;
    let next = c.bytes().len();
    isa::cmp_r64_m64(c, Gpr::RAX, Mem::base(Gpr::RSI, 0))?;
    isa::jcc_rel32(c, Cond::B, back(c, lost, 6))?;
    isa::cmp_r64_m64(c, Gpr::RAX, Mem::base(Gpr::RSI, 8))?;
    isa::jcc_rel32(c, Cond::B, 0)?;
    let found = c.bytes().len();
    isa::add_r64_i8(c, Gpr::RSI, 32)?;
    isa::jmp_rel32(c, back(c, next, 5))?;
    patch(c, found);
    isa::mov_r64_m64(c, Gpr::RCX, Mem::base(Gpr::RSI, 16))?;
    isa::test_r64_r64(c, Gpr::RCX, Gpr::RCX)?;
    isa::jcc_rel32(c, Cond::NE, 0)?;
    let has_pad = c.bytes().len();

    // Out of this frame. The list has places in `KEPT` and distances from the frame pointer.
    isa::mov_r64_m64(c, Gpr::RDX, Mem::base(Gpr::RSI, 24))?;
    isa::mov_r64_m64(c, Gpr::R8, frame(rbp))?;
    let each = c.bytes().len();
    isa::mov_r64_m64(c, Gpr::RCX, Mem::base(Gpr::RDX, 0))?;
    isa::cmp_r64_i8(c, Gpr::RCX, -1)?;
    isa::jcc_rel32(c, Cond::E, 0)?;
    let all = c.bytes().len();
    isa::mov_r64_m64(c, Gpr::R9, Mem::base(Gpr::RDX, 8))?;
    isa::mov_r64_m64(c, Gpr::R9, Mem::indexed(Gpr::R8, Gpr::R9, Scale::One, 0))?;
    let first = (OWN_AT + 8 * FRAME as u64) as i32;
    isa::mov_m64_r64(c, Mem::scaled(Gpr::RCX, Scale::Eight, first), Gpr::R9)?;
    isa::add_r64_i8(c, Gpr::RDX, 16)?;
    isa::jmp_rel32(c, back(c, each, 5))?;
    patch(c, all);
    isa::mov_r64_m64(c, Gpr::RCX, Mem::base(Gpr::R8, 0))?;
    isa::mov_m64_r64(c, frame(rbp), Gpr::RCX)?;
    isa::lea_r64_mem(c, Gpr::RDI, Mem::base(Gpr::R8, 8))?;
    isa::jmp_rel32(c, back(c, further, 5))?;

    // To the landing pad. The stack pointer is where it was before the call.
    patch(c, has_pad);
    isa::mov_m64_r64(c, own(PAD), Gpr::RCX)?;
    isa::mov_r64_r64(c, Gpr::RSP, Gpr::RDI)?;
    wreck(c, &[Gpr::RCX, Gpr::RDX, Gpr::RSI, Gpr::RDI, Gpr::R8, Gpr::R9, Gpr::R10], 0..16)?;
    restore(c)?;
    isa::mov_r32_u32(c, Gpr::RAX, EXCEPTION as i64)?;
    isa::jmp_m64(c, own(PAD))?;

    patch(c, is_out);
    isa::mov_r64_r64(c, Gpr::RSP, Gpr::RDI)?;
    restore(c)?;
    isa::mov_m64_i32(c, out(HOW), How::Unwound as i64)?;
    isa::jmp_rel32(c, back(c, left, 5))
}

/// Leaves garbage in these registers, and below the stack pointer.
fn wreck(c: &mut Code, general: &[Gpr], floats: Range<u8>) -> Written {
    isa::movabs_r64_i64(c, Gpr::R11, GARBAGE as i64)?;
    for register in general {
        isa::mov_r64_r64(c, *register, Gpr::R11)?;
    }
    for n in floats {
        isa::movq_x_r64(c, xmm(n), Gpr::R11)?;
    }
    for n in 1..=32 {
        isa::mov_m64_r64(c, Mem::base(Gpr::RSP, -8 * n), Gpr::R11)?;
    }
    Ok(())
}

/// Stands in for a function that the interpreter carries out itself. `r11` is the address of how many words it looks at,
/// and behind that number are how willingly it panics, as [`known`] says, and the masks of the words. To panic, it goes on
/// at `throws`.
fn stand_in(throws: u64) -> Written<Vec<u8>> {
    let mut code = Code::new(&[]);
    let c = &mut code;
    let look = |n: usize| own(3 + OUT + n);
    for (n, arg) in ARGS.into_iter().enumerate() {
        isa::mov_m64_r64(c, look(n), GENERAL[arg])?;
    }
    for n in 0..FLOATS {
        isa::movsd_m64_x(c, look(ARGS.len() + n), xmm(n as u8))?;
    }
    isa::mov_m64_r64(c, look(LOOKS - 2), Gpr::RAX)?;
    isa::mov_m64_r64(c, look(LOOKS - 1), Gpr::RSP)?;

    let mix = |c: &mut Code| {
        isa::and_r64_m64(c, Gpr::RDX, Mem::indexed(Gpr::R11, Gpr::RCX, Scale::Eight, 16))?;
        isa::xor_r64_r64(c, Gpr::RAX, Gpr::RDX)?;
        isa::imul_r64_r64(c, Gpr::RAX, Gpr::R8)?;
        isa::ror_r64_u6(c, Gpr::RAX, 29)?;
        isa::add_r64_i8(c, Gpr::RCX, 1)
    };
    isa::mov_r64_m64(c, Gpr::RAX, out(SUM))?;
    isa::movabs_r64_i64(c, Gpr::R8, FACTOR as i64)?;
    isa::mov_r32_u32(c, Gpr::RCX, 0)?;
    let again = c.bytes().len();
    let first = (OWN_AT + 8 * (3 + OUT as u64)) as i32;
    isa::mov_r64_m64(c, Gpr::RDX, Mem::scaled(Gpr::RCX, Scale::Eight, first))?;
    mix(c)?;
    isa::cmp_r64_i8(c, Gpr::RCX, LOOKS as i64)?;
    isa::jcc_rel32(c, Cond::NE, back(c, again, 6))?;

    let again = c.bytes().len();
    isa::cmp_r64_m64(c, Gpr::RCX, Mem::base(Gpr::R11, 0))?;
    isa::jcc_rel32(c, Cond::E, 0)?;
    let done = c.bytes().len();
    let word = Mem::indexed(Gpr::RSP, Gpr::RCX, Scale::Eight, 8 - 8 * LOOKS as i32);
    isa::mov_r64_m64(c, Gpr::RDX, word)?;
    // What a function finds on the stack belongs to it.
    isa::mov_m64_r64(c, word, Gpr::R8)?;
    mix(c)?;
    isa::jmp_rel32(c, back(c, again, 5))?;
    patch(c, done);
    isa::mov_m64_r64(c, out(SUM), Gpr::RAX)?;
    isa::mov_r64_m64(c, Gpr::RAX, out(COUNT))?;
    isa::add_r64_i8(c, Gpr::RAX, 1)?;
    isa::mov_m64_r64(c, out(COUNT), Gpr::RAX)?;

    isa::mov_r64_m64(c, Gpr::RAX, own(THROWS))?;
    isa::rol_r64_u6(c, Gpr::RAX, 1)?;
    isa::mov_m64_r64(c, own(THROWS), Gpr::RAX)?;
    isa::and_r64_i8(c, Gpr::RAX, 1)?;
    isa::add_r64_m64(c, Gpr::RAX, Mem::base(Gpr::R11, 8))?;
    isa::cmp_r64_i8(c, Gpr::RAX, 2)?;
    isa::jcc_rel32(c, Cond::B, 0)?;
    let returns = c.bytes().len();
    isa::mov_r64_i32(c, Gpr::R10, throws as i64)?;
    isa::jmp_r64(c, Gpr::R10)?;
    patch(c, returns);

    wreck(c, &[Gpr::RCX, Gpr::RSI, Gpr::RDI, Gpr::R8, Gpr::R9, Gpr::R10], 2..16)?;
    for n in 0..2 {
        isa::movabs_r64_i64(c, Gpr::RAX, ANSWERS[2 + usize::from(n)] as i64)?;
        isa::movq_x_r64(c, xmm(n), Gpr::RAX)?;
    }
    isa::movabs_r64_i64(c, Gpr::RAX, ANSWERS[0] as i64)?;
    isa::movabs_r64_i64(c, Gpr::RDX, ANSWERS[1] as i64)?;
    isa::ret(c)?;
    Ok(code.into_bytes())
}

/// Functions of the C library, exactly. The remainder comes from the old floating-point unit, which has an instruction for
/// it: it is repeated until it says that it is done. The others are one instruction that not every x86-64 has.
///
/// Those for memory use the repeated instructions for strings. `memcpy` goes forwards whatever overlaps, unlike `memmove`.
const RUNTIME: [(&str, &[u8]); 8] = [
    ("memcpy", b"\x48\x89\xd1\xf3\xa4"),
    (
        "memmove",
        b"\x48\x89\xd1\x49\x89\xf8\x49\x29\xf0\x49\x39\xc8\x73\x10\x48\x8d\x74\x0e\xff\x48\x8d\x7c\x0f\xff\
          \xfd\xf3\xa4\xfc\xeb\x02\xf3\xa4",
    ),
    ("memset", b"\x89\xf0\x48\x89\xd1\xf3\xaa"),
    (
        "memcmp",
        b"\x31\xc0\x48\x89\xd1\x48\x85\xc9\x74\x0e\xf3\xa6\x74\x0a\
          \x0f\xb6\x47\xff\x0f\xb6\x4e\xff\x29\xc8",
    ),
    (
        "fmodf",
        b"\xf3\x0f\x11\x4c\x24\xf8\xd9\x44\x24\xf8\xf3\x0f\x11\x44\x24\xf8\xd9\x44\x24\xf8\
          \xd9\xf8\xdf\xe0\xf6\xc4\x04\x75\xf7\xdd\xd9\xd9\x5c\x24\xf8\xf3\x0f\x10\x44\x24\xf8",
    ),
    (
        "fmod",
        b"\xf2\x0f\x11\x4c\x24\xf8\xdd\x44\x24\xf8\xf2\x0f\x11\x44\x24\xf8\xdd\x44\x24\xf8\
          \xd9\xf8\xdf\xe0\xf6\xc4\x04\x75\xf7\xdd\xd9\xdd\x5c\x24\xf8\xf2\x0f\x10\x44\x24\xf8",
    ),
    ("fmaf", b"\xc4\xe2\x71\xa9\xc2"),
    ("fma", b"\xc4\xe2\xf1\xa9\xc2"),
];

fn runtime(name: &str, work: &[u8]) -> Written<Vec<u8>> {
    let mut code = Code::new(&[]);
    let all = [Gpr::RAX, Gpr::RCX, Gpr::RDX, Gpr::RSI, Gpr::RDI, Gpr::R8, Gpr::R9, Gpr::R10];
    // What the result does not need.
    match name {
        "memcmp" => wreck(&mut code, &all[1..], 0..16)?,
        _ if name.starts_with("mem") => wreck(&mut code, &all, 0..16)?,
        _ => wreck(&mut code, &all, 1..16)?,
    }
    isa::ret(&mut code)?;
    Ok([work, code.bytes()].concat())
}

/// Goes on with a stand-in, whose table is here.
fn stub(table: u64, stand_in: u64) -> Written<Vec<u8>> {
    let mut code = Code::new(&[]);
    isa::mov_r64_i32(&mut code, Gpr::R11, table as i64)?;
    isa::mov_r64_i32(&mut code, Gpr::R10, stand_in as i64)?;
    isa::jmp_r64(&mut code, Gpr::R10)?;
    Ok(code.into_bytes())
}

// -------------------------------------------------------------------- the program

/// A file that is in memory from [`BASE`] on as it is.
struct Image(Vec<u8>);

impl Image {
    /// Puts something at the end, and says at which address.
    fn put(&mut self, bytes: &[u8]) -> u64 {
        self.0.resize(self.0.len().next_multiple_of(16), 0xcc);
        let at = BASE + self.0.len() as u64;
        self.0.extend_from_slice(bytes);
        at
    }

    fn put_words(&mut self, words: &[u64]) -> u64 {
        let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        self.put(&bytes)
    }

    fn write(&mut self, at: u64, bytes: &[u8]) {
        self.0[(at - BASE) as usize..][..bytes.len()].copy_from_slice(bytes);
    }
}

/// Which stack a program runs on.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Stack {
    /// The one that it gets from the system.
    Large,
    /// One with so many bytes, right behind the page at [`GUARD_AT`].
    Small(u64),
}

/// Writes the table that [`unwinder`] reads, with the calls of these functions in the order that the generator gives.
fn put_sites(image: &mut Image, unit: &Unit, starts: &[u64]) -> u64 {
    let mut sites = Vec::new();
    for (function, start) in unit.codes.iter().zip(starts) {
        let mut list = Vec::new();
        if let Some(saved) = function.saved {
            let is_saved = |register: &Gpr| saved.registers & 1 << register.number() != 0;
            let mut registers: Vec<_> = Gpr::ALL.into_iter().filter(is_saved).collect();
            registers.sort_unstable();
            for (n, register) in (0..).zip(registers) {
                let place = KEPT.iter().position(|kept| *kept == register).expect("a register that has to come back");
                list.extend([place as u64, -i64::from(saved.below + 8 * n) as u64]);
            }
        }
        list.push(u64::MAX);
        let list = image.put_words(&list);
        for call in &function.calls {
            let pad = call.pad.map_or(0, |(pad, _)| start + u64::from(pad));
            sites.extend([start + u64::from(call.start), start + u64::from(call.end), pad, list]);
        }
    }
    // Nothing is behind this one.
    sites.push(u64::MAX);
    image.put_words(&sites)
}

/// An executable file for x86-64 Linux with one part that may be read, written and executed.
fn program(units: &[Unit], runs: &[Run], stack: Stack) -> Vec<u8> {
    let code = "every operand fits";
    let mut image = Image(vec![0; (DRIVER_AT - BASE) as usize]);
    image.write(FIXED_AT, &std::array::from_fn::<u8, 16, _>(|n| n as u8 + 1));
    let driver = driver().expect(code);
    assert_eq!(image.put(&driver.code), DRIVER_AT);
    let [panics, ends, resumes, throws] =
        [driver.panics, driver.ends, driver.resumes, driver.throws].map(|at| DRIVER_AT + at as u64);
    image.write(THREAD_AT, &THREAD_AT.to_le_bytes());
    // `mov rax, [rax + 8]` and `ret`: finds a thread-local for a library that is loaded late.
    let finder = image.put(b"\x48\x8b\x40\x08\xc3");
    let stand_in = image.put(&stand_in(throws).expect(code));
    let library = RUNTIME.map(|(name, work)| (name, image.put(&runtime(name, work).expect(code))));
    let starts: Vec<Vec<u64>> =
        units.iter().map(|unit| unit.codes.iter().map(|code| image.put(&code.bytes)).collect()).collect();
    let mut sites = Vec::new();
    for (unit, starts) in units.iter().zip(&starts) {
        sites.push(put_sites(&mut image, unit, starts));
        // Each one three times, since they differ in how willingly they panic.
        let mut called = Vec::new();
        for signature in unit.called {
            let masks = masks(signature);
            called.push([0, 1, 2].map(|panics| {
                let table: Vec<u64> = [masks.len() as u64, panics].into_iter().chain(masks.iter().copied()).collect();
                let table = image.put_words(&table);
                image.put(&stub(table, stand_in).expect(code))
            }));
        }
        // What a linker does.
        for (function, start) in unit.codes.iter().zip(starts) {
            for one in &function.relocations {
                let to = match one.to {
                    Symbol::Named(StrId(PANICS)) => panics,
                    Symbol::Named(StrId(ENDS)) => ends,
                    Symbol::Named(StrId(FIXED)) => FIXED_AT,
                    Symbol::Named(StrId(ROOM)) => ROOM_AT,
                    Symbol::Named(StrId(n)) => match known(n) {
                        Some((signature, panics)) => called[signature][panics as usize],
                        None => starts[n as usize],
                    },
                    Symbol::Runtime("_Unwind_Resume") => resumes,
                    Symbol::Runtime(name) => {
                        let is_there = !name.starts_with("fma") || std::arch::is_x86_feature_detected!("fma");
                        assert!(is_there, "this processor cannot stand in for {name}");
                        library.iter().find(|(known, _)| *known == name).expect("a known function").1
                    }
                    other => panic!("{other:?} in a test"), // ubs:ignore - a test fails here
                };
                let field = start + u64::from(one.at);
                let from_thread = to.wrapping_sub(THREAD_AT);
                let to = match one.kind {
                    RelocationKind::X64Call | RelocationKind::X64Relative => to,
                    RelocationKind::X64Table => image.put_words(&[to]),
                    RelocationKind::X64ThreadLocal => {
                        image.write(field, &(from_thread as i64 + one.addend).to_le_bytes()[..4]);
                        continue;
                    }
                    RelocationKind::X64ThreadLocalTable => image.put_words(&[from_thread]),
                    RelocationKind::X64ThreadLocalFinder => image.put_words(&[finder, from_thread]),
                    // It only marks the call.
                    RelocationKind::X64ThreadLocalFind => continue,
                    other => panic!("{other:?} in a test"), // ubs:ignore - a test fails here
                };
                let distance = i32::try_from(to as i64 + one.addend - field as i64).expect("all is close together");
                image.write(field, &distance.to_le_bytes());
            }
        }
    }
    let words = |run: &Run| run.words(starts[run.unit][0], sites[run.unit]).collect::<Vec<_>>();
    let calls: Vec<u64> = runs.iter().flat_map(words).chain([0]).collect();
    let calls = image.put_words(&calls);
    image.write(OWN_AT, &calls.to_le_bytes());
    if let Stack::Small(bytes) = stack {
        image.write(STACK_AT, &(GUARD_AT + 4096 + bytes).to_le_bytes());
    }

    let size = image.0.len() as u64;
    assert!(BASE + size < GUARD_AT - AROUND, "there is room for all calls");
    let mut head = b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0".to_vec();
    let half = |head: &mut Vec<u8>, all: &[u16]| all.iter().for_each(|x| head.extend(x.to_le_bytes()));
    let word = |head: &mut Vec<u8>, all: &[u32]| all.iter().for_each(|x| head.extend(x.to_le_bytes()));
    let long = |head: &mut Vec<u8>, all: &[u64]| all.iter().for_each(|x| head.extend(x.to_le_bytes()));
    half(&mut head, &[2, 62]);
    word(&mut head, &[1]);
    long(&mut head, &[DRIVER_AT, 64, 0]);
    word(&mut head, &[0]);
    half(&mut head, &[64, 56, 1, 64, 0, 0]);
    word(&mut head, &[1, 7]);
    long(&mut head, &[0, BASE, BASE, size, size, 4096]);
    assert!(head.len() as u64 <= FIXED_AT - BASE);
    image.write(BASE, &head);
    image.0
}

/// While one thread has a program open for writing, another one that starts a child would hand that on to it for a
/// moment, and the first one could not start its program.
static WRITES: Mutex<()> = Mutex::new(());

/// Makes all calls. If the program does not get to the end, says how it ended, with the calls until then. It is stopped
/// if it takes longer than the `limit`, and then has not ended in any way.
pub fn run(
    name: &str,
    units: &[Unit],
    runs: &[Run],
    stack: Stack,
    limit: Duration,
) -> Result<Vec<Left>, (Vec<Left>, Option<ExitStatus>)> {
    let place = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let (path, out) = (place.join(name), place.join(format!("{name}.out")));
    let mut child = {
        let _alone = WRITES.lock().unwrap_or_else(|broken| broken.into_inner());
        let mut options = OpenOptions::new();
        let mut file = options.write(true).create(true).truncate(true).mode(0o755).open(&path).expect("a new program");
        std::io::Write::write_all(&mut file, &program(units, runs, stack)).expect("room for the program");
        drop(file);
        let out = File::create(&out).expect("a file for the results");
        let mut program = Command::new(&path); // ubs:ignore - it was just written
        program.stdin(Stdio::null()).stdout(out).spawn().expect("the program starts")
    };
    let begin = Instant::now();
    let ended = loop {
        if let Some(status) = child.try_wait().expect("it is our own child") {
            break Some(status);
        }
        if begin.elapsed() > limit {
            child.kill().expect("it still runs");
            child.wait().expect("it is our own child");
            break None;
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    let bytes = std::fs::read(&out).expect("the results");
    let words: Vec<u64> = bytes.as_chunks().0.iter().map(|word| u64::from_le_bytes(*word)).collect();
    let left: Vec<Left> = words
        .as_chunks::<OUT>()
        .0
        .iter()
        .map(|words| Left {
            how: match words[HOW] {
                0 => How::Returned,
                1 => How::Unwound,
                2 => How::Ended,
                _ => How::Lost,
            },
            general: [words[0], words[1]],
            floats: [words[2], words[3]],
            kept: words[4..MOVED].try_into().unwrap(),
            moved: words[MOVED],
            sum: words[SUM],
            count: words[COUNT],
            panic: [words[PANIC], words[PANIC + 1], words[PANIC + 2]],
        })
        .collect();
    if left.len() == runs.len() && ended.is_some_and(|status| status.success()) { Ok(left) } else { Err((left, ended)) }
}
