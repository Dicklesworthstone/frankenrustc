//! x86-64: the code of each operation, and of the way into a function and out of it.
//!
//! What a register holds above the size of a value means nothing. So additions and the like may work on 32 bits, and only
//! what looks at the upper bits or at the flags has to be exact.

use frc_isa::x64::{self as isa, Code, Cond, Gpr, Mem, Refused, Scale, Segment, Xmm};
use frc_sinew::ops::{Effect, Flags, Op};
use frc_sinew::{Block, Body, Convention, Edge, Inst, Link, List, NONE, Pass, Signature, Type, Value};

use self::calls::Thrown;
use self::floats::To;
use super::Links;
use super::plan::{Base, Class, FRAME_ALIGN, How, Piece, Plan, cold, failure, hidden, shape};
use super::walk::{Move, Place, Reached, Register, Set, Start, Target, Walk, bit};
use crate::machine::{Distance, Relocation, RelocationKind, Result, Skip, Symbol};
use crate::unwind::{Action, Call, Saved};

pub mod assembly;
mod atomics;
mod calls;
mod floats;
mod ints;
mod lanes;
mod memory;
mod wide;

pub use self::lanes::keeps;

const RAX: Register = 0;
const RCX: Register = 1;
const RDX: Register = 2;
/// Never holds a piece: for constants that do not fit into an instruction, and to put something aside.
const SPARE: Gpr = Gpr::R11;
const SPARE_VECTOR: Register = 47;

const ARGS: [Register; 6] = [7, 6, RDX, RCX, 8, 9];
const FLOAT_ARGS: Register = 8;
const PAGE: i64 = 4096;
const FAR: Skip = Skip("an offset beyond 2 GiB");

/// All registers but the stack pointer, the frame pointer and the spare ones.
pub const ALL: Set = 0x7fff_0000_f7cf;

fn gpr(register: Register) -> Gpr {
    Gpr::ALL[usize::from(register)]
}

fn xmm(register: Register) -> Xmm {
    Xmm::new(register - 32).expect("a register for vectors")
}

fn ok(done: std::result::Result<(), Refused>) -> Result {
    done.map_err(|_| Skip("an operand that no instruction takes"))
}

/// When a comparison holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Test {
    One(Cond),
    /// Two conditions at once, as for floats that are equal.
    Both(Cond, Cond),
    Either(Cond, Cond),
}

impl Test {
    fn not(self) -> Test {
        match self {
            Test::One(one) => Test::One(one.negated()),
            Test::Both(one, other) => Test::Either(one.negated(), other.negated()),
            Test::Either(one, other) => Test::Both(one.negated(), other.negated()),
        }
    }
}

/// When a sum or a difference did not fit.
fn runs_over(flags: Flags) -> Test {
    Test::One(if flags.has(Flags::SIGNED) { Cond::O } else { Cond::B })
}

/// The second operand of an instruction.
#[derive(Clone, Copy, Debug)]
enum Operand {
    Register(Gpr),
    Memory(Mem),
    /// With its sign, from as many bits as the operation has.
    Number(i32),
}

macro_rules! arithmetic {
    ($($op:ident [$($r:ident)+] [$($m:ident)+] [$($i:ident)+] [$($short:ident)+];)+) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum Two {
            $($op,)+
        }

        /// `to = to op by`, on 1, 2, 4 or 8 bytes. It changes the flags.
        fn two(c: &mut Code, op: Two, bytes: u8, to: Gpr, by: Operand) -> Result {
            let size = bytes.trailing_zeros() as usize;
            ok(match (op, by) {
                $((Two::$op, Operand::Register(by)) => [$(isa::$r),+][size](c, to, by),
                (Two::$op, Operand::Memory(by)) => [$(isa::$m),+][size](c, to, by),
                (Two::$op, Operand::Number(by)) => {
                    if size != 0 && i8::try_from(by).is_ok() {
                        [$(isa::$short),+][size - 1](c, to, by.into())
                    } else {
                        [$(isa::$i),+][size](c, to, by.into())
                    }
                })+
            })
        }
    };
}

arithmetic! {
    Add [add_r8_r8 add_r16_r16 add_r32_r32 add_r64_r64] [add_r8_m8 add_r16_m16 add_r32_m32 add_r64_m64]
        [add_r8_i8 add_r16_i16 add_r32_i32 add_r64_i32] [add_r16_i8 add_r32_i8 add_r64_i8];
    Sub [sub_r8_r8 sub_r16_r16 sub_r32_r32 sub_r64_r64] [sub_r8_m8 sub_r16_m16 sub_r32_m32 sub_r64_m64]
        [sub_r8_i8 sub_r16_i16 sub_r32_i32 sub_r64_i32] [sub_r16_i8 sub_r32_i8 sub_r64_i8];
    AddCarry [adc_r8_r8 adc_r16_r16 adc_r32_r32 adc_r64_r64] [adc_r8_m8 adc_r16_m16 adc_r32_m32 adc_r64_m64]
        [adc_r8_i8 adc_r16_i16 adc_r32_i32 adc_r64_i32] [adc_r16_i8 adc_r32_i8 adc_r64_i8];
    SubBorrow [sbb_r8_r8 sbb_r16_r16 sbb_r32_r32 sbb_r64_r64] [sbb_r8_m8 sbb_r16_m16 sbb_r32_m32 sbb_r64_m64]
        [sbb_r8_i8 sbb_r16_i16 sbb_r32_i32 sbb_r64_i32] [sbb_r16_i8 sbb_r32_i8 sbb_r64_i8];
    And [and_r8_r8 and_r16_r16 and_r32_r32 and_r64_r64] [and_r8_m8 and_r16_m16 and_r32_m32 and_r64_m64]
        [and_r8_i8 and_r16_i16 and_r32_i32 and_r64_i32] [and_r16_i8 and_r32_i8 and_r64_i8];
    Or [or_r8_r8 or_r16_r16 or_r32_r32 or_r64_r64] [or_r8_m8 or_r16_m16 or_r32_m32 or_r64_m64]
        [or_r8_i8 or_r16_i16 or_r32_i32 or_r64_i32] [or_r16_i8 or_r32_i8 or_r64_i8];
    Xor [xor_r8_r8 xor_r16_r16 xor_r32_r32 xor_r64_r64] [xor_r8_m8 xor_r16_m16 xor_r32_m32 xor_r64_m64]
        [xor_r8_i8 xor_r16_i16 xor_r32_i32 xor_r64_i32] [xor_r16_i8 xor_r32_i8 xor_r64_i8];
    Compare [cmp_r8_r8 cmp_r16_r16 cmp_r32_r32 cmp_r64_r64] [cmp_r8_m8 cmp_r16_m16 cmp_r32_m32 cmp_r64_m64]
        [cmp_r8_i8 cmp_r16_i16 cmp_r32_i32 cmp_r64_i32] [cmp_r16_i8 cmp_r32_i8 cmp_r64_i8];
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shift {
    Left,
    Right,
    RightSigned,
}

/// Shifts by what is in `cl`, or by a number that is less than the number of bits.
fn shift(c: &mut Code, op: Shift, bytes: u8, to: Gpr, by: Option<u8>) -> Result {
    let size = bytes.trailing_zeros() as usize;
    ok(match (op, by) {
        (_, Some(0)) => Ok(()),
        (Shift::Left, None) => [isa::shl_r8_cl, isa::shl_r16_cl, isa::shl_r32_cl, isa::shl_r64_cl][size](c, to),
        (Shift::Right, None) => [isa::shr_r8_cl, isa::shr_r16_cl, isa::shr_r32_cl, isa::shr_r64_cl][size](c, to),
        (Shift::RightSigned, None) => [isa::sar_r8_cl, isa::sar_r16_cl, isa::sar_r32_cl, isa::sar_r64_cl][size](c, to),
        (Shift::Left, Some(by)) => {
            [isa::shl_r8_u5, isa::shl_r16_u5, isa::shl_r32_u5, isa::shl_r64_u6][size](c, to, by.into())
        }
        (Shift::Right, Some(by)) => {
            [isa::shr_r8_u5, isa::shr_r16_u5, isa::shr_r32_u5, isa::shr_r64_u6][size](c, to, by.into())
        }
        (Shift::RightSigned, Some(by)) => {
            [isa::sar_r8_u5, isa::sar_r16_u5, isa::sar_r32_u5, isa::sar_r64_u6][size](c, to, by.into())
        }
    })
}

/// Fills a register from the lower bytes of another one, with zeros or with the sign.
fn extend(c: &mut Code, to: Gpr, from: Gpr, bytes: u8, signed: bool) -> Result {
    ok(match (bytes, signed) {
        (1, false) => isa::movzx_r32_r8(c, to, from),
        (1, true) => isa::movsx_r64_r8(c, to, from),
        (2, false) => isa::movzx_r32_r16(c, to, from),
        (2, true) => isa::movsx_r64_r16(c, to, from),
        (4, false) => isa::mov_r32_r32(c, to, from),
        (4, true) => isa::movsxd_r64_r32(c, to, from),
        _ => isa::mov_r64_r64(c, to, from),
    })
}

/// Code that is written, but not yet put together.
pub struct X64<'l> {
    links: &'l dyn Links,
    /// What runs, and what rarely does.
    codes: [Code; 2],
    cold: bool,
    /// Where each label is. First come the blocks, then the way out, then all others.
    labels: Vec<u32>,
    /// Fields that wait for a label.
    jumps: Vec<(u32, u32)>,
    relocations: Vec<Relocation>,
    /// The end of the frame, which belongs to the arguments of callees.
    sent: calls::Stack,
    /// Where the two codes come from, see [`super::Code::places`].
    places: [Vec<(u32, u32)>; 2],
    /// Where the last `return` comes from. All of them share the way out.
    end: u32,
    /// The calls that may unwind.
    sites: Vec<Site>,
    /// For each block, the label of a way there from a panic, if it is a cleanup and one of them moves nothing.
    pads: Vec<u32>,
    /// The place in the frame for the exception of a cleanup, or 0.
    exception: i32,
    /// The label of the code that ends the program, if anything needs it.
    stop: Option<u32>,
}

/// A call that may unwind.
struct Site {
    start: u32,
    end: u32,
    /// The label of the code that the panic finds, and what that is for. Otherwise it goes on to the caller.
    pad: Option<(u32, Action)>,
}

/// Marks a place in the cold code.
const COLD: u32 = 1 << 31;
const UNBOUND: u32 = u32::MAX;

impl<'l> X64<'l> {
    pub fn new(links: &'l dyn Links, blocks: usize) -> X64<'l> {
        X64 {
            links,
            codes: [Code::new(&[]), Code::new(&[])],
            cold: false,
            labels: vec![UNBOUND; blocks + 1],
            jumps: Vec::new(),
            relocations: Vec::new(),
            sent: calls::Stack { bytes: 0, align: FRAME_ALIGN as u32 },
            places: Default::default(),
            end: 0,
            sites: Vec::new(),
            pads: vec![UNBOUND; blocks],
            exception: 0,
            stop: None,
        }
    }

    /// The label of the code that ends the program after a panic where none may be.
    fn stop(&mut self) -> u32 {
        if let Some(label) = self.stop {
            return label;
        }
        let label = self.label();
        *self.stop.insert(label)
    }

    /// Writes that code.
    fn write_stop(&mut self) -> Result {
        let Some(label) = self.stop else { return Ok(()) };
        let function = self.links.abort().ok_or(Skip("a panic that nobody ends"))?;
        self.cold = true;
        self.comes_from(0);
        self.bind(label);
        self.call(function)?;
        ok(isa::ud2(self.code()))
    }

    /// Whatever is written from now on, here or apart from what runs, comes from this place in the source.
    fn comes_from(&mut self, place: u32) {
        for (places, code) in self.places.iter_mut().zip(&self.codes) {
            let here = code.bytes().len() as u32;
            // Some instructions need no code.
            if places.last().is_some_and(|(at, _)| *at == here) {
                places.pop();
            }
            if places.last().is_none_or(|(_, last)| *last != place) {
                places.push((here, place));
            }
        }
    }

    fn code(&mut self) -> &mut Code {
        &mut self.codes[usize::from(self.cold)]
    }

    fn here(&self) -> u32 {
        self.codes[usize::from(self.cold)].bytes().len() as u32 | if self.cold { COLD } else { 0 }
    }

    /// The label behind the last block.
    fn way_out(blocks: usize) -> u32 {
        blocks as u32
    }

    fn label(&mut self) -> u32 {
        self.labels.push(UNBOUND);
        self.labels.len() as u32 - 1
    }

    fn bind(&mut self, label: u32) {
        self.labels[label as usize] = self.here();
    }

    fn jump(&mut self, to: u32) -> Result {
        ok(isa::jmp_rel32(self.code(), 0))?;
        let at = self.here() - 4;
        self.jumps.push((at, to));
        Ok(())
    }

    fn jump_one(&mut self, cond: Cond, to: u32) -> Result {
        ok(isa::jcc_rel32(self.code(), cond, 0))?;
        let at = self.here() - 4;
        self.jumps.push((at, to));
        Ok(())
    }

    fn jump_if(&mut self, test: Test, to: u32) -> Result {
        match test {
            Test::One(cond) => self.jump_one(cond, to),
            Test::Either(one, other) => {
                self.jump_one(one, to)?;
                self.jump_one(other, to)
            }
            Test::Both(one, other) => {
                let over = self.label();
                self.jump_one(one.negated(), over)?;
                self.jump_one(other, to)?;
                self.bind(over);
                Ok(())
            }
        }
    }

    fn call(&mut self, to: Symbol) -> Result {
        ok(isa::call_rel32(self.code(), 0))?;
        let at = self.here() - 4;
        self.relocations.push(Relocation { at, kind: RelocationKind::X64Call, to, addend: -4 });
        Ok(())
    }

    /// Writes an instruction that takes an address. If the address is that of a link, the instruction has to end with it.
    fn access(
        &mut self,
        at: Reached,
        write: impl FnOnce(&mut Code, Mem) -> std::result::Result<(), Refused>,
    ) -> Result {
        let index = match at.index {
            Some((index, 1)) => Some((gpr(index), Scale::One)),
            Some((index, 2)) => Some((gpr(index), Scale::Two)),
            Some((index, 4)) => Some((gpr(index), Scale::Four)),
            Some((index, _)) => Some((gpr(index), Scale::Eight)),
            None => None,
        };
        let base = match at.base {
            Start::Register(base) => Some(gpr(base)),
            Start::Frame => Some(Gpr::RBP),
            Start::Nothing => None,
            Start::Link(link) | Start::Table(link) => {
                if index.is_some() {
                    return Err(Skip("an address with more parts than an instruction takes"));
                }
                ok(write(self.code(), Mem::rip(0)))?;
                let (to, _) = self.links.link(Link(link));
                let is_table = matches!(at.base, Start::Table(_));
                let kind = if is_table { RelocationKind::X64Table } else { RelocationKind::X64Relative };
                let at_field = self.here() - 4;
                self.relocations.push(Relocation { at: at_field, kind, to, addend: i64::from(at.offset) - 4 });
                return Ok(());
            }
        };
        let mem = match (base, index) {
            (Some(base), None) => Mem::base(base, at.offset),
            (Some(base), Some((index, scale))) => Mem::indexed(base, index, scale, at.offset),
            (None, Some((index, scale))) => Mem::scaled(index, scale, at.offset),
            (None, None) => Mem::absolute(at.offset),
        };
        ok(write(self.code(), mem))
    }

    /// Puts everything together. The way in and the way out are known only now, when all registers are chosen.
    fn assemble(mut self, touched: Set, mut depth: u32, blocks: usize) -> Result<super::Code> {
        let saved: Vec<(Gpr, i32)> = [3, 12, 13, 14, 15]
            .into_iter()
            .filter(|register| touched & bit(*register) != 0)
            .map(|register| {
                depth = depth.next_multiple_of(8) + 8;
                (gpr(register), -(depth as i32))
            })
            .collect();
        // The stack pointer goes up again by at most this, to a multiple of what the arguments need. All three are at most
        // 1 GiB.
        let more = self.sent.align - FRAME_ALIGN as u32;
        let size = (depth + self.sent.bytes).next_multiple_of(FRAME_ALIGN as u32) + more;

        let mut code = Code::with_capacity(&[], 64 + self.codes[0].bytes().len() + self.codes[1].bytes().len());
        let c = &mut code;
        ok(isa::push_r64(c, Gpr::RBP))?;
        ok(isa::mov_r64_r64(c, Gpr::RBP, Gpr::RSP))?;
        if i64::from(size) < PAGE {
            if size != 0 {
                ok(isa::sub_r64_i32(c, Gpr::RSP, size.into()))?;
            }
        } else {
            // The guard page behind the stack only helps if each page is touched in turn.
            ok(isa::lea_r64_mem(c, SPARE, Mem::base(Gpr::RSP, -((i64::from(size) & -PAGE) as i32))))?;
            let again = c.bytes().len() as i64;
            ok(isa::sub_r64_i32(c, Gpr::RSP, PAGE))?;
            ok(isa::mov_m64_i32(c, Mem::base(Gpr::RSP, 0), 0))?;
            ok(isa::cmp_r64_r64(c, Gpr::RSP, SPARE))?;
            let back = again - (c.bytes().len() as i64 + 2);
            ok(isa::jcc_rel8(c, Cond::NE, back))?;
            ok(isa::sub_r64_i32(c, Gpr::RSP, i64::from(size) % PAGE))?;
        }
        if more != 0 {
            ok(isa::add_r64_i32(c, Gpr::RSP, more.into()))?;
            two(c, Two::And, 8, Gpr::RSP, Operand::Number(-(self.sent.align as i32)))?;
        }
        for &(register, at) in &saved {
            ok(isa::mov_m64_r64(c, Mem::base(Gpr::RBP, at), register))?;
        }
        let registers = saved.iter().fold(0, |all, (register, _)| all | 1 << register.number());
        let at = c.bytes().len() as u32;
        let kept = saved.first().map(|(_, first)| Saved { registers, below: first.unsigned_abs(), at });

        self.cold = false;
        self.comes_from(self.end);
        self.bind(Self::way_out(blocks));
        let c = &mut self.codes[0];
        for &(register, at) in &saved {
            ok(isa::mov_r64_m64(c, register, Mem::base(Gpr::RBP, at)))?;
        }
        ok(isa::mov_r64_r64(c, Gpr::RSP, Gpr::RBP))?;
        ok(isa::pop_r64(c, Gpr::RBP))?;
        ok(isa::ret(c))?;

        let hot = code.bytes().len() as u32;
        let cold = hot + self.codes[0].bytes().len() as u32;
        let mut bytes = code.into_bytes();
        for part in &self.codes {
            bytes.extend_from_slice(part.bytes());
        }
        let place = |at: u32| if at & COLD != 0 { cold + (at & !COLD) } else { hot + at };
        for &(at, label) in &self.jumps {
            let to = self.labels[label as usize];
            if to == UNBOUND {
                return Err(Skip("a jump to a block without code"));
            }
            let at = place(at);
            let distance = place(to) as i32 - (at as i32 + 4);
            bytes[at as usize..][..4].copy_from_slice(&distance.to_le_bytes());
        }
        for relocation in &mut self.relocations {
            relocation.at = place(relocation.at);
        }
        let mut places = vec![(0, 0)];
        for (start, part) in [hot, cold].into_iter().zip(&self.places) {
            places.extend(part.iter().map(|&(at, place)| (start + at, place)));
        }
        let mut calls = Vec::with_capacity(self.sites.len());
        for Site { start, end, pad } in self.sites {
            let pad = match pad.map(|(label, action)| (self.labels[label as usize], action)) {
                Some((UNBOUND, _)) => return Err(Skip("a panic that finds no code")),
                Some((at, action)) => Some((place(at), action)),
                None => None,
            };
            calls.push(Call { start: place(start), end: place(end), pad });
        }
        // The unwinder stops looking at the first one behind the place that it wants.
        calls.sort_unstable_by_key(|call| call.start);
        // No panic comes out of what lies between two calls, so one entry can be for both.
        calls.dedup_by(|next, last| {
            let is_same = next.pad == last.pad;
            if is_same {
                last.end = next.end;
            }
            is_same
        });
        Ok(super::Code { bytes, relocations: self.relocations, frame: size, saved: kept, places, calls })
    }
}

impl Target for X64<'_> {
    type Outcome = Test;

    const SAVED: Set = 0xf008;

    fn copy(&mut self, class: Class, to: Register, from: Register) -> Result {
        if to == from {
            return Ok(());
        }
        ok(match class {
            Class::General => isa::mov_r64_r64(self.code(), gpr(to), gpr(from)),
            Class::Vector => isa::movaps_x_x(self.code(), xmm(to), xmm(from)),
        })
    }

    fn load(&mut self, class: Class, bytes: u8, to: Register, from: i32) -> Result {
        let from = Mem::base(Gpr::RBP, from);
        ok(match (class, bytes) {
            (Class::General, _) => isa::mov_r64_m64(self.code(), gpr(to), from),
            (_, ..=4) => isa::movss_x_m32(self.code(), xmm(to), from),
            (_, 8) => isa::movsd_x_m64(self.code(), xmm(to), from),
            _ => isa::movups_x_m128(self.code(), xmm(to), from),
        })
    }

    fn store(&mut self, class: Class, bytes: u8, to: i32, from: Register) -> Result {
        let to = Mem::base(Gpr::RBP, to);
        ok(match (class, bytes) {
            (Class::General, _) => isa::mov_m64_r64(self.code(), to, gpr(from)),
            (_, ..=4) => isa::movss_m32_x(self.code(), to, xmm(from)),
            (_, 8) => isa::movsd_m64_x(self.code(), to, xmm(from)),
            _ => isa::movups_m128_x(self.code(), to, xmm(from)),
        })
    }

    fn number(&mut self, class: Class, to: Register, number: u64) -> Result {
        if class == Class::Vector {
            if number == 0 {
                return ok(isa::xorps_x_x(self.code(), xmm(to), xmm(to)));
            }
            self.number(Class::General, SPARE.number(), number)?;
            return ok(isa::movq_x_r64(self.code(), xmm(to), SPARE));
        }
        // `xor` would be shorter for zero, but it changes the flags.
        let signed = number as i64;
        ok(if u32::try_from(number).is_ok() {
            isa::mov_r32_u32(self.code(), gpr(to), signed)
        } else if i32::try_from(signed).is_ok() {
            isa::mov_r64_i32(self.code(), gpr(to), signed)
        } else {
            isa::movabs_r64_i64(self.code(), gpr(to), signed)
        })
    }

    fn address(&mut self, to: Register, address: Reached) -> Result {
        match address {
            Reached { base: Start::Nothing, index: None, offset } => {
                self.number(Class::General, to, i64::from(offset) as u64)
            }
            Reached { base: Start::Table(_), .. } => self.access(address, |c, at| isa::mov_r64_m64(c, gpr(to), at)),
            Reached { base: Start::Register(base), index: None, offset: 0 } => self.copy(Class::General, to, base),
            _ => self.access(address, |c, at| isa::lea_r64_mem(c, gpr(to), at)),
        }
    }

    fn outcome(&mut self, to: Register, outcome: Test) -> Result {
        let c = self.code();
        let to = gpr(to);
        match outcome {
            Test::One(cond) => ok(isa::setcc_r8(c, cond, to)),
            Test::Both(one, other) | Test::Either(one, other) => {
                ok(isa::setcc_r8(c, one, to))?;
                ok(isa::setcc_r8(c, other, SPARE))?;
                let op = if matches!(outcome, Test::Both(..)) { Two::And } else { Two::Or };
                two(c, op, 1, to, Operand::Register(SPARE))
            }
        }
    }

    fn spare(class: Class) -> Register {
        match class {
            Class::General => SPARE.number(),
            Class::Vector => SPARE_VECTOR,
        }
    }
}

type Walk64<'b, 'l> = Walk<'b, X64<'l>>;

/// Whether the code of an instruction calls something that comes back.
fn is_call(body: &Body, inst: &Inst) -> bool {
    match inst.op {
        Op::FloatRem | Op::MulAdd => true,
        Op::Copy | Op::Move | Op::Fill | Op::CompareBytes => memory::small(body, inst).is_none(),
        op => op.row().effect == Effect::Calls || wide::is_call(body, inst),
    }
}

/// Writes the code of a function.
pub fn function(body: &Body, plan: &mut Plan, links: &dyn Links, allowed: Set) -> Result<super::Code> {
    let signature = body.signature(body.signature.ok_or(Skip("a body without a signature"))?);
    if signature.variadic.is_some() {
        return Err(Skip("a definition with any number of arguments"));
    }
    if let Convention::RustCold = signature.convention {
        // Its callers count on more registers than those that are saved here.
        return Err(Skip("a definition that gives back nearly all registers"));
    }
    plan.fill(body, |link| links.link(link).1 != Distance::Here, |inst| is_call(body, inst))?;
    let mut walk = Walk64::new(body, plan, X64::new(links, body.blocks.len()), allowed)?;
    // The return address and the old frame pointer are between this frame and the arguments on the stack.
    let (places, _) = calls::places(&signature.params, |at| 16 + at as i32)?;
    walk.arrive(&places)?;
    let mut at = 0;
    while let Some(inst) = body.insts.get(at as usize) {
        let block = inst.block;
        let data = body.blocks[block.index()];
        if at != 0 {
            walk.enter(block)?;
        }
        walk.target.cold = data.cleanup;
        walk.target.bind(block.0);
        for at in data.first..data.end {
            walk.now = at;
            let inst = &body.insts[at as usize];
            walk.target.comes_from(inst.at);
            if inst.op == Op::Return {
                walk.target.end = inst.at;
            }
            walk.inst(inst, Value(at))?;
            walk.finish();
        }
        at = data.end;
    }
    walk.target.write_stop()?;
    let (touched, depth) = (walk.touched, walk.frame.depth);
    walk.target.assemble(touched, depth, body.blocks.len())
}

impl Walk64<'_, '_> {
    /// The size of an integer in bytes. Those of 128 bits have two pieces and are not meant.
    fn bytes(&self, value: u32) -> u8 {
        self.body.inst(Value(value)).ty.bytes().unwrap_or(0) as u8
    }

    fn one(&self, value: u32) -> u32 {
        self.plan.one(Value(value))
    }

    fn is_pair(&self, value: u32) -> bool {
        self.plan.of(Value(value)).len() == 2
    }

    /// The number that a piece is, as an operand of this many bytes.
    fn known(&self, piece: u32, bytes: u8) -> Option<i32> {
        let How::Number(number) = self.piece(piece).how else { return None };
        i32::try_from(match bytes {
            1 => i64::from(number as i8),
            2 => i64::from(number as i16),
            4 => i64::from(number as i32),
            _ => number as i64,
        })
        .ok()
    }

    /// A piece as the second operand.
    fn operand(&mut self, piece: u32, bytes: u8) -> Result<Operand> {
        if let Some(number) = self.known(piece, bytes) {
            return Ok(Operand::Number(number));
        }
        match self.place(piece) {
            // It is not worth a register if this is the last time.
            Some(Place::Frame(at)) if self.ends(piece) => Ok(Operand::Memory(Mem::base(Gpr::RBP, at))),
            _ => Ok(Operand::Register(gpr(self.need(piece)?))),
        }
    }

    fn inst(&mut self, inst: &Inst, at: Value) -> Result {
        let result = self.plan.of(at);
        let is_free = match inst.op.row().effect {
            Effect::Nothing | Effect::Guarded => true,
            Effect::Reads => !inst.flags.has(Flags::VOLATILE),
            _ => false,
        };
        // Nobody wants the result, or it is made where it is needed.
        if is_free && result.iter().all(|piece| self.piece(*piece).uses == 0 || self.piece(*piece).how != How::Computed)
        {
            return Ok(());
        }
        // Only these look at the outcome of a comparison themselves. What follows may change the flags.
        if !matches!(inst.op, Op::Branch | Op::Select | Op::Check | Op::Param | Op::Tuple | Op::Part) {
            self.settle()?;
        }
        let [a, b, c, d] = inst.words;
        let signed = inst.flags.has(Flags::SIGNED);
        if lanes::computes(self.body, inst) {
            return self.lanes(result, inst);
        }
        if wide::computes(self.body, inst) {
            return self.wide(result, inst);
        }
        match inst.op {
            Op::Param => Ok(()),
            // These have the pieces of their operands.
            Op::Tuple | Op::Part | Op::Number | Op::Expose | Op::FromExposed | Op::Opaque => Ok(()),
            Op::Live | Op::Dead | Op::Assume => Ok(()),

            Op::Truncate if inst.ty != Type::BOOL => Ok(()),
            Op::Truncate => {
                let to = gpr(self.renew(result[0], self.one(a))?);
                two(self.target.code(), Two::And, 4, to, Operand::Number(1))
            }
            Op::Extend => self.extend(result, a, signed),
            Op::Bits => self.bits(result, self.plan.of(Value(a))),

            // Only a slot that needs more than the alignment of the frame. The frame does not move, so this is always the
            // same address.
            Op::Slot => {
                let align = self.body.slots[a as usize].align as i32;
                let first = Mem::base(Gpr::RBP, self.slots[a as usize] + (align - FRAME_ALIGN as i32));
                let to = gpr(self.define(result[0])?);
                ok(isa::lea_r64_mem(self.target.code(), to, first))?;
                two(self.target.code(), Two::And, 8, to, Operand::Number(-align))?;
                self.add_number(to, b.into())
            }
            Op::Link => {
                let to = self.define(result[0])?;
                self.target.address(to, Reached { base: self.start(Link(a)), index: None, offset: 0 })?;
                self.add_number(gpr(to), inst.long(1))
            }
            Op::ThreadLocal => self.thread_local(result[0], Link(a)),
            Op::Offset => {
                let to = gpr(self.renew(result[0], self.one(a))?);
                self.add_number(to, inst.long(1))
            }
            Op::Index => self.index(result[0], a, b, c, d as i32),
            Op::Distance => self.arithmetic(result, a, b, Two::Sub, Two::SubBorrow, false),
            Op::MaskAddress => self.arithmetic(result, a, b, Two::And, Two::And, true),
            Op::Entry => self.load(result, a, i32::try_from(u64::from(b) * 8).map_err(|_| FAR)?),

            Op::Add => self.arithmetic(result, a, b, Two::Add, Two::AddCarry, true),
            Op::Sub => self.arithmetic(result, a, b, Two::Sub, Two::SubBorrow, false),
            Op::And => self.arithmetic(result, a, b, Two::And, Two::And, true),
            Op::Or => self.arithmetic(result, a, b, Two::Or, Two::Or, true),
            Op::Xor => self.arithmetic(result, a, b, Two::Xor, Two::Xor, true),
            Op::Mul => self.multiply(result, a, b),
            Op::Neg => {
                self.whole(a)?;
                let to = gpr(self.renew(result[0], self.one(a))?);
                ok(isa::neg_r64(self.target.code(), to))
            }
            Op::Not => {
                for (&piece, &from) in result.iter().zip(self.plan.of(Value(a))) {
                    let to = gpr(self.renew(piece, from)?);
                    let code = self.target.code();
                    // A `bool` stays 0 or 1.
                    if inst.ty == Type::BOOL {
                        two(code, Two::Xor, 4, to, Operand::Number(1))?;
                    } else {
                        ok(isa::not_r64(code, to))?;
                    }
                }
                Ok(())
            }
            Op::Shl => self.shift(result, a, b, Shift::Left),
            Op::Shr if signed => self.shift(result, a, b, Shift::RightSigned),
            Op::Shr => self.shift(result, a, b, Shift::Right),
            Op::AddOver => self.over(result, a, b, Two::Add, Two::AddCarry, inst.flags),
            Op::SubOver => self.over(result, a, b, Two::Sub, Two::SubBorrow, inst.flags),
            Op::MulOver => {
                let over = self.multiply_over(result[0], a, b, signed)?;
                self.flags = Some((result[1], over));
                Ok(())
            }
            Op::Div | Op::Rem => self.divide(result[0], a, b, signed, inst.op == Op::Rem),
            Op::AddLimited => self.limited(result[0], a, b, Two::Add, signed),
            Op::SubLimited => self.limited(result[0], a, b, Two::Sub, signed),
            Op::MulWide => self.multiply_wide(result, inst.words, signed),
            Op::MulCarryless => self.multiply_carryless(result, a, b),
            Op::Min => self.choose(result[0], a, b, if signed { Cond::G } else { Cond::A }),
            Op::Max => self.choose(result[0], a, b, if signed { Cond::L } else { Cond::B }),
            Op::RotateLeft | Op::RotateRight => self.rotate(result[0], a, b, inst.op == Op::RotateLeft),
            Op::FunnelLeft | Op::FunnelRight => self.funnel(result[0], [a, b, c], inst.op == Op::FunnelLeft),
            Op::CountOnes => self.count_ones(result[0], a),
            Op::LeadingZeros => self.leading_zeros(result[0], a),
            Op::TrailingZeros => self.trailing_zeros(result[0], a),
            Op::SwapBytes => self.swap_bytes(result[0], a),
            Op::ReverseBits => self.reverse_bits(result[0], a),

            Op::Eq | Op::Ne | Op::Lt | Op::Le => self.compare(result[0], inst),
            Op::Compare => self.order(result[0], a, b, signed),
            Op::Select => self.select(result, a, b, c),

            Op::FloatAdd | Op::FloatSub | Op::FloatMul | Op::FloatDiv => {
                self.float_arithmetic(result[0], inst.op, a, b)
            }
            Op::MulAddRelaxed => self.multiply_add(result[0], [a, b, c]),
            // No instruction that every x86-64 has does these two exactly.
            Op::MulAdd => self.library(["fmaf", "fma"], &[a, b, c], result, inst.ty),
            Op::FloatRem => self.library(["fmodf", "fmod"], &[a, b], result, inst.ty),
            Op::Sqrt => self.square_root(result[0], a),
            Op::FloatNeg | Op::FloatAbs => self.sign(result[0], inst.op, a),
            Op::CopySign => self.copy_sign(result[0], a, b),
            Op::FloatEq | Op::FloatNe | Op::FloatLt | Op::FloatLe => self.compare_floats(result[0], inst.op, a, b),
            Op::FloatMin | Op::FloatMax => self.choose_number(result[0], a, b, inst.op == Op::FloatMin),
            Op::FloatMinimum | Op::FloatMaximum => self.choose_float(result[0], a, b, inst.op == Op::FloatMinimum),
            Op::Floor => self.integral(result[0], a, To::Down),
            Op::Ceil => self.integral(result[0], a, To::Up),
            Op::Trunc => self.integral(result[0], a, To::Zero),
            Op::Round => self.integral(result[0], a, To::Near),
            Op::RoundEven => self.integral(result[0], a, To::Even),
            Op::FloatToFloat => self.resize(result[0], a),
            Op::IntToFloat => self.int_to_float(result[0], inst.ty, a, signed),
            Op::FloatToInt => self.float_to_int(result[0], inst.ty, a, signed, inst.flags.has(Flags::NO_WRAP)),

            Op::Check => {
                self.settle_unless(a, std::iter::empty())?;
                let test = self.test(a)?;
                self.check(inst, if inst.flags.has(Flags::NOT) { test } else { test.not() }, &[])
            }
            Op::CheckIndex => self.check_index(inst, a, b),
            Op::CheckAligned => self.check_aligned(inst, a, b),
            Op::CheckAdd => self.check_sum(inst, result, Two::Add, Two::AddCarry),
            Op::CheckSub => self.check_sum(inst, result, Two::Sub, Two::SubBorrow),
            Op::CheckMul => {
                let over = self.multiply_over(result[0], a, b, signed)?;
                self.check(inst, over, &[])
            }
            Op::CheckShl => self.check_shift(inst, result, Shift::Left),
            Op::CheckShr => self.check_shift(inst, result, if signed { Shift::RightSigned } else { Shift::Right }),

            Op::Load => self.load(result, a, b as i32),
            Op::Store => self.store(a, b, d as i32),
            Op::Copy | Op::Move => self.copy(inst),
            Op::Fill => self.fill_memory(inst),
            Op::CompareBytes => self.compare_memory(result, inst),
            Op::AtomicLoad => self.atomic_load(result, a, at),
            Op::AtomicStore => self.atomic_store(inst),
            Op::AtomicSwap
            | Op::AtomicAdd
            | Op::AtomicSub
            | Op::AtomicAnd
            | Op::AtomicNand
            | Op::AtomicOr
            | Op::AtomicXor
            | Op::AtomicMin
            | Op::AtomicMax => self.atomic_change(result[0], inst),
            Op::AtomicCompareSwap => self.atomic_compare_swap(result, inst),
            Op::Fence => self.fence(inst),
            Op::Pause => ok(isa::pause(self.target.code())),
            // Nobody notices whether code was fetched before.
            Op::Prefetch if b == 2 => Ok(()),
            Op::Prefetch => {
                let at = self.reach(self.one(a), 0)?;
                self.target.access(at, |c, at| match inst.words[2] {
                    0 => isa::prefetchnta_m8(c, at),
                    1 => isa::prefetcht2_m8(c, at),
                    2 => isa::prefetcht1_m8(c, at),
                    _ => isa::prefetcht0_m8(c, at),
                })
            }

            Op::Jump => {
                let (to, args) = self.edge(Edge(a));
                self.prepare(&args)?;
                let mut moves = self.way(to, &args)?;
                self.go(&mut moves)?;
                self.moves = moves;
                self.jump_unless_next(to)?;
                self.take_back();
                Ok(())
            }
            Op::Branch => self.branch(a, Edge(b), Edge(c)),
            Op::Switch => self.switch(inst),
            Op::Return => self.give_back(inst),
            Op::Call | Op::CallAddress => self.call(inst, result),
            Op::Assembly => self.assembly(inst),
            Op::Catch => self.catch(inst, result),
            Op::Resume => self.resume(),
            Op::Abort | Op::Unreachable => ok(isa::ud2(self.target.code())),
            _ => Err(Skip(inst.op.row().name)),
        }
    }

    /// For what has no code yet for two pieces.
    fn whole(&self, value: u32) -> Result {
        if self.is_pair(value) { Err(Skip("an operation on 128 bits")) } else { Ok(()) }
    }

    // ---------------------------------------------------------------- integers

    fn extend(&mut self, result: &[u32], a: u32, signed: bool) -> Result {
        let ty = self.body.inst(Value(a)).ty;
        // A `bool` is 0 or 1 in 8 bits, so its sign changes nothing.
        let (to, from) = self.follow(result[0], self.one(a))?;
        let to = gpr(to);
        extend(self.target.code(), to, gpr(from), ty.bytes().unwrap_or(0) as u8, signed)?;
        if let Some(&upper) = result.get(1)
            && self.piece(upper).uses > 0
        {
            if signed {
                let sign = gpr(self.define(upper)?);
                ok(isa::mov_r64_r64(self.target.code(), sign, to))?;
                shift(self.target.code(), Shift::RightSigned, 8, sign, Some(63))?;
            } else {
                let zero = self.define(upper)?;
                self.target.number(Class::General, zero, 0)?;
            }
        }
        Ok(())
    }

    /// From a register for integers to one for floats, or back. Values in registers of one kind have the same pieces.
    fn bits(&mut self, result: &[u32], from: &[u32]) -> Result {
        if result == from {
            return Ok(());
        }
        let (&[piece], &[from]) = (result, from) else { return Err(Skip("the bits of more than one register")) };
        let from = self.need(from)?;
        let to = self.define(piece)?;
        ok(match self.piece(piece).class {
            Class::General => isa::movq_r64_x(self.target.code(), gpr(to), xmm(from)),
            Class::Vector => isa::movq_x_r64(self.target.code(), xmm(to), gpr(from)),
        })
    }

    fn start(&self, link: Link) -> Start {
        if self.target.links.link(link).1 == Distance::Here { Start::Link(link.0) } else { Start::Table(link.0) }
    }

    fn add_number(&mut self, to: Gpr, number: i64) -> Result {
        let by = match i32::try_from(number) {
            Ok(0) => return Ok(()),
            Ok(number) => Operand::Number(number),
            Err(_) => {
                self.target.number(Class::General, SPARE.number(), number as u64)?;
                Operand::Register(SPARE)
            }
        };
        two(self.target.code(), Two::Add, 8, to, by)
    }

    /// `base + index * times + offset`, if no address in an instruction can say that.
    fn index(&mut self, result: u32, base: u32, index: u32, times: u32, offset: i32) -> Result {
        let base = self.operand(self.one(base), 8)?;
        let (to, from) = self.follow(result, self.one(index))?;
        let (to, from) = (gpr(to), gpr(from));
        let c = self.target.code();
        match i32::try_from(times) {
            Ok(times) => ok(isa::imul_r64_r64_i32(c, to, from, times.into()))?,
            Err(_) => {
                ok(isa::mov_r32_u32(c, SPARE, times.into()))?;
                ok(isa::mov_r64_r64(c, to, from))?;
                ok(isa::imul_r64_r64(c, to, SPARE))?;
            }
        }
        two(c, Two::Add, 8, to, base)?;
        self.add_number(to, offset.into())
    }

    /// Operations that work on two halves one after the other.
    fn arithmetic(&mut self, result: &[u32], a: u32, b: u32, low: Two, high: Two, turns: bool) -> Result {
        let (mut a, mut b) = (self.plan.of(Value(a)), self.plan.of(Value(b)));
        // A number, or what is needed later, is better on the right.
        if turns && a.len() == 1 && (self.known(a[0], 8).is_some() || !self.ends(a[0]) && self.ends(b[0])) {
            (a, b) = (b, a);
        }
        let bytes = if self.piece(result[0]).bytes == 8 { 8 } else { 4 };
        self.halves(result, a, b, bytes, low, high)
    }

    /// `result = a op b`, piece by piece. The flags are those of the last piece.
    fn halves(&mut self, result: &[u32], a: &[u32], b: &[u32], bytes: u8, low: Two, high: Two) -> Result {
        // Nothing may come between the halves that changes the flags, and what moves values does not.
        for (n, ((&piece, &a), &b)) in result.iter().zip(a).zip(b).enumerate() {
            let by = self.operand(b, bytes)?;
            let to = gpr(self.renew(piece, a)?);
            two(self.target.code(), if n == 0 { low } else { high }, bytes, to, by)?;
            self.unlock();
        }
        Ok(())
    }

    fn multiply(&mut self, result: &[u32], a: u32, b: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let (mut a, mut b) = (self.one(a), self.one(b));
        if self.known(a, bytes).is_some() || !self.ends(a) && self.ends(b) {
            (a, b) = (b, a);
        }
        if let Some(by) = self.known(b, bytes) {
            let (to, from) = self.follow(result[0], a)?;
            let (to, from) = (gpr(to), gpr(from));
            let c = self.target.code();
            return ok(match (bytes, i8::try_from(by)) {
                (8, Ok(by)) => isa::imul_r64_r64_i8(c, to, from, by.into()),
                (8, _) => isa::imul_r64_r64_i32(c, to, from, by.into()),
                (_, Ok(by)) => isa::imul_r32_r32_i8(c, to, from, by.into()),
                (..) => isa::imul_r32_r32_i32(c, to, from, by.into()),
            });
        }
        let by = gpr(self.need(b)?);
        let to = gpr(self.renew(result[0], a)?);
        let c = self.target.code();
        ok(if bytes == 8 { isa::imul_r64_r64(c, to, by) } else { isa::imul_r32_r32(c, to, by) })
    }

    fn shift(&mut self, result: &[u32], a: u32, b: u32, op: Shift) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let bits = u32::from(bytes) * 8;
        let (from, by) = (self.one(a), self.one(b));
        // To the left, what is lost lies above the value.
        let width = if op == Shift::Left { bytes.max(4) } else { bytes };
        if let How::Number(by) = self.piece(by).how {
            let to = gpr(self.renew(result[0], from)?);
            return shift(self.target.code(), op, width, to, Some((by as u32 % bits) as u8));
        }
        self.claim_with(RCX, by, by == from)?;
        let to = gpr(self.renew(result[0], from)?);
        if bytes < 4 {
            // The processor takes the distance modulo 32 for these as well.
            two(self.target.code(), Two::And, 4, Gpr::RCX, Operand::Number(bits as i32 - 1))?;
        }
        shift(self.target.code(), op, width, to, None)
    }

    /// The result, and whether it did not fit.
    fn over(&mut self, result: &[u32], a: u32, b: u32, low: Two, high: Two, flags: Flags) -> Result {
        let [value @ .., over] = result else { return Err(Skip("an operation without its results")) };
        let bytes = self.piece(value[0]).bytes;
        let (a, b) = (self.plan.of(Value(a)), self.plan.of(Value(b)));
        self.halves(value, a, b, bytes, low, high)?;
        self.flags = Some((*over, runs_over(flags)));
        Ok(())
    }

    fn compare(&mut self, result: u32, inst: &Inst) -> Result {
        let [a, b, ..] = inst.words;
        let signed = inst.flags.has(Flags::SIGNED);
        self.whole(a)?;
        if !self.body.inst(Value(a)).ty.as_scalar().is_some_and(|of| !of.is_float()) {
            return Err(Skip("a comparison of vectors"));
        }
        let bytes = self.bytes(a);
        let (mut a, mut b) = (self.one(a), self.one(b));
        let mut cond = match (inst.op, signed) {
            (Op::Eq, _) => Cond::E,
            (Op::Ne, _) => Cond::NE,
            (Op::Lt, true) => Cond::L,
            (Op::Lt, false) => Cond::B,
            (_, true) => Cond::LE,
            (_, false) => Cond::BE,
        };
        if self.known(a, bytes).is_some() && self.known(b, bytes).is_none() {
            (a, b) = (b, a);
            cond = match cond {
                Cond::L => Cond::G,
                Cond::B => Cond::A,
                Cond::LE => Cond::GE,
                Cond::BE => Cond::AE,
                same => same,
            };
        }
        let by = self.operand(b, bytes)?;
        let of = gpr(self.need(a)?);
        two(self.target.code(), Two::Compare, bytes, of, by)?;
        self.flags = Some((result, Test::One(cond)));
        Ok(())
    }

    /// Whether a `bool` holds, from the flags if its outcome is still there.
    fn test(&mut self, value: u32) -> Result<Test> {
        let piece = self.one(value);
        if let Some((flag, test)) = self.flags
            && flag == piece
        {
            // Whoever needs it later finds it in a register. Whether it holds is still in the flags.
            if !self.ends(piece) && matches!(test, Test::One(_)) {
                self.settle()?;
            } else if !self.ends(piece) {
                return self.test_register(piece);
            }
            self.flags = None;
            return Ok(test);
        }
        self.test_register(piece)
    }

    /// A pending outcome stays in the flags only if it is this condition, and none of the other pieces is.
    fn settle_unless(&mut self, whether: u32, mut others: impl Iterator<Item = u32>) -> Result {
        match self.flags {
            Some((flag, _)) if flag == self.one(whether) && others.all(|other| other != flag) => Ok(()),
            _ => self.settle(),
        }
    }

    fn test_register(&mut self, piece: u32) -> Result<Test> {
        let register = gpr(self.need(piece)?);
        ok(isa::test_r8_r8(self.target.code(), register, register))?;
        Ok(Test::One(Cond::NE))
    }

    fn select(&mut self, result: &[u32], whether: u32, yes: u32, no: u32) -> Result {
        let (yes, no) = (self.plan.of(Value(yes)), self.plan.of(Value(no)));
        if self.body.inst(Value(whether)).ty != Type::BOOL {
            return Err(Skip("a choice between lanes"));
        }
        let others = yes.iter().chain(no).copied();
        self.settle_unless(whether, others)?;
        // Whatever moves values leaves the flags alone, so the condition can come first.
        let test = self.test(whether)?;
        self.unlock();
        // With two conditions, either of them has to decide alone.
        let (test, yes, no) = if let Test::Both(..) = test { (test.not(), no, yes) } else { (test, yes, no) };
        for ((&piece, &yes), &no) in result.iter().zip(yes).zip(no) {
            if self.piece(piece).uses == 0 {
                continue;
            }
            let from = self.need(yes)?;
            let to = self.renew(piece, no)?;
            if self.piece(piece).class == Class::Vector {
                let over = self.target.label();
                self.target.jump_if(test.not(), over)?;
                self.target.copy(Class::Vector, to, from)?;
                self.target.bind(over);
                self.unlock();
                continue;
            }
            let conds = match test {
                Test::One(cond) => [Some(cond), None],
                Test::Either(one, other) | Test::Both(one, other) => [Some(one), Some(other)],
            };
            for cond in conds.into_iter().flatten() {
                ok(isa::cmovcc_r64_r64(self.target.code(), cond, gpr(to), gpr(from)))?;
            }
            self.unlock();
        }
        Ok(())
    }

    // ---------------------------------------------------------------- checks

    /// If a check `fails`, calls a function that does not come back, with these pieces and the place in the source. That
    /// code stands apart from what runs, and changes nothing for it.
    fn check(&mut self, inst: &Inst, fails: Test, pieces: &[u32]) -> Result {
        let label = self.target.label();
        let is_cold = std::mem::replace(&mut self.target.cold, true);
        if is_cold {
            // All of this rarely runs, so the code stands right here.
            self.target.jump_if(fails.not(), label)?;
        } else {
            self.target.cold = false;
            self.target.jump_if(fails, label)?;
            self.target.cold = true;
            self.target.bind(label);
        }
        self.dead_end(|walk| walk.fail(inst, pieces))?;
        if is_cold {
            self.target.bind(label);
        }
        self.target.cold = is_cold;
        // What comes now may claim registers.
        self.unlock();
        Ok(())
    }

    /// Calls the function for a check that has failed, and writes what its panic finds.
    fn fail(&mut self, inst: &Inst, pieces: &[u32]) -> Result {
        self.unlock();
        let (panic, place) = failure(self.body, inst).ok_or(Skip("a check without a panic"))?;
        let thrown = self.thrown(inst)?;
        let mut pieces = pieces.to_vec();
        let to_place = ARGS[pieces.len()];
        pieces.extend(place.map(|place| self.plan.one(place)));
        if let Thrown::To(edge) = thrown {
            let (to, args) = self.edge(edge);
            self.hold(&args)?;
            self.prepare(&pieces)?;
            // Only the cleanup needs anything after this.
            self.store_all(!X64::SAVED, self.body.blocks[to.index()].first)?;
        } else {
            self.prepare(&pieces)?;
        }
        self.moves.clear();
        self.moves_to(&pieces, &ARGS.map(Place::Register)[..pieces.len()])?;
        let mut moves = std::mem::take(&mut self.moves);
        self.go(&mut moves)?;
        self.moves = moves;
        if let Some(link) = panic.place {
            self.target.address(to_place, Reached { base: self.start(link), index: None, offset: 0 })?;
            self.add_number(gpr(to_place), panic.offset.into())?;
        }
        let function = self.target.links.link(panic.function).0;
        let start = self.target.here();
        self.target.call(function)?;
        // The return address has to lie in this function, for whoever looks up where the panic came from.
        ok(isa::ud2(self.target.code()))?;
        self.forget(!X64::SAVED);
        self.lands(start, thrown)
    }

    fn check_index(&mut self, inst: &Inst, index: u32, count: u32) -> Result {
        let (index, count) = (self.one(index), self.one(count));
        let (of, by, fails) = match (self.known(index, 8), self.known(count, 8)) {
            (Some(_), None) => (count, index, Cond::BE),
            _ => (index, count, Cond::AE),
        };
        let by = self.operand(by, 8)?;
        let of = gpr(self.need(of)?);
        two(self.target.code(), Two::Compare, 8, of, by)?;
        self.check(inst, Test::One(fails), &[index, count])
    }

    fn check_aligned(&mut self, inst: &Inst, address: u32, align: u32) -> Result {
        let (address, align) = (self.one(address), self.one(align));
        let mask = match self.piece(align).how {
            How::Number(align) if align.is_power_of_two() => i32::try_from(align - 1),
            _ => return Err(Skip("an alignment that is not known here")),
        };
        let mask = mask.map_err(|_| Skip("an alignment of more than 2 GiB"))?;
        let of = gpr(self.need(address)?);
        ok(isa::test_r64_i32(self.target.code(), of, mask.into()))?;
        self.check(inst, Test::One(Cond::NE), &[align, address])
    }

    fn check_sum(&mut self, inst: &Inst, result: &[u32], low: Two, high: Two) -> Result {
        let [a, b, ..] = inst.words;
        let bytes = self.piece(result[0]).bytes;
        self.halves(result, self.plan.of(Value(a)), self.plan.of(Value(b)), bytes, low, high)?;
        self.check(inst, runs_over(inst.flags), &[])
    }

    fn check_shift(&mut self, inst: &Inst, result: &[u32], op: Shift) -> Result {
        let [a, b, ..] = inst.words;
        self.whole(b)?;
        let (bytes, bits) = (self.bytes(b), 8 * i32::from(self.bytes(a)));
        // 128 in a byte looks like a number below zero.
        let bits = if bytes == 1 { i32::from(bits as i8) } else { bits };
        let by = gpr(self.need(self.one(b))?);
        two(self.target.code(), Two::Compare, bytes, by, Operand::Number(bits))?;
        // A distance below zero looks like a large one.
        self.check(inst, Test::One(Cond::AE), &[])?;
        if self.is_pair(a) { self.shift_pair(result, a, b, op) } else { self.shift(result, a, b, op) }
    }

    // ---------------------------------------------------------------- memory

    fn load(&mut self, result: &[u32], a: u32, offset: i32) -> Result {
        let mut offset = Some(offset);
        for &piece in result {
            let the = self.piece(piece);
            let at = self.reach(self.one(a), offset.ok_or(FAR)?)?;
            offset = offset.and_then(|offset| offset.checked_add(the.bytes.into()));
            let to = self.define(piece)?;
            if the.class == Class::Vector && the.bytes < 4 {
                // No instruction reads so few bytes into such a register.
                self.target.access(at, |c, at| match the.bytes {
                    1 => isa::movzx_r32_m8(c, SPARE, at),
                    _ => isa::movzx_r32_m16(c, SPARE, at),
                })?;
                ok(isa::movd_x_r32(self.target.code(), xmm(to), SPARE))?;
                self.unlock();
                continue;
            }
            self.target.access(at, |c, at| match (the.class, the.bytes) {
                (Class::General, 1) => isa::movzx_r32_m8(c, gpr(to), at),
                (Class::General, 2) => isa::movzx_r32_m16(c, gpr(to), at),
                (Class::General, 4) => isa::mov_r32_m32(c, gpr(to), at),
                (Class::General, _) => isa::mov_r64_m64(c, gpr(to), at),
                (_, 4) => isa::movss_x_m32(c, xmm(to), at),
                (_, 8) => isa::movsd_x_m64(c, xmm(to), at),
                _ => isa::movups_x_m128(c, xmm(to), at),
            })?;
            // A large vector has more pieces than there may be registers.
            self.unlock();
        }
        Ok(())
    }

    /// Whether an address is that of a link. An instruction with a number behind the distance to it would need another
    /// distance.
    fn is_link(&self, a: u32) -> bool {
        match self.piece(self.one(a)).how {
            How::Address(n) => matches!(self.plan.addresses[n as usize].base, Base::Link(_)),
            _ => false,
        }
    }

    fn store(&mut self, a: u32, value: u32, offset: i32) -> Result {
        let ty = self.body.inst(Value(value)).ty;
        let to_link = self.is_link(a);
        let pieces = self.plan.of(Value(value));
        let mut next = Some(offset);
        for &piece in pieces {
            // A number can be the lowest part of a larger one, and then it has the same piece.
            let bytes = if pieces.len() == 1 { ty.bytes().unwrap_or(0) as u8 } else { self.piece(piece).bytes };
            let offset = next.ok_or(FAR)?;
            next = offset.checked_add(bytes.into());
            let number = self.known(piece, bytes).filter(|_| !to_link && self.piece(piece).class == Class::General);
            if let Some(number) = number {
                let at = self.reach(self.one(a), offset)?;
                self.target.access(at, |c, at| match bytes {
                    1 => isa::mov_m8_i8(c, at, number.into()),
                    2 => isa::mov_m16_i16(c, at, number.into()),
                    4 => isa::mov_m32_i32(c, at, number.into()),
                    _ => isa::mov_m64_i32(c, at, number.into()),
                })?;
                self.unlock();
                continue;
            }
            // The value first: if it is an address itself, making it can take three registers.
            let mut from = self.need(piece)?;
            let at = self.reach(self.one(a), offset)?;
            if from >= 32 && bytes < 4 {
                // No instruction writes so few bytes from such a register.
                ok(isa::movd_r32_x(self.target.code(), SPARE, xmm(from)))?;
                from = SPARE.number();
            }
            self.target.access(at, |c, at| match (from < 32, bytes) {
                (true, 1) => isa::mov_m8_r8(c, at, gpr(from)),
                (true, 2) => isa::mov_m16_r16(c, at, gpr(from)),
                (true, 4) => isa::mov_m32_r32(c, at, gpr(from)),
                (true, _) => isa::mov_m64_r64(c, at, gpr(from)),
                (false, 4) => isa::movss_m32_x(c, at, xmm(from)),
                (false, 8) => isa::movsd_m64_x(c, at, xmm(from)),
                (false, _) => isa::movups_m128_x(c, at, xmm(from)),
            })?;
            self.unlock();
        }
        Ok(())
    }

    // ---------------------------------------------------------------- where a block ends

    /// The pieces that an edge hands on.
    fn edge(&self, edge: Edge) -> (Block, Vec<u32>) {
        let (to, args) = self.body.edge(edge);
        (to, args.flat_map(|value| self.plan.of(value)).copied().collect())
    }

    fn way(&mut self, to: Block, args: &[u32]) -> Result<Vec<Move>> {
        self.moves.clear();
        self.lead(to, args)?;
        Ok(std::mem::take(&mut self.moves))
    }

    /// Whether the code of this block comes right behind the instruction. In the cold code, moves for edges may stand
    /// between them.
    fn is_next(&self, block: Block) -> bool {
        !self.target.cold && self.body.blocks[block.index()].first == self.now + 1
    }

    fn jump_unless_next(&mut self, to: Block) -> Result {
        if self.is_next(to) { Ok(()) } else { self.target.jump(to.0) }
    }

    fn branch(&mut self, whether: u32, yes: Edge, no: Edge) -> Result {
        let ((to_yes, yes), (to_no, no)) = (self.edge(yes), self.edge(no));
        self.settle_unless(whether, yes.iter().chain(&no).copied())?;
        self.prepare(&yes)?;
        self.prepare(&no)?;
        let test = self.test(whether)?;
        let mut for_yes = self.way(to_yes, &yes)?;
        let mut for_no = self.way(to_no, &no)?;
        if for_yes.is_empty() && (!for_no.is_empty() || !self.is_next(to_yes)) {
            self.target.jump_if(test, to_yes.0)?;
            self.go(&mut for_no)?;
            self.jump_unless_next(to_no)?;
        } else if for_no.is_empty() {
            self.target.jump_if(test.not(), to_no.0)?;
            self.go(&mut for_yes)?;
            self.jump_unless_next(to_yes)?;
        } else {
            let aside = self.target.label();
            self.target.jump_if(test, aside)?;
            self.go(&mut for_no)?;
            self.jump_unless_next(to_no)?;
            self.aside(aside, to_yes, &mut for_yes)?;
        }
        self.take_back();
        Ok(())
    }

    /// Moves for an edge that begins at this label, away from the other code. Control does not run into them, because
    /// everything before them has been written.
    fn aside(&mut self, label: u32, to: Block, moves: &mut Vec<Move>) -> Result {
        let before = std::mem::replace(&mut self.target.cold, true);
        self.target.bind(label);
        self.go(moves)?;
        self.target.jump(to.0)?;
        self.target.cold = before;
        Ok(())
    }

    fn switch(&mut self, inst: &Inst) -> Result {
        let [a, cases, other, _] = inst.words;
        let (to_other, other) = self.edge(Edge(other));
        let cases: Vec<_> = self.body.cases(frc_sinew::Cases(cases)).map(|(is, edge)| (is, self.edge(edge))).collect();
        for (_, (_, args)) in &cases {
            self.prepare(args)?;
        }
        self.prepare(&other)?;
        let mut pieces = Vec::new();
        for &piece in self.plan.of(Value(a)) {
            pieces.push((gpr(self.need(piece)?), self.piece(piece).bytes));
        }
        let mut asides = Vec::new();
        for (is, (to, args)) in &cases {
            // Of a pair, the upper half only counts if the lower one is right.
            let next = (pieces.len() > 1).then(|| self.target.label());
            for (n, &(of, bytes)) in pieces.iter().enumerate() {
                if let (Some(next), 1..) = (next, n) {
                    self.target.jump_one(Cond::NE, next)?;
                }
                let is = is >> (64 * n);
                let is = match bytes {
                    1 => i64::from(is as i8),
                    2 => i64::from(is as i16),
                    4 => i64::from(is as i32),
                    _ => is as i64,
                };
                let by = match i32::try_from(is) {
                    Ok(is) => Operand::Number(is),
                    Err(_) => {
                        self.target.number(Class::General, SPARE.number(), is as u64)?;
                        Operand::Register(SPARE)
                    }
                };
                two(self.target.code(), Two::Compare, bytes, of, by)?;
            }
            let moves = self.way(*to, args)?;
            if moves.is_empty() {
                self.target.jump_one(Cond::E, to.0)?;
            } else {
                let aside = self.target.label();
                self.target.jump_one(Cond::E, aside)?;
                asides.push((aside, *to, moves));
            }
            if let Some(next) = next {
                self.target.bind(next);
            }
        }
        let mut moves = self.way(to_other, &other)?;
        self.go(&mut moves)?;
        self.jump_unless_next(to_other)?;
        for (label, to, mut moves) in asides {
            self.aside(label, to, &mut moves)?;
        }
        self.take_back();
        Ok(())
    }
}
