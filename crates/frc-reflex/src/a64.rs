//! AArch64 with the standard convention for procedure calls, as Linux uses it, and no CPU feature beyond version 8.0.
//!
//! The frame, from the stack pointer up: arguments for callees, the caller's `x29` and `x30`, the locals. `x29` points to
//! the saved pair, so locals have small positive distances from it, which most loads and stores can hold.

use frc_isa::a64::{self as isa, Code, Cond as Cc, Gpr, Refused, Vector};

use crate::machine::*;

pub struct A64 {
    code: Code,
    /// Where each label is, once it is bound.
    labels: Vec<u32>,
    /// Branches that wait for a label.
    jumps: Vec<(u32, Label)>,
    relocations: Vec<Relocation>,
    /// Bytes of the locals.
    depth: u64,
    /// Bytes at the stack pointer for the arguments of callees.
    outgoing: u32,
    /// Where the prologue and every epilogue are. They wait for the size of the frame.
    prologue: u32,
    epilogues: Vec<u32>,
    /// Pairs of additions that lead to an argument on the stack, and its place there.
    incoming: Vec<(u32, u32)>,
}

const UNBOUND: u32 = u32::MAX;
/// The most bytes for the arguments of callees that the saved pair can lie above.
const OUTGOING: u32 = 504;
/// A frame of this size or more touches memory in steps of this size on its way down. The guard page has 4096 bytes, and
/// nothing may have touched the caller's room for arguments.
const STEP: u32 = 4096 - 512;

/// Holds a distance that no load or store can hold.
const FAR: Gpr = Gpr::x(15);
/// For use within one operation. The linker may use these two between functions.
const SPARE: Gpr = Gpr::x(16);
const OTHER: Gpr = Gpr::x(17);
/// The same for floats. Callees may change them.
const WIDE: [Vector; 2] = [v(16), v(17)];

const fn v(number: u8) -> Vector {
    match Vector::new(number) {
        Some(register) => register,
        None => panic!("there are 32 vector registers"),
    }
}

fn ok(done: std::result::Result<(), Refused>) -> Result {
    done.map_err(|_| Skip("an operand that no instruction takes"))
}

fn cc(cond: Cond) -> Cc {
    match cond {
        Cond::Eq => Cc::EQ,
        Cond::Ne => Cc::NE,
        Cond::Lt => Cc::LT,
        Cond::Le => Cc::LE,
        Cond::Gt => Cc::GT,
        Cond::Ge => Cc::GE,
        Cond::Below => Cc::LO,
        Cond::BelowEq => Cc::LS,
        Cond::Above => Cc::HI,
        Cond::AboveEq => Cc::HS,
        Cond::Overflow => Cc::VS,
    }
}

const NO_WIDTH: Skip = Skip("an operation of an unusual width");
const NO_ATOMIC: Skip = Skip("an atomic operation on 128 bits");
const NO_FLOAT: Skip = Skip("a float of 16 or 128 bits");

/// How a load or store reaches its address.
enum Reach {
    /// The distance is a multiple of the size.
    Scaled(Gpr, i64),
    Near(Gpr, i64),
    /// The distance is in [`FAR`].
    Far(Gpr),
}

/// One load or store in the form that reaches the address.
macro_rules! access {
    ($self:ident, $at:expr, $bytes:expr, $register:expr, $scaled:ident, $near:ident, $far:ident) => {
        match $self.reach($at, $bytes)? {
            Reach::Scaled(base, offset) => isa::$scaled(&mut $self.code, $register, base, offset),
            Reach::Near(base, offset) => isa::$near(&mut $self.code, $register, base, offset),
            Reach::Far(base) => isa::$far(&mut $self.code, $register, base, FAR),
        }
    };
}

impl Default for A64 {
    fn default() -> Self {
        A64 {
            code: Code::with_capacity(&[], 1 << 16),
            labels: Vec::new(),
            jumps: Vec::new(),
            relocations: Vec::new(),
            depth: 0,
            outgoing: 0,
            prologue: 0,
            epilogues: Vec::new(),
            incoming: Vec::new(),
        }
    }
}

impl A64 {
    fn here(&self) -> u32 {
        self.code.bytes().len() as u32
    }

    /// The last instruction has a field for the linker.
    fn relocate(&mut self, kind: RelocationKind, to: Symbol, addend: i64) {
        self.relocations.push(Relocation { at: self.here() - 4, kind, to, addend });
    }

    /// Fills a field that was written as zero.
    fn patch(&mut self, at: u32, field: u32) {
        let bytes = &mut self.code.bytes_mut()[at as usize..][..4];
        for (byte, more) in bytes.iter_mut().zip(field.to_le_bytes()) {
            *byte |= more;
        }
    }

    /// Fills the two fields of 12 bits in a pair of additions or subtractions.
    fn patch_pair(&mut self, at: u32, value: u32) {
        self.patch(at, (value & 0xfff) << 10);
        self.patch(at + 4, (value >> 12) << 10);
    }

    /// Points a branch to a place in this function.
    fn aim(&mut self, at: u32, target: u32) -> Result {
        let distance = (i64::from(target) - i64::from(at)) / 4;
        let word = self.code.bytes()[at as usize + 3];
        // `b` has 26 bits for the distance, all others have 19.
        if word & 0xfc == 0x14 {
            self.patch(at, distance as u32 & 0x03ff_ffff);
        } else if (-(1 << 18)..1 << 18).contains(&distance) {
            self.patch(at, (distance as u32 & 0x7_ffff) << 5);
        } else {
            return Err(Skip("a function of more than 1 MiB"));
        }
        Ok(())
    }

    fn reach(&mut self, at: Mem<Gpr>, bytes: u8) -> Result<Reach> {
        let offset = i64::from(at.offset);
        let unit = i64::from(bytes);
        if offset >= 0 && offset % unit == 0 && offset / unit < 4096 {
            return Ok(Reach::Scaled(at.base, offset));
        }
        if (-256..256).contains(&offset) {
            return Ok(Reach::Near(at.base, offset));
        }
        self.constant(FAR, offset as u64)?;
        Ok(Reach::Far(at.base))
    }

    /// Loads or stores between places without the second operand's registers. Copies at most 128 bytes with moves that
    /// may overlap each other.
    fn copy_small(&mut self, to: Mem<Gpr>, from: Mem<Gpr>, size: u64) -> Result {
        let step = match size {
            0 => return Ok(()),
            1 => 1,
            2..=3 => 2,
            4..=7 => 4,
            8..=15 => 8,
            _ => 16,
        };
        let through = Self::A.ints[0];
        let mut at = 0;
        loop {
            let (from, to) = (from.plus(at as i64)?, to.plus(at as i64)?);
            if step == 16 {
                self.load_float(WIDE[0], from, 16)?;
                self.store_float(to, WIDE[0], 16)?;
            } else {
                self.load(through, from, step as u8, false)?;
                self.store(to, through, step as u8)?;
            }
            if at + step == size {
                return Ok(());
            }
            at = (at + step).min(size - step);
        }
    }

    /// One move of a loop, from `SPARE` to `OTHER`, that counts in the first register.
    fn copy_step(&mut self, step: u64) -> Result {
        let [index, through] = Self::A.ints;
        let c = &mut self.code;
        match step {
            1 => {
                ok(isa::ldrb_w_xsp_x(c, through, SPARE, index))?;
                ok(isa::strb_w_xsp_x(c, through, OTHER, index))
            }
            2 => {
                ok(isa::ldrh_w_xsp_x(c, through, SPARE, index))?;
                ok(isa::strh_w_xsp_x(c, through, OTHER, index))
            }
            4 => {
                ok(isa::ldr_w_xsp_x(c, through, SPARE, index))?;
                ok(isa::str_w_xsp_x(c, through, OTHER, index))
            }
            8 => {
                ok(isa::ldr_x_xsp_x(c, through, SPARE, index))?;
                ok(isa::str_x_xsp_x(c, through, OTHER, index))
            }
            _ => {
                ok(isa::ldr_q_xsp_x(c, WIDE[0], SPARE, index))?;
                ok(isa::str_q_xsp_x(c, WIDE[0], OTHER, index))
            }
        }
    }

    /// Jumps back to `again` if the last comparison found a difference.
    fn again(&mut self, again: u32) -> Result {
        let at = self.here();
        ok(isa::b_cc_rel19x4(&mut self.code, Cc::NE, 0))?;
        self.aim(at, again)
    }

    /// Loads with the promise that nothing after it happens before it, and asks the CPU to watch the address.
    fn load_exclusive(&mut self, to: Gpr, at: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            1 => isa::ldaxrb_w_xsp(c, to, at),
            2 => isa::ldaxrh_w_xsp(c, to, at),
            4 => isa::ldaxr_w_xsp(c, to, at),
            8 => isa::ldaxr_x_xsp(c, to, at),
            _ => return Err(NO_ATOMIC),
        })
    }

    /// Stores unless something else wrote there since the load. `failed` tells, and then all starts again.
    fn store_exclusive(&mut self, failed: Gpr, at: Gpr, from: Gpr, bytes: u8, again: u32) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            1 => isa::stlxrb_w_w_xsp(c, failed, from, at),
            2 => isa::stlxrh_w_w_xsp(c, failed, from, at),
            4 => isa::stlxr_w_w_xsp(c, failed, from, at),
            8 => isa::stlxr_w_x_xsp(c, failed, from, at),
            _ => return Err(NO_ATOMIC),
        })?;
        let at = self.here();
        ok(isa::cbnz_w_rel19x4(&mut self.code, failed, 0))?;
        self.aim(at, again)
    }

    /// Whether a narrow result in a register of 32 bits fits its type: compares it with its low bytes, extended.
    fn fits(&mut self, value: Gpr, bytes: u8, signed: bool) -> Result<Cond> {
        let c = &mut self.code;
        ok(match (bytes, signed) {
            (1, false) => isa::uxtb_w_w(c, SPARE, value),
            (1, true) => isa::sxtb_w_w(c, SPARE, value),
            (2, false) => isa::uxth_w_w(c, SPARE, value),
            (2, true) => isa::sxth_w_w(c, SPARE, value),
            _ => return Err(NO_WIDTH),
        })?;
        ok(isa::subs_w_w_w(c, Gpr::ZR, SPARE, value))?;
        Ok(Cond::Ne)
    }
}

impl Machine for A64 {
    type Reg = Gpr;
    type Float = Vector;

    const FRAME: Gpr = Gpr::FP;
    const A: Set<Gpr, Vector> = Set { ints: [Gpr::x(0), Gpr::x(1)], floats: [v(0), v(1)] };
    const B: Set<Gpr, Vector> = Set { ints: [Gpr::x(2), Gpr::x(3)], floats: [v(1), v(2)] };
    const FROM: [Gpr; 2] = [Gpr::x(9), Gpr::x(10)];
    const TO: [Gpr; 2] = [Gpr::x(11), Gpr::x(12)];
    const ARGS: &'static [Gpr] =
        &[Gpr::x(0), Gpr::x(1), Gpr::x(2), Gpr::x(3), Gpr::x(4), Gpr::x(5), Gpr::x(6), Gpr::x(7)];
    const FLOAT_ARGS: &'static [Vector] = &[v(0), v(1), v(2), v(3), v(4), v(5), v(6), v(7)];
    const RESULTS: &'static [Gpr] = &[Gpr::x(0), Gpr::x(1)];
    const FLOAT_RESULTS: &'static [Vector] = &[v(0), v(1), v(2), v(3)];
    const RESULT_ADDRESS: Option<Gpr> = Some(Gpr::x(8));
    /// Four of them are an instruction that is never valid.
    const FILLER: u8 = 0;

    // ------------------------------------------------ a function

    fn start(&mut self, blocks: usize) {
        self.code.clear();
        self.labels.clear();
        self.labels.resize(blocks, UNBOUND);
        self.jumps.clear();
        self.relocations.clear();
        self.epilogues.clear();
        self.incoming.clear();
        (self.depth, self.outgoing, self.prologue) = (0, 0, 0);
    }

    fn slot(&mut self, size: u64, align: u64) -> Result<Mem<Gpr>> {
        if align > 16 {
            return Err(Skip("a local aligned to more than 16 bytes"));
        }
        let start = self.depth.next_multiple_of(align.max(1));
        self.depth = start.checked_add(size).ok_or(NO_WIDTH)?;
        if self.depth > 1 << 23 {
            return Err(Skip("a frame of more than 8 MiB"));
        }
        Ok(Mem { base: Gpr::FP, offset: 16 + start as i32 })
    }

    fn prologue(&mut self) -> Result {
        self.prologue = self.here();
        let c = &mut self.code;
        ok(isa::sub_xsp_xsp_u12(c, Gpr::SP, Gpr::SP, 0))?;
        ok(isa::sub_xsp_xsp_u12_lsl_12(c, Gpr::SP, Gpr::SP, 0))?;
        ok(isa::stp_x_x_xsp_s7x8(c, Gpr::FP, Gpr::LR, Gpr::SP, 0))?;
        ok(isa::add_xsp_xsp_u12(c, Gpr::FP, Gpr::SP, 0))
    }

    fn incoming(&mut self, offset: u32) -> Result<Mem<Gpr>> {
        let to = Self::TO[0];
        self.incoming.push((self.here(), offset));
        let c = &mut self.code;
        ok(isa::add_xsp_xsp_u12(c, to, Gpr::FP, 0))?;
        ok(isa::add_xsp_xsp_u12_lsl_12(c, to, to, 0))?;
        Ok(Mem { base: to, offset: 0 })
    }

    fn outgoing(&mut self, offset: u32, bytes: u32) -> Mem<Gpr> {
        self.outgoing = self.outgoing.max(offset + bytes);
        Mem { base: Gpr::SP, offset: offset as i32 }
    }

    fn epilogue(&mut self) -> Result {
        self.epilogues.push(self.here());
        let c = &mut self.code;
        ok(isa::ldp_x_x_xsp_s7x8(c, Gpr::FP, Gpr::LR, Gpr::SP, 0))?;
        ok(isa::add_xsp_xsp_u12(c, Gpr::SP, Gpr::SP, 0))?;
        ok(isa::add_xsp_xsp_u12_lsl_12(c, Gpr::SP, Gpr::SP, 0))?;
        ok(isa::ret_x30(c))
    }

    fn finish(&mut self) -> Result {
        let outgoing = self.outgoing.next_multiple_of(16);
        if outgoing > OUTGOING {
            return Err(Skip("a call with more than 504 bytes on the stack"));
        }
        let above = self.above();
        let size = outgoing + above;
        let start = self.prologue;
        if size < STEP {
            self.patch_pair(start, size);
        } else {
            // The guard page only works if every page is touched in turn. That does not fit into the prologue.
            let probe = self.here();
            self.constant(SPARE, u64::from(size / STEP))?;
            let again = self.here();
            let c = &mut self.code;
            ok(isa::sub_xsp_xsp_u12(c, Gpr::SP, Gpr::SP, STEP.into()))?;
            ok(isa::str_x_xsp_u12x8(c, Gpr::ZR, Gpr::SP, 0))?;
            ok(isa::subs_x_xsp_u12(c, SPARE, SPARE, 1))?;
            self.again(again)?;
            ok(isa::sub_xsp_xsp_u12(&mut self.code, Gpr::SP, Gpr::SP, i64::from(size % STEP)))?;
            let back = self.here();
            ok(isa::b_rel26x4(&mut self.code, 0))?;
            self.aim(back, start + 8)?;
            // The first subtraction becomes a jump, and the second one is never reached.
            let jump = 0x1400_0000 | ((probe - start) / 4);
            self.code.bytes_mut()[start as usize..][..4].copy_from_slice(&jump.to_le_bytes());
        }
        self.patch(start + 8, (outgoing / 8) << 15);
        self.patch(start + 12, outgoing << 10);
        for index in 0..self.epilogues.len() {
            let at = self.epilogues[index];
            self.patch(at, (outgoing / 8) << 15);
            self.patch_pair(at + 4, size);
        }
        for index in 0..self.incoming.len() {
            let (at, offset) = self.incoming[index];
            self.patch_pair(at, above + offset);
        }
        for index in 0..self.jumps.len() {
            let (at, Label(label)) = self.jumps[index];
            let target = self.labels[label as usize];
            if target == UNBOUND {
                return Err(Skip("a jump to a block without code"));
            }
            self.aim(at, target)?;
        }
        Ok(())
    }

    fn code(&self) -> &[u8] {
        self.code.bytes()
    }

    fn above(&self) -> u32 {
        16 + self.depth.next_multiple_of(16) as u32
    }

    fn relocations(&self) -> &[Relocation] {
        &self.relocations
    }

    // ------------------------------------------------ integers

    fn load(&mut self, to: Gpr, at: Mem<Gpr>, bytes: u8, signed: bool) -> Result {
        ok(match (bytes, signed) {
            (1, false) => access!(self, at, 1, to, ldrb_w_xsp_u12, ldurb_w_xsp_s9, ldrb_w_xsp_x),
            (1, true) => access!(self, at, 1, to, ldrsb_x_xsp_u12, ldursb_x_xsp_s9, ldrsb_x_xsp_x),
            (2, false) => access!(self, at, 2, to, ldrh_w_xsp_u12x2, ldurh_w_xsp_s9, ldrh_w_xsp_x),
            (2, true) => access!(self, at, 2, to, ldrsh_x_xsp_u12x2, ldursh_x_xsp_s9, ldrsh_x_xsp_x),
            (4, false) => access!(self, at, 4, to, ldr_w_xsp_u12x4, ldur_w_xsp_s9, ldr_w_xsp_x),
            (4, true) => access!(self, at, 4, to, ldrsw_x_xsp_u12x4, ldursw_x_xsp_s9, ldrsw_x_xsp_x),
            (8, _) => access!(self, at, 8, to, ldr_x_xsp_u12x8, ldur_x_xsp_s9, ldr_x_xsp_x),
            _ => return Err(NO_WIDTH),
        })
    }

    fn store(&mut self, at: Mem<Gpr>, from: Gpr, bytes: u8) -> Result {
        ok(match bytes {
            1 => access!(self, at, 1, from, strb_w_xsp_u12, sturb_w_xsp_s9, strb_w_xsp_x),
            2 => access!(self, at, 2, from, strh_w_xsp_u12x2, sturh_w_xsp_s9, strh_w_xsp_x),
            4 => access!(self, at, 4, from, str_w_xsp_u12x4, stur_w_xsp_s9, str_w_xsp_x),
            8 => access!(self, at, 8, from, str_x_xsp_u12x8, stur_x_xsp_s9, str_x_xsp_x),
            _ => return Err(NO_WIDTH),
        })
    }

    fn store_constant(&mut self, at: Mem<Gpr>, value: u64, bytes: u8) -> Result {
        let value = if bytes < 8 { value & ((1 << (8 * bytes)) - 1) } else { value };
        if value == 0 {
            return self.store(at, Gpr::ZR, bytes);
        }
        self.constant(SPARE, value)?;
        self.store(at, SPARE, bytes)
    }

    fn constant(&mut self, to: Gpr, value: u64) -> Result {
        let pieces = |value: u64| (0..4).map(move |at| (16 * at, value >> (16 * at) & 0xffff));
        let c = &mut self.code;
        let zeros = pieces(value).filter(|(_, piece)| *piece == 0).count();
        let ones = pieces(!value).filter(|(_, piece)| *piece == 0).count();
        if zeros.max(ones) < 3 && isa::is_logical_immediate(value, 64) {
            return ok(isa::orr_xsp_x_log64(c, to, Gpr::ZR, value as i64));
        }
        // The first instruction fills the register with zeros or ones, the others change one piece each.
        let filled = if ones > zeros { !value } else { value };
        let mut rest = pieces(filled).filter(|(_, piece)| *piece != 0);
        let (shift, piece) = rest.next().unwrap_or((0, 0));
        if ones > zeros {
            ok(isa::movn_x_u16_lsl_u2x16(c, to, piece as i64, shift))?;
        } else {
            ok(isa::movz_x_u16_lsl_u2x16(c, to, piece as i64, shift))?;
        }
        for (shift, _) in rest {
            ok(isa::movk_x_u16_lsl_u2x16(c, to, (value >> shift & 0xffff) as i64, shift))?;
        }
        Ok(())
    }

    fn copy(&mut self, to: Gpr, from: Gpr) -> Result {
        if to == from {
            Ok(())
        } else if from == Gpr::SP {
            ok(isa::add_xsp_xsp_u12(&mut self.code, to, from, 0))
        } else {
            ok(isa::orr_x_x_x(&mut self.code, to, Gpr::ZR, from))
        }
    }

    fn extend(&mut self, register: Gpr, bytes: u8, signed: bool) -> Result {
        let c = &mut self.code;
        ok(match (bytes, signed) {
            (1, false) => isa::uxtb_w_w(c, register, register),
            (1, true) => isa::sxtb_x_w(c, register, register),
            (2, false) => isa::uxth_w_w(c, register, register),
            (2, true) => isa::sxth_x_w(c, register, register),
            (4, false) => isa::orr_w_w_w(c, register, Gpr::ZR, register),
            (4, true) => isa::sxtw_x_w(c, register, register),
            _ => Ok(()),
        })
    }

    fn address(&mut self, to: Gpr, at: Mem<Gpr>) -> Result {
        let (base, offset) = (at.base, i64::from(at.offset));
        let c = &mut self.code;
        match offset {
            0 => self.copy(to, base),
            1..4096 => ok(isa::add_xsp_xsp_u12(c, to, base, offset)),
            -4095..0 => ok(isa::sub_xsp_xsp_u12(c, to, base, -offset)),
            4096..0x100_0000 => {
                ok(isa::add_xsp_xsp_u12_lsl_12(c, to, base, offset >> 12))?;
                if offset & 0xfff == 0 { Ok(()) } else { ok(isa::add_xsp_xsp_u12(c, to, to, offset & 0xfff)) }
            }
            _ => {
                self.constant(FAR, offset as u64)?;
                ok(isa::add_xsp_xsp_x_uxtx(&mut self.code, to, base, FAR))
            }
        }
    }

    fn scaled(&mut self, to: Gpr, base: Gpr, index: Gpr, scale: u64, offset: i64) -> Result {
        let offset = i32::try_from(offset).map_err(|_| Skip("an offset beyond 2 GiB"))?;
        if scale == 0 {
            return self.address(to, Mem { base, offset });
        }
        if scale.is_power_of_two() {
            ok(isa::add_x_x_x_lsl_u6(&mut self.code, to, base, index, scale.trailing_zeros().into()))?;
        } else {
            self.constant(SPARE, scale)?;
            ok(isa::madd_x_x_x_x(&mut self.code, to, index, SPARE, base))?;
        }
        self.address(to, Mem { base: to, offset })
    }

    fn symbol(&mut self, to: Gpr, symbol: Symbol, addend: i64, distance: Distance) -> Result {
        ok(isa::adrp_x_page21(&mut self.code, to, 0))?;
        match distance {
            Distance::Here => {
                self.relocate(RelocationKind::A64Page, symbol, addend);
                ok(isa::add_xsp_xsp_u12(&mut self.code, to, to, 0))?;
                self.relocate(RelocationKind::A64PageOffset, symbol, addend);
                Ok(())
            }
            Distance::Elsewhere | Distance::Loaded => {
                self.relocate(RelocationKind::A64TablePage, symbol, 0);
                ok(isa::ldr_x_xsp_u12x8(&mut self.code, to, to, 0))?;
                self.relocate(RelocationKind::A64TablePageOffset, symbol, 0);
                self.address(to, Mem { base: to, offset: 0 }.plus(addend)?)
            }
        }
    }

    fn thread_local(&mut self, to: Gpr, symbol: Symbol, distance: Distance) -> Result {
        match distance {
            Distance::Here => {
                ok(isa::mrs_x_tpidr_el0(&mut self.code, to))?;
                ok(isa::add_xsp_xsp_u12_lsl_12(&mut self.code, to, to, 0))?;
                self.relocate(RelocationKind::A64ThreadLocalHigh, symbol, 0);
                ok(isa::add_xsp_xsp_u12(&mut self.code, to, to, 0))?;
                self.relocate(RelocationKind::A64ThreadLocalLow, symbol, 0);
                Ok(())
            }
            Distance::Elsewhere => {
                ok(isa::adrp_x_page21(&mut self.code, SPARE, 0))?;
                self.relocate(RelocationKind::A64ThreadLocalTablePage, symbol, 0);
                ok(isa::ldr_x_xsp_u12x8(&mut self.code, SPARE, SPARE, 0))?;
                self.relocate(RelocationKind::A64ThreadLocalTableOffset, symbol, 0);
                ok(isa::mrs_x_tpidr_el0(&mut self.code, to))?;
                ok(isa::add_x_x_x(&mut self.code, to, to, SPARE))
            }
            Distance::Loaded => {
                // The linker knows exactly these four instructions. The function leaves all other registers alone.
                let [result, finder] = [Gpr::x(0), Gpr::x(1)];
                ok(isa::adrp_x_page21(&mut self.code, result, 0))?;
                self.relocate(RelocationKind::A64ThreadLocalFinderPage, symbol, 0);
                ok(isa::ldr_x_xsp_u12x8(&mut self.code, finder, result, 0))?;
                self.relocate(RelocationKind::A64ThreadLocalFinderLoad, symbol, 0);
                ok(isa::add_xsp_xsp_u12(&mut self.code, result, result, 0))?;
                self.relocate(RelocationKind::A64ThreadLocalFinderAdd, symbol, 0);
                ok(isa::blr_x(&mut self.code, finder))?;
                self.relocate(RelocationKind::A64ThreadLocalFind, symbol, 0);
                ok(isa::mrs_x_tpidr_el0(&mut self.code, finder))?;
                ok(isa::add_x_x_x(&mut self.code, to, result, finder))
            }
        }
    }

    fn binary(&mut self, op: Op, to: Gpr, by: Gpr, bytes: u8, signed: bool) -> Result {
        let c = &mut self.code;
        ok(match (op, bytes == 8) {
            (Op::Add, false) => isa::add_w_w_w(c, to, to, by),
            (Op::Add, true) => isa::add_x_x_x(c, to, to, by),
            (Op::Sub, false) => isa::sub_w_w_w(c, to, to, by),
            (Op::Sub, true) => isa::sub_x_x_x(c, to, to, by),
            (Op::Mul, false) => isa::madd_w_w_w_w(c, to, to, by, Gpr::ZR),
            (Op::Mul, true) => isa::madd_x_x_x_x(c, to, to, by, Gpr::ZR),
            (Op::And, false) => isa::and_w_w_w(c, to, to, by),
            (Op::And, true) => isa::and_x_x_x(c, to, to, by),
            (Op::Or, false) => isa::orr_w_w_w(c, to, to, by),
            (Op::Or, true) => isa::orr_x_x_x(c, to, to, by),
            (Op::Xor, false) => isa::eor_w_w_w(c, to, to, by),
            (Op::Xor, true) => isa::eor_x_x_x(c, to, to, by),
            (Op::Shl, false) => isa::lsl_w_w_w(c, to, to, by),
            (Op::Shl, true) => isa::lsl_x_x_x(c, to, to, by),
            (Op::Shr, false) if signed => isa::asr_w_w_w(c, to, to, by),
            (Op::Shr, true) if signed => isa::asr_x_x_x(c, to, to, by),
            (Op::Shr, false) => isa::lsr_w_w_w(c, to, to, by),
            (Op::Shr, true) => isa::lsr_x_x_x(c, to, to, by),
            (Op::Div, false) if signed => isa::sdiv_w_w_w(c, to, to, by),
            (Op::Div, true) if signed => isa::sdiv_x_x_x(c, to, to, by),
            (Op::Div, false) => isa::udiv_w_w_w(c, to, to, by),
            (Op::Div, true) => isa::udiv_x_x_x(c, to, to, by),
            (Op::Rem, wide) => {
                ok(match (wide, signed) {
                    (false, true) => isa::sdiv_w_w_w(c, SPARE, to, by),
                    (true, true) => isa::sdiv_x_x_x(c, SPARE, to, by),
                    (false, false) => isa::udiv_w_w_w(c, SPARE, to, by),
                    (true, false) => isa::udiv_x_x_x(c, SPARE, to, by),
                })?;
                if wide { isa::msub_x_x_x_x(c, to, SPARE, by, to) } else { isa::msub_w_w_w_w(c, to, SPARE, by, to) }
            }
        })
    }

    fn binary_constant(&mut self, op: Op, to: Gpr, by: u64, bytes: u8, signed: bool) -> Result {
        let wide = bytes == 8;
        // What is above a narrow integer means nothing.
        let value = if wide { by as i64 } else { (by as i32).into() };
        let bits = if wide { by } else { by & 0xffff_ffff };
        let c = &mut self.code;
        let done = match (op, wide) {
            (Op::Shl | Op::Shr, _) if by == 0 => Ok(()),
            (Op::Shl, false) => isa::lsl_w_w_lsl32(c, to, to, by as i64),
            (Op::Shl, true) => isa::lsl_x_x_lsl64(c, to, to, by as i64),
            (Op::Shr, false) if signed => isa::asr_w_w_u5(c, to, to, by as i64),
            (Op::Shr, true) if signed => isa::asr_x_x_u6(c, to, to, by as i64),
            (Op::Shr, false) => isa::lsr_w_w_u5(c, to, to, by as i64),
            (Op::Shr, true) => isa::lsr_x_x_u6(c, to, to, by as i64),
            (Op::Add | Op::Sub, _) if (-4095..4096).contains(&value) => match ((op == Op::Add) == (value >= 0), wide) {
                (true, false) => isa::add_wsp_wsp_u12(c, to, to, value.abs()),
                (true, true) => isa::add_xsp_xsp_u12(c, to, to, value.abs()),
                (false, false) => isa::sub_wsp_wsp_u12(c, to, to, value.abs()),
                (false, true) => isa::sub_xsp_xsp_u12(c, to, to, value.abs()),
            },
            (Op::And | Op::Or | Op::Xor, _) if isa::is_logical_immediate(bits, if wide { 64 } else { 32 }) => {
                match (op, wide) {
                    (Op::And, false) => isa::and_wsp_w_log32(c, to, to, bits as i64),
                    (Op::And, true) => isa::and_xsp_x_log64(c, to, to, bits as i64),
                    (Op::Or, false) => isa::orr_wsp_w_log32(c, to, to, bits as i64),
                    (Op::Or, true) => isa::orr_xsp_x_log64(c, to, to, bits as i64),
                    (_, false) => isa::eor_wsp_w_log32(c, to, to, bits as i64),
                    (_, true) => isa::eor_xsp_x_log64(c, to, to, bits as i64),
                }
            }
            (Op::Div | Op::Rem, _) => return Err(Skip("a division by a constant")),
            _ => {
                self.constant(SPARE, bits)?;
                return self.binary(op, to, SPARE, bytes, signed);
            }
        };
        ok(done)
    }

    fn checked(&mut self, op: Op, to: Gpr, by: Gpr, bytes: u8, signed: bool) -> Result<Cond> {
        let c = &mut self.code;
        match (op, bytes) {
            (Op::Add | Op::Sub | Op::Mul, 1 | 2) => {
                // Both operands fill their registers, so 32 bits have room for the exact result.
                self.binary(op, to, by, 4, signed)?;
                return self.fits(to, bytes, signed);
            }
            (Op::Add, 4) => ok(isa::adds_w_w_w(c, to, to, by))?,
            (Op::Add, 8) => ok(isa::adds_x_x_x(c, to, to, by))?,
            (Op::Sub, 4) => ok(isa::subs_w_w_w(c, to, to, by))?,
            (Op::Sub, 8) => ok(isa::subs_x_x_x(c, to, to, by))?,
            (Op::Mul, 4) if signed => {
                ok(isa::smaddl_x_w_w_x(c, to, to, by, Gpr::ZR))?;
                ok(isa::sxtw_x_w(c, SPARE, to))?;
                ok(isa::subs_x_x_x(c, Gpr::ZR, SPARE, to))?;
            }
            (Op::Mul, 4) => {
                ok(isa::umaddl_x_w_w_x(c, to, to, by, Gpr::ZR))?;
                ok(isa::orr_w_w_w(c, SPARE, Gpr::ZR, to))?;
                ok(isa::subs_x_x_x(c, Gpr::ZR, SPARE, to))?;
            }
            (Op::Mul, 8) if signed => {
                ok(isa::smulh_x_x_x(c, SPARE, to, by))?;
                ok(isa::madd_x_x_x_x(c, to, to, by, Gpr::ZR))?;
                ok(isa::asr_x_x_u6(c, OTHER, to, 63))?;
                ok(isa::subs_x_x_x(c, Gpr::ZR, SPARE, OTHER))?;
            }
            (Op::Mul, 8) => {
                ok(isa::umulh_x_x_x(c, SPARE, to, by))?;
                ok(isa::madd_x_x_x_x(c, to, to, by, Gpr::ZR))?;
                ok(isa::subs_x_xsp_u12(c, Gpr::ZR, SPARE, 0))?;
            }
            _ => return Err(NO_WIDTH),
        }
        Ok(match op {
            Op::Mul => Cond::Ne,
            _ if signed => Cond::Overflow,
            // The carry is set if a sum is too large, and clear if a difference is below zero.
            Op::Add => Cond::AboveEq,
            _ => Cond::Below,
        })
    }

    fn negate(&mut self, to: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 8 { isa::sub_x_x_x(c, to, Gpr::ZR, to) } else { isa::sub_w_w_w(c, to, Gpr::ZR, to) })
    }

    fn invert(&mut self, to: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 8 { isa::orn_x_x_x(c, to, Gpr::ZR, to) } else { isa::orn_w_w_w(c, to, Gpr::ZR, to) })
    }

    fn compare(&mut self, a: Gpr, b: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 8 { isa::subs_x_x_x(c, Gpr::ZR, a, b) } else { isa::subs_w_w_w(c, Gpr::ZR, a, b) })
    }

    fn compare_constant(&mut self, a: Gpr, b: u64, bytes: u8) -> Result {
        let wide = bytes == 8;
        let value = if wide { b as i64 } else { (b as i32).into() };
        let c = &mut self.code;
        ok(match (value, wide) {
            (0..4096, false) => isa::subs_w_wsp_u12(c, Gpr::ZR, a, value),
            (0..4096, true) => isa::subs_x_xsp_u12(c, Gpr::ZR, a, value),
            // Adding the opposite sets the same flags.
            (-4095..0, false) => isa::adds_w_wsp_u12(c, Gpr::ZR, a, -value),
            (-4095..0, true) => isa::adds_x_xsp_u12(c, Gpr::ZR, a, -value),
            _ => {
                self.constant(SPARE, if wide { b } else { b & 0xffff_ffff })?;
                return self.compare(a, SPARE, bytes);
            }
        })
    }

    fn compare_memory(&mut self, at: Mem<Gpr>, b: u64, bytes: u8) -> Result {
        let b = if bytes < 8 { b & ((1 << (8 * bytes)) - 1) } else { b };
        self.load(SPARE, at, bytes, false)?;
        if b < 4096 {
            return ok(isa::subs_x_xsp_u12(&mut self.code, Gpr::ZR, SPARE, b as i64));
        }
        self.constant(OTHER, b)?;
        self.compare(SPARE, OTHER, 8)
    }

    fn set(&mut self, to: Gpr, cond: Cond) -> Result {
        let not = cc(cond).negated().ok_or(NO_WIDTH)?;
        ok(isa::csinc_w_w_w_cc(&mut self.code, to, Gpr::ZR, Gpr::ZR, not))
    }

    fn select(&mut self, to: Gpr, cond: Cond, yes: Gpr, no: Gpr) -> Result {
        ok(isa::csel_x_x_x_cc(&mut self.code, to, yes, no, cc(cond)))
    }

    // ------------------------------------------------ integers of 128 bits

    fn wide(&mut self, op: Op, to: [Gpr; 2], by: [Gpr; 2], signed: bool) -> Result {
        let ([low, high], [other_low, other_high]) = (to, by);
        let c = &mut self.code;
        ok(match op {
            Op::Add => {
                isa::adds_x_x_x(c, low, low, other_low).and_then(|()| isa::adcs_x_x_x(c, high, high, other_high))
            }
            Op::Sub => {
                isa::subs_x_x_x(c, low, low, other_low).and_then(|()| isa::sbcs_x_x_x(c, high, high, other_high))
            }
            Op::And => isa::and_x_x_x(c, low, low, other_low).and_then(|()| isa::and_x_x_x(c, high, high, other_high)),
            Op::Or => isa::orr_x_x_x(c, low, low, other_low).and_then(|()| isa::orr_x_x_x(c, high, high, other_high)),
            Op::Xor => isa::eor_x_x_x(c, low, low, other_low).and_then(|()| isa::eor_x_x_x(c, high, high, other_high)),
            Op::Mul => {
                // Only the product of the low halves needs all of its 128 bits.
                ok(isa::umulh_x_x_x(c, SPARE, low, other_low))?;
                ok(isa::madd_x_x_x_x(c, SPARE, low, other_high, SPARE))?;
                ok(isa::madd_x_x_x_x(c, high, high, other_low, SPARE))?;
                isa::madd_x_x_x_x(c, low, low, other_low, Gpr::ZR)
            }
            Op::Shl => {
                // What moves from one half to the other takes two shifts, because a distance of 64 counts as 0.
                ok(isa::orn_w_w_w(c, SPARE, Gpr::ZR, other_low))?;
                ok(isa::lsr_x_x_u6(c, OTHER, low, 1))?;
                ok(isa::lsr_x_x_x(c, OTHER, OTHER, SPARE))?;
                ok(isa::lsl_x_x_x(c, high, high, other_low))?;
                ok(isa::orr_x_x_x(c, high, high, OTHER))?;
                ok(isa::lsl_x_x_x(c, low, low, other_low))?;
                ok(isa::ands_x_x_log64(c, Gpr::ZR, other_low, 64))?;
                ok(isa::csel_x_x_x_cc(c, high, low, high, Cc::NE))?;
                isa::csel_x_x_x_cc(c, low, Gpr::ZR, low, Cc::NE)
            }
            Op::Shr => {
                ok(isa::orn_w_w_w(c, SPARE, Gpr::ZR, other_low))?;
                ok(isa::lsl_x_x_lsl64(c, OTHER, high, 1))?;
                ok(isa::lsl_x_x_x(c, OTHER, OTHER, SPARE))?;
                ok(isa::lsr_x_x_x(c, low, low, other_low))?;
                ok(isa::orr_x_x_x(c, low, low, OTHER))?;
                if signed {
                    ok(isa::asr_x_x_u6(c, OTHER, high, 63))?;
                    ok(isa::asr_x_x_x(c, high, high, other_low))?;
                } else {
                    ok(isa::orr_x_x_x(c, OTHER, Gpr::ZR, Gpr::ZR))?;
                    ok(isa::lsr_x_x_x(c, high, high, other_low))?;
                }
                ok(isa::ands_x_x_log64(c, Gpr::ZR, other_low, 64))?;
                ok(isa::csel_x_x_x_cc(c, low, high, low, Cc::NE))?;
                isa::csel_x_x_x_cc(c, high, OTHER, high, Cc::NE)
            }
            Op::Div | Op::Rem => return Err(Skip("a division of 128 bits")),
        })
    }

    fn wide_checked(&mut self, op: Op, to: [Gpr; 2], by: [Gpr; 2], signed: bool) -> Result<Cond> {
        self.wide(op, to, by, signed)?;
        match op {
            Op::Add | Op::Sub if signed => Ok(Cond::Overflow),
            Op::Add => Ok(Cond::AboveEq),
            Op::Sub => Ok(Cond::Below),
            _ => Err(Skip("a checked product of 128 bits")),
        }
    }

    fn wide_compare(&mut self, cond: Cond, a: [Gpr; 2], b: [Gpr; 2]) -> Result<Cond> {
        let (cond, [low, high], [other_low, other_high]) = match cond {
            Cond::Eq | Cond::Ne => {
                let c = &mut self.code;
                ok(isa::subs_x_x_x(c, Gpr::ZR, a[0], b[0]))?;
                // If the low halves differ, so does the whole.
                ok(isa::ccmp_x_x_u4_cc(c, a[1], b[1], 0, Cc::EQ))?;
                return Ok(cond);
            }
            Cond::Gt => (Cond::Lt, b, a),
            Cond::Le => (Cond::Ge, b, a),
            Cond::Above => (Cond::Below, b, a),
            Cond::BelowEq => (Cond::AboveEq, b, a),
            _ => (cond, a, b),
        };
        ok(isa::subs_x_x_x(&mut self.code, Gpr::ZR, low, other_low))?;
        ok(isa::sbcs_x_x_x(&mut self.code, Gpr::ZR, high, other_high))?;
        Ok(cond)
    }

    // ------------------------------------------------ bits

    fn leading_zeros(&mut self, to: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(isa::clz_x_x(c, to, to))?;
        // The register has more bits above than the type.
        if bytes == 8 { Ok(()) } else { ok(isa::sub_xsp_xsp_u12(c, to, to, 64 - 8 * i64::from(bytes))) }
    }

    fn trailing_zeros(&mut self, to: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        if bytes < 8 {
            // One more bit above the type, so that it is never zero.
            ok(isa::orr_xsp_x_log64(c, to, to, 1 << (8 * bytes)))?;
        }
        ok(isa::rbit_x_x(c, to, to))?;
        ok(isa::clz_x_x(c, to, to))
    }

    fn ones(&mut self, to: Gpr, _: u8) -> Result {
        // Only vectors know how to count.
        let c = &mut self.code;
        ok(isa::fmov_d_x(c, WIDE[0], to))?;
        ok(isa::cnt_v8b_v8b(c, WIDE[0], WIDE[0]))?;
        ok(isa::addv_b_v8b(c, WIDE[0], WIDE[0]))?;
        ok(isa::fmov_w_s(c, to, WIDE[0]))
    }

    fn swap_bytes(&mut self, to: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            1 => Ok(()),
            2 => isa::rev16_w_w(c, to, to),
            4 => isa::rev_w_w(c, to, to),
            _ => isa::rev_x_x(c, to, to),
        })
    }

    fn reverse_bits(&mut self, to: Gpr, bytes: u8) -> Result {
        ok(isa::rbit_x_x(&mut self.code, to, to))?;
        self.binary_constant(Op::Shr, to, 64 - 8 * u64::from(bytes), 8, false)
    }

    // ------------------------------------------------ floats

    fn load_float(&mut self, to: Vector, at: Mem<Gpr>, bytes: u8) -> Result {
        ok(match bytes {
            4 => access!(self, at, 4, to, ldr_s_xsp_u12x4, ldur_s_xsp_s9, ldr_s_xsp_x),
            8 => access!(self, at, 8, to, ldr_d_xsp_u12x8, ldur_d_xsp_s9, ldr_d_xsp_x),
            16 => access!(self, at, 16, to, ldr_q_xsp_u12x16, ldur_q_xsp_s9, ldr_q_xsp_x),
            _ => return Err(NO_FLOAT),
        })
    }

    fn store_float(&mut self, at: Mem<Gpr>, from: Vector, bytes: u8) -> Result {
        ok(match bytes {
            4 => access!(self, at, 4, from, str_s_xsp_u12x4, stur_s_xsp_s9, str_s_xsp_x),
            8 => access!(self, at, 8, from, str_d_xsp_u12x8, stur_d_xsp_s9, str_d_xsp_x),
            16 => access!(self, at, 16, from, str_q_xsp_u12x16, stur_q_xsp_s9, str_q_xsp_x),
            _ => return Err(NO_FLOAT),
        })
    }

    fn float_bits(&mut self, to: Vector, from: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            4 => isa::fmov_s_w(c, to, from),
            8 => isa::fmov_d_x(c, to, from),
            _ => return Err(NO_FLOAT),
        })
    }

    fn float(&mut self, op: FloatOp, to: Vector, by: Vector, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match (op, bytes) {
            (FloatOp::Add, 4) => isa::fadd_s_s_s(c, to, to, by),
            (FloatOp::Add, _) => isa::fadd_d_d_d(c, to, to, by),
            (FloatOp::Sub, 4) => isa::fsub_s_s_s(c, to, to, by),
            (FloatOp::Sub, _) => isa::fsub_d_d_d(c, to, to, by),
            (FloatOp::Mul, 4) => isa::fmul_s_s_s(c, to, to, by),
            (FloatOp::Mul, _) => isa::fmul_d_d_d(c, to, to, by),
            (FloatOp::Div, 4) => isa::fdiv_s_s_s(c, to, to, by),
            (FloatOp::Div, _) => isa::fdiv_d_d_d(c, to, to, by),
        })
    }

    fn float_compare(&mut self, cond: Cond, to: Gpr, a: Vector, b: Vector, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 4 { isa::fcmp_s_s(c, a, b) } else { isa::fcmp_d_d(c, a, b) })?;
        // With a NaN only the carry and overflow flags are set. These conditions are the ones that are false then.
        let not = match cond {
            Cond::Eq => Cc::NE,
            Cond::Ne => Cc::EQ,
            Cond::Lt => Cc::PL,
            Cond::Le => Cc::HI,
            Cond::Gt => Cc::LE,
            Cond::Ge => Cc::LT,
            _ => return Err(Skip("a comparison that floats do not have")),
        };
        ok(isa::csinc_w_w_w_cc(c, to, Gpr::ZR, Gpr::ZR, not))
    }

    fn float_resize(&mut self, to: Vector, from: Vector, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 4 { isa::fcvt_s_d(c, to, from) } else { isa::fcvt_d_s(c, to, from) })
    }

    fn float_root(&mut self, to: Vector, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 4 { isa::fsqrt_s_s(c, to, to) } else { isa::fsqrt_d_d(c, to, to) })
    }

    fn float_to_int(&mut self, to: Gpr, from: Vector, float: u8, bytes: u8, signed: bool) -> Result {
        // The instruction stops at the limits of 32 and 64 bits and makes NaN 0, as Rust wants it.
        let c = &mut self.code;
        ok(match (bytes == 8, float, signed) {
            (false, 4, true) => isa::fcvtzs_w_s(c, to, from),
            (false, _, true) => isa::fcvtzs_w_d(c, to, from),
            (true, 4, true) => isa::fcvtzs_x_s(c, to, from),
            (true, _, true) => isa::fcvtzs_x_d(c, to, from),
            (false, 4, false) => isa::fcvtzu_w_s(c, to, from),
            (false, _, false) => isa::fcvtzu_w_d(c, to, from),
            (true, 4, false) => isa::fcvtzu_x_s(c, to, from),
            (true, _, false) => isa::fcvtzu_x_d(c, to, from),
        })?;
        if bytes >= 4 {
            return Ok(());
        }
        let bits = 8 * bytes;
        if !signed {
            self.constant(SPARE, (1 << bits) - 1)?;
            self.compare(to, SPARE, 4)?;
            return self.select(to, Cond::BelowEq, to, SPARE);
        }
        self.constant(SPARE, (1 << (bits - 1)) - 1)?;
        self.compare(to, SPARE, 4)?;
        self.select(to, Cond::Le, to, SPARE)?;
        self.constant(SPARE, (-1i64 << (bits - 1)) as u64)?;
        self.compare(to, SPARE, 4)?;
        self.select(to, Cond::Ge, to, SPARE)
    }

    fn int_to_float(&mut self, to: Vector, from: Gpr, float: u8, _: u8, signed: bool) -> Result {
        // The integer fills its register, so it can be taken as one of 64 bits.
        let c = &mut self.code;
        ok(match (float, signed) {
            (4, true) => isa::scvtf_s_x(c, to, from),
            (4, false) => isa::ucvtf_s_x(c, to, from),
            (_, true) => isa::scvtf_d_x(c, to, from),
            (_, false) => isa::ucvtf_d_x(c, to, from),
        })
    }

    // ------------------------------------------------ memory

    fn copy_memory(&mut self, to: Mem<Gpr>, from: Mem<Gpr>, size: u64) -> Result {
        if to == from {
            return Ok(());
        }
        if size <= 128 {
            return self.copy_small(to, from, size);
        }
        let (whole, left) = (size & !31, Self::A.ints[0]);
        self.address(SPARE, from)?;
        self.address(OTHER, to)?;
        self.constant(left, whole)?;
        let again = self.here();
        let c = &mut self.code;
        ok(isa::ldp_q_post(c, WIDE[0], WIDE[1], SPARE, 32))?;
        ok(isa::stp_q_post(c, WIDE[0], WIDE[1], OTHER, 32))?;
        ok(isa::subs_x_xsp_u12(c, left, left, 32))?;
        self.again(again)?;
        if whole < size {
            // The last 32 bytes, some of them once more.
            let offset = (size - whole) as i32 - 32;
            self.copy_small(Mem { base: OTHER, offset }, Mem { base: SPARE, offset }, 32)?;
        }
        Ok(())
    }

    fn repeat(&mut self, at: Mem<Gpr>, mut unit: u64, size: u64) -> Result {
        if unit == 8 && size >= 32 {
            self.copy_small(at.plus(8)?, at, 8)?;
            unit = 16;
        }
        // Copies forwards from the start to `unit` bytes later, so that the copy runs into itself.
        let rest = size - unit;
        let mut step = match unit {
            16.. => 16,
            8.. => 8,
            4.. => 4,
            2.. => 2,
            _ => 1,
        };
        let mut done = 0;
        if rest / step > 8 {
            done = rest / step * step;
            self.address(SPARE, at)?;
            self.address(OTHER, at.plus(unit as i64)?)?;
            let index = Self::A.ints[0];
            self.constant(FAR, done)?;
            self.constant(index, 0)?;
            let again = self.here();
            self.copy_step(step)?;
            ok(isa::add_xsp_xsp_u12(&mut self.code, index, index, step as i64))?;
            self.compare(index, FAR, 8)?;
            self.again(again)?;
        }
        while done < rest {
            while done + step > rest {
                step /= 2;
            }
            self.copy_small(at.plus((unit + done) as i64)?, at.plus(done as i64)?, step)?;
            done += step;
        }
        Ok(())
    }

    fn atomic_load(&mut self, to: Gpr, at: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            1 => isa::ldarb_w_xsp(c, to, at),
            2 => isa::ldarh_w_xsp(c, to, at),
            4 => isa::ldar_w_xsp(c, to, at),
            8 => isa::ldar_x_xsp(c, to, at),
            _ => return Err(NO_ATOMIC),
        })
    }

    fn atomic_store(&mut self, at: Gpr, from: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            1 => isa::stlrb_w_xsp(c, from, at),
            2 => isa::stlrh_w_xsp(c, from, at),
            4 => isa::stlr_w_xsp(c, from, at),
            8 => isa::stlr_x_xsp(c, from, at),
            _ => return Err(NO_ATOMIC),
        })
    }

    fn atomic(&mut self, op: Atomic, to: Gpr, at: Gpr, with: Gpr, bytes: u8) -> Result {
        let again = self.here();
        self.load_exclusive(to, at, bytes)?;
        let c = &mut self.code;
        let new = if op == Atomic::Swap { with } else { SPARE };
        ok(match op {
            Atomic::Swap => Ok(()),
            Atomic::Add => isa::add_x_x_x(c, new, to, with),
            Atomic::Sub => isa::sub_x_x_x(c, new, to, with),
            Atomic::And => isa::and_x_x_x(c, new, to, with),
            Atomic::Or => isa::orr_x_x_x(c, new, to, with),
            Atomic::Xor => isa::eor_x_x_x(c, new, to, with),
        })?;
        self.store_exclusive(OTHER, at, new, bytes, again)
    }

    fn atomic_exchange(&mut self, at: Gpr, expected: Gpr, new: Gpr, bytes: u8) -> Result<Cond> {
        // The load leaves zeros above the value, and what is expected may have its sign there.
        self.copy(OTHER, expected)?;
        self.extend(OTHER, bytes, false)?;
        let again = self.here();
        self.load_exclusive(SPARE, at, bytes)?;
        self.compare(SPARE, OTHER, 8)?;
        let other = self.here();
        ok(isa::b_cc_rel19x4(&mut self.code, Cc::NE, 0))?;
        self.store_exclusive(FAR, at, new, bytes, again)?;
        let done = self.here();
        self.aim(other, done)?;
        // Neither the store nor what follows changes the flags.
        self.copy(expected, SPARE)?;
        Ok(Cond::Eq)
    }

    fn fence(&mut self) -> Result {
        ok(isa::dmb_ish(&mut self.code))
    }

    fn pause(&mut self) -> Result {
        ok(isa::isb_sy(&mut self.code))
    }

    // ------------------------------------------------ control flow

    fn label(&mut self) -> Label {
        self.labels.push(UNBOUND);
        Label(self.labels.len() as u32 - 1)
    }

    fn bind(&mut self, label: Label) {
        self.labels[label.0 as usize] = self.here();
    }

    fn jump(&mut self, to: Label) -> Result {
        self.jumps.push((self.here(), to));
        ok(isa::b_rel26x4(&mut self.code, 0))
    }

    fn jump_if(&mut self, cond: Cond, to: Label) -> Result {
        self.jumps.push((self.here(), to));
        ok(isa::b_cc_rel19x4(&mut self.code, cc(cond), 0))
    }

    fn call(&mut self, to: Symbol, _: Option<u8>) -> Result {
        ok(isa::bl_rel26x4(&mut self.code, 0))?;
        self.relocate(RelocationKind::A64Call, to, 0);
        Ok(())
    }

    fn call_register(&mut self, to: Gpr) -> Result {
        ok(isa::blr_x(&mut self.code, to))
    }

    fn call_memory(&mut self, at: Mem<Gpr>) -> Result {
        self.load(SPARE, at, 8, false)?;
        self.call_register(SPARE)
    }

    fn trap(&mut self) -> Result {
        ok(isa::brk_u16(&mut self.code, 1))
    }
}
