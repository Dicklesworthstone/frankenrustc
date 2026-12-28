//! x86-64 with the System V convention and no CPU feature beyond the first generation.

use frc_isa::x64::{self as isa, Code, Cond as Cc, Gpr, Mem as Address, Refused, Scale, Segment, Xmm};

use crate::machine::*;

pub struct X64 {
    code: Code,
    /// Where each label is, once it is bound.
    labels: Vec<u32>,
    /// Fields that wait for a label.
    jumps: Vec<(u32, Label)>,
    relocations: Vec<Relocation>,
    /// Bytes of the frame below `rbp` that are in use.
    depth: u64,
    /// Bytes at the stack pointer for the arguments of callees.
    outgoing: u32,
    /// The instruction in the prologue that makes room for the frame.
    room: u32,
}

const UNBOUND: u32 = u32::MAX;
const PAGE: i64 = 4096;

const fn xmm(number: u8) -> Xmm {
    match Xmm::new(number) {
        Some(register) => register,
        None => panic!("there are 16 vector registers"),
    }
}

/// For constants that no instruction can hold.
const SPARE: Gpr = Gpr::R11;

fn ok(done: std::result::Result<(), Refused>) -> Result {
    done.map_err(|_| Skip("an operand that no instruction takes"))
}

fn address(mem: Mem<Gpr>) -> Address {
    Address::base(mem.base, mem.offset)
}

fn cc(cond: Cond) -> Cc {
    match cond {
        Cond::Eq => Cc::E,
        Cond::Ne => Cc::NE,
        Cond::Lt => Cc::L,
        Cond::Le => Cc::LE,
        Cond::Gt => Cc::G,
        Cond::Ge => Cc::GE,
        Cond::Below => Cc::B,
        Cond::BelowEq => Cc::BE,
        Cond::Above => Cc::A,
        Cond::AboveEq => Cc::AE,
        Cond::Overflow => Cc::O,
    }
}

const NO_WIDTH: Skip = Skip("an operation of an unusual width");

impl Default for X64 {
    fn default() -> Self {
        X64 {
            code: Code::with_capacity(&[], 1 << 16),
            labels: Vec::new(),
            jumps: Vec::new(),
            relocations: Vec::new(),
            depth: 0,
            outgoing: 0,
            room: 0,
        }
    }
}

impl X64 {
    fn here(&self) -> u32 {
        self.code.bytes().len() as u32
    }

    /// The last four bytes are a field for the linker.
    fn relocate(&mut self, kind: RelocationKind, to: Symbol, addend: i64) {
        self.relocations.push(Relocation { at: self.here() - 4, kind, to, addend });
    }

    fn patch(&mut self, at: u32, value: i32) {
        self.code.bytes_mut()[at as usize..][..4].copy_from_slice(&value.to_le_bytes());
    }

    /// Copies at most 32 bytes with moves that may overlap each other.
    fn copy_small(&mut self, to: Mem<Gpr>, from: Mem<Gpr>, size: u64) -> Result {
        let c = &mut self.code;
        let step = match size {
            0 => return Ok(()),
            1 => 1,
            2..=3 => 2,
            4..=7 => 4,
            8..=15 => 8,
            _ => 16,
        };
        let mut at = 0;
        loop {
            let (from, to) = (address(from.plus(at as i64)?), address(to.plus(at as i64)?));
            match step {
                1 => ok(isa::movzx_r32_m8(c, Gpr::RAX, from).and_then(|()| isa::mov_m8_r8(c, to, Gpr::RAX)))?,
                2 => ok(isa::movzx_r32_m16(c, Gpr::RAX, from).and_then(|()| isa::mov_m16_r16(c, to, Gpr::RAX)))?,
                4 => ok(isa::mov_r32_m32(c, Gpr::RAX, from).and_then(|()| isa::mov_m32_r32(c, to, Gpr::RAX)))?,
                8 => ok(isa::mov_r64_m64(c, Gpr::RAX, from).and_then(|()| isa::mov_m64_r64(c, to, Gpr::RAX)))?,
                _ => ok(isa::movups_x_m128(c, xmm(0), from).and_then(|()| isa::movups_m128_x(c, to, xmm(0))))?,
            }
            if at + step == size {
                return Ok(());
            }
            at = (at + step).min(size - step);
        }
    }

    /// One move of a loop that counts in `rax`.
    fn copy_step(&mut self, to: Mem<Gpr>, from: Mem<Gpr>, step: u64) -> Result {
        let c = &mut self.code;
        let from = Address::indexed(from.base, Gpr::RAX, Scale::One, from.offset);
        let to = Address::indexed(to.base, Gpr::RAX, Scale::One, to.offset);
        let through = Gpr::RDX;
        match step {
            1 => ok(isa::movzx_r32_m8(c, through, from).and_then(|()| isa::mov_m8_r8(c, to, through))),
            2 => ok(isa::movzx_r32_m16(c, through, from).and_then(|()| isa::mov_m16_r16(c, to, through))),
            4 => ok(isa::mov_r32_m32(c, through, from).and_then(|()| isa::mov_m32_r32(c, to, through))),
            8 => ok(isa::mov_r64_m64(c, through, from).and_then(|()| isa::mov_m64_r64(c, to, through))),
            _ => ok(isa::movups_x_m128(c, xmm(0), from).and_then(|()| isa::movups_m128_x(c, to, xmm(0)))),
        }
    }

    /// Runs `body` with `rax` from 0 up to `end` in steps of `step`.
    fn count(&mut self, end: u64, step: u64, body: impl FnOnce(&mut Self) -> Result) -> Result {
        let end = i64::try_from(end).map_err(|_| NO_WIDTH)?;
        self.constant(Gpr::RAX, 0)?;
        let again = self.here();
        body(self)?;
        ok(isa::add_r64_i8(&mut self.code, Gpr::RAX, step as i64))?;
        ok(isa::cmp_r64_i32(&mut self.code, Gpr::RAX, end))?;
        ok(isa::jcc_rel32(&mut self.code, Cc::NE, 0))?;
        let at = self.here();
        self.patch(at - 4, again as i32 - at as i32);
        Ok(())
    }

    /// `rax = memory; do { new = rax op with } while memory changed`.
    fn exchange_loop(&mut self, op: Atomic, at: Gpr, with: Gpr, bytes: u8) -> Result {
        self.load(Gpr::RAX, Mem { base: at, offset: 0 }, bytes, false)?;
        let again = self.here();
        let c = &mut self.code;
        ok(isa::mov_r64_r64(c, SPARE, Gpr::RAX))?;
        ok(match op {
            Atomic::And => isa::and_r64_r64(c, SPARE, with),
            Atomic::Or => isa::or_r64_r64(c, SPARE, with),
            _ => isa::xor_r64_r64(c, SPARE, with),
        })?;
        self.compare_exchange(at, SPARE, bytes)?;
        ok(isa::jcc_rel32(&mut self.code, Cc::NE, 0))?;
        let at = self.here();
        self.patch(at - 4, again as i32 - at as i32);
        Ok(())
    }

    fn compare_exchange(&mut self, at: Gpr, new: Gpr, bytes: u8) -> Result {
        let (c, at) = (&mut self.code, Address::base(at, 0));
        ok(match bytes {
            1 => isa::lock_cmpxchg_m8_r8(c, at, new),
            2 => isa::lock_cmpxchg_m16_r16(c, at, new),
            4 => isa::lock_cmpxchg_m32_r32(c, at, new),
            8 => isa::lock_cmpxchg_m64_r64(c, at, new),
            _ => return Err(Skip("an atomic operation on 128 bits")),
        })
    }

    fn swap(&mut self, at: Address, with: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            1 => isa::xchg_m8_r8(c, at, with),
            2 => isa::xchg_m16_r16(c, at, with),
            4 => isa::xchg_m32_r32(c, at, with),
            8 => isa::xchg_m64_r64(c, at, with),
            _ => return Err(Skip("an atomic operation on 128 bits")),
        })
    }

    fn compare_floats(&mut self, a: Xmm, b: Xmm, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 4 { isa::ucomiss_x_x(c, a, b) } else { isa::ucomisd_x_x(c, a, b) })
    }

    fn truncate(&mut self, to: Gpr, from: Xmm, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 4 { isa::cvttss2si_r64_x(c, to, from) } else { isa::cvttsd2si_r64_x(c, to, from) })
    }

    /// Puts a power of two, or its negative, or zero, into a float register.
    fn float_constant(&mut self, to: Xmm, value: f64, bytes: u8) -> Result {
        let bits = if bytes == 4 { u64::from((value as f32).to_bits()) } else { value.to_bits() };
        self.constant(SPARE, bits)?;
        self.float_bits(to, SPARE, bytes)
    }
}

impl Machine for X64 {
    type Reg = Gpr;
    type Float = Xmm;

    const FRAME: Gpr = Gpr::RBP;
    const A: Set<Gpr, Xmm> = Set { ints: [Gpr::RAX, Gpr::RDX], floats: [xmm(0), xmm(1)] };
    const B: Set<Gpr, Xmm> = Set { ints: [Gpr::RCX, Gpr::RSI], floats: [xmm(1), xmm(2)] };
    const FROM: [Gpr; 2] = [Gpr::R10, SPARE];
    const TO: [Gpr; 2] = [Gpr::R8, Gpr::R9];
    const ARGS: &'static [Gpr] = &[Gpr::RDI, Gpr::RSI, Gpr::RDX, Gpr::RCX, Gpr::R8, Gpr::R9];
    const FLOAT_ARGS: &'static [Xmm] = &[xmm(0), xmm(1), xmm(2), xmm(3), xmm(4), xmm(5), xmm(6), xmm(7)];
    const RESULTS: &'static [Gpr] = &[Gpr::RAX, Gpr::RDX];
    const FLOAT_RESULTS: &'static [Xmm] = &[xmm(0), xmm(1)];
    const RESULT_ADDRESS: Option<Gpr> = None;
    const FILLER: u8 = 0xCC;

    // ------------------------------------------------ a function

    fn start(&mut self, blocks: usize) {
        self.code.clear();
        self.labels.clear();
        self.labels.resize(blocks, UNBOUND);
        self.jumps.clear();
        self.relocations.clear();
        (self.depth, self.outgoing, self.room) = (0, 0, 0);
    }

    fn slot(&mut self, size: u64, align: u64) -> Result<Mem<Gpr>> {
        if align > 16 {
            return Err(Skip("a local aligned to more than 16 bytes"));
        }
        let depth = self.depth.checked_add(size).ok_or(NO_WIDTH)?.next_multiple_of(align.max(1));
        if depth > 1 << 30 {
            return Err(Skip("a frame of more than 1 GiB"));
        }
        self.depth = depth;
        Ok(Mem { base: Gpr::RBP, offset: -(depth as i32) })
    }

    fn prologue(&mut self) -> Result {
        let c = &mut self.code;
        ok(isa::push_r64(c, Gpr::RBP))?;
        ok(isa::mov_r64_r64(c, Gpr::RBP, Gpr::RSP))?;
        ok(isa::sub_r64_i32(c, Gpr::RSP, 0))?;
        self.room = self.here() - 4;
        Ok(())
    }

    fn incoming(&mut self, offset: u32) -> Result<Mem<Gpr>> {
        Mem { base: Gpr::RBP, offset: 16 }.plus(offset.into())
    }

    fn outgoing(&mut self, offset: u32, bytes: u32) -> Mem<Gpr> {
        self.outgoing = self.outgoing.max(offset + bytes);
        Mem { base: Gpr::RSP, offset: offset as i32 }
    }

    fn epilogue(&mut self) -> Result {
        let c = &mut self.code;
        ok(isa::mov_r64_r64(c, Gpr::RSP, Gpr::RBP))?;
        ok(isa::pop_r64(c, Gpr::RBP))?;
        ok(isa::ret(c))
    }

    fn finish(&mut self) -> Result {
        let size = (self.depth + u64::from(self.outgoing)).next_multiple_of(16) as i64;
        if size < PAGE {
            self.patch(self.room, size as i32);
        } else {
            // The guard page only works if every page is touched in turn. That does not fit into the prologue.
            let (probe, back) = (self.here(), self.room + 4);
            let c = &mut self.code;
            ok(isa::lea_r64_mem(c, SPARE, Address::base(Gpr::RSP, -(size & -PAGE) as i32)))?;
            let again = c.bytes().len() as u32;
            ok(isa::sub_r64_i32(c, Gpr::RSP, PAGE))?;
            ok(isa::mov_m64_i32(c, Address::base(Gpr::RSP, 0), 0))?;
            ok(isa::cmp_r64_r64(c, Gpr::RSP, SPARE))?;
            ok(isa::jcc_rel32(c, Cc::NE, 0))?;
            let at = self.here();
            self.patch(at - 4, again as i32 - at as i32);
            ok(isa::sub_r64_i32(&mut self.code, Gpr::RSP, size % PAGE))?;
            ok(isa::jmp_rel32(&mut self.code, 0))?;
            let at = self.here();
            self.patch(at - 4, back as i32 - at as i32);
            // `sub rsp, imm32` has seven bytes: a jump and two times nothing.
            let start = self.room - 3;
            self.code.bytes_mut()[start as usize] = 0xE9;
            self.patch(start + 1, probe as i32 - (start as i32 + 5));
            self.code.bytes_mut()[start as usize + 5..][..2].copy_from_slice(&[0x90, 0x90]);
        }
        for index in 0..self.jumps.len() {
            let (at, Label(label)) = self.jumps[index];
            let target = self.labels[label as usize];
            if target == UNBOUND {
                return Err(Skip("a jump to a block without code"));
            }
            self.patch(at, target as i32 - (at as i32 + 4));
        }
        Ok(())
    }

    fn code(&self) -> &[u8] {
        self.code.bytes()
    }

    fn above(&self) -> u32 {
        16
    }

    fn relocations(&self) -> &[Relocation] {
        &self.relocations
    }

    // ------------------------------------------------ integers

    fn load(&mut self, to: Gpr, at: Mem<Gpr>, bytes: u8, signed: bool) -> Result {
        let (c, at) = (&mut self.code, address(at));
        ok(match (bytes, signed) {
            (1, false) => isa::movzx_r32_m8(c, to, at),
            (1, true) => isa::movsx_r64_m8(c, to, at),
            (2, false) => isa::movzx_r32_m16(c, to, at),
            (2, true) => isa::movsx_r64_m16(c, to, at),
            (4, false) => isa::mov_r32_m32(c, to, at),
            (4, true) => isa::movsxd_r64_m32(c, to, at),
            (8, _) => isa::mov_r64_m64(c, to, at),
            _ => return Err(NO_WIDTH),
        })
    }

    fn store(&mut self, at: Mem<Gpr>, from: Gpr, bytes: u8) -> Result {
        let (c, at) = (&mut self.code, address(at));
        ok(match bytes {
            1 => isa::mov_m8_r8(c, at, from),
            2 => isa::mov_m16_r16(c, at, from),
            4 => isa::mov_m32_r32(c, at, from),
            8 => isa::mov_m64_r64(c, at, from),
            _ => return Err(NO_WIDTH),
        })
    }

    fn store_constant(&mut self, at: Mem<Gpr>, value: u64, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            1 => isa::mov_m8_i8(c, address(at), (value as i8).into()),
            2 => isa::mov_m16_i16(c, address(at), (value as i16).into()),
            4 => isa::mov_m32_i32(c, address(at), (value as i32).into()),
            8 if value as i64 == i64::from(value as i32) => isa::mov_m64_i32(c, address(at), value as i64),
            8 => {
                ok(isa::mov_m32_i32(c, address(at), (value as i32).into()))?;
                isa::mov_m32_i32(c, address(at.plus(4)?), ((value >> 32) as i32).into())
            }
            _ => return Err(NO_WIDTH),
        })
    }

    fn constant(&mut self, to: Gpr, value: u64) -> Result {
        let c = &mut self.code;
        ok(if value <= u32::MAX.into() {
            isa::mov_r32_u32(c, to, value as i64)
        } else if value as i64 == i64::from(value as i32) {
            isa::mov_r64_i32(c, to, value as i64)
        } else {
            isa::movabs_r64_i64(c, to, value as i64)
        })
    }

    fn copy(&mut self, to: Gpr, from: Gpr) -> Result {
        if to == from { Ok(()) } else { ok(isa::mov_r64_r64(&mut self.code, to, from)) }
    }

    fn extend(&mut self, register: Gpr, bytes: u8, signed: bool) -> Result {
        let c = &mut self.code;
        ok(match (bytes, signed) {
            (1, false) => isa::movzx_r32_r8(c, register, register),
            (1, true) => isa::movsx_r64_r8(c, register, register),
            (2, false) => isa::movzx_r32_r16(c, register, register),
            (2, true) => isa::movsx_r64_r16(c, register, register),
            (4, false) => isa::mov_r32_r32(c, register, register),
            (4, true) => isa::movsxd_r64_r32(c, register, register),
            _ => Ok(()),
        })
    }

    fn address(&mut self, to: Gpr, at: Mem<Gpr>) -> Result {
        if at.offset == 0 { self.copy(to, at.base) } else { ok(isa::lea_r64_mem(&mut self.code, to, address(at))) }
    }

    fn scaled(&mut self, to: Gpr, base: Gpr, index: Gpr, scale: u64, offset: i64) -> Result {
        let offset = i32::try_from(offset).map_err(|_| Skip("an offset beyond 2 GiB"))?;
        let factor = match scale {
            0 => return self.address(to, Mem { base, offset }),
            1 => Scale::One,
            2 => Scale::Two,
            4 => Scale::Four,
            8 => Scale::Eight,
            _ => {
                let scale = i32::try_from(scale).map_err(|_| Skip("an element of more than 2 GiB"))?;
                if scale.count_ones() == 1 {
                    ok(isa::shl_r64_u6(&mut self.code, index, scale.trailing_zeros().into()))?;
                } else if let Ok(scale) = i8::try_from(scale) {
                    ok(isa::imul_r64_r64_i8(&mut self.code, index, index, scale.into()))?;
                } else {
                    ok(isa::imul_r64_r64_i32(&mut self.code, index, index, scale.into()))?;
                }
                Scale::One
            }
        };
        ok(isa::lea_r64_mem(&mut self.code, to, Address::indexed(base, index, factor, offset)))
    }

    fn symbol(&mut self, to: Gpr, symbol: Symbol, addend: i64, distance: Distance) -> Result {
        match distance {
            Distance::Here => {
                ok(isa::lea_r64_mem(&mut self.code, to, Address::rip(0)))?;
                self.relocate(RelocationKind::X64Relative, symbol, addend - 4);
                Ok(())
            }
            Distance::Elsewhere | Distance::Loaded => {
                ok(isa::mov_r64_m64(&mut self.code, to, Address::rip(0)))?;
                self.relocate(RelocationKind::X64Table, symbol, -4);
                self.address(to, Mem { base: to, offset: 0 }.plus(addend)?)
            }
        }
    }

    fn thread_local(&mut self, to: Gpr, symbol: Symbol, distance: Distance) -> Result {
        let own = Address::absolute(0).in_segment(Segment::Fs);
        if distance == Distance::Loaded {
            // The linker knows exactly these two instructions. The function leaves all other registers alone.
            ok(isa::lea_r64_mem(&mut self.code, Gpr::RAX, Address::rip(0)))?;
            self.relocate(RelocationKind::X64ThreadLocalFinder, symbol, -4);
            let at = self.here();
            self.relocations.push(Relocation { at, kind: RelocationKind::X64ThreadLocalFind, to: symbol, addend: 0 });
            ok(isa::call_m64(&mut self.code, Address::base(Gpr::RAX, 0)))?;
            ok(isa::add_r64_m64(&mut self.code, Gpr::RAX, own))?;
            return self.copy(to, Gpr::RAX);
        }
        ok(isa::mov_r64_m64(&mut self.code, to, own))?;
        match distance {
            Distance::Here => {
                ok(isa::add_r64_i32(&mut self.code, to, 0))?;
                self.relocate(RelocationKind::X64ThreadLocal, symbol, 0);
            }
            Distance::Elsewhere | Distance::Loaded => {
                ok(isa::add_r64_m64(&mut self.code, to, Address::rip(0)))?;
                self.relocate(RelocationKind::X64ThreadLocalTable, symbol, -4);
            }
        }
        Ok(())
    }

    fn binary(&mut self, op: Op, to: Gpr, by: Gpr, bytes: u8, signed: bool) -> Result {
        let c = &mut self.code;
        let wide = bytes == 8;
        ok(match (op, wide) {
            (Op::Add, false) => isa::add_r32_r32(c, to, by),
            (Op::Add, true) => isa::add_r64_r64(c, to, by),
            (Op::Sub, false) => isa::sub_r32_r32(c, to, by),
            (Op::Sub, true) => isa::sub_r64_r64(c, to, by),
            (Op::Mul, false) => isa::imul_r32_r32(c, to, by),
            (Op::Mul, true) => isa::imul_r64_r64(c, to, by),
            (Op::And, false) => isa::and_r32_r32(c, to, by),
            (Op::And, true) => isa::and_r64_r64(c, to, by),
            (Op::Or, false) => isa::or_r32_r32(c, to, by),
            (Op::Or, true) => isa::or_r64_r64(c, to, by),
            (Op::Xor, false) => isa::xor_r32_r32(c, to, by),
            (Op::Xor, true) => isa::xor_r64_r64(c, to, by),
            (Op::Shl | Op::Shr, _) if by != Gpr::RCX => return Err(Skip("a distance in another register than cl")),
            (Op::Shl, false) => isa::shl_r32_cl(c, to),
            (Op::Shl, true) => isa::shl_r64_cl(c, to),
            (Op::Shr, false) if signed => isa::sar_r32_cl(c, to),
            (Op::Shr, true) if signed => isa::sar_r64_cl(c, to),
            (Op::Shr, false) => isa::shr_r32_cl(c, to),
            (Op::Shr, true) => isa::shr_r64_cl(c, to),
            (Op::Div | Op::Rem, _) => {
                if to != Gpr::RAX {
                    return Err(Skip("a division in another register than rax"));
                }
                ok(match (signed, wide) {
                    (true, false) => isa::cdq(c).and_then(|()| isa::idiv_r32(c, by)),
                    (true, true) => isa::cqo(c).and_then(|()| isa::idiv_r64(c, by)),
                    (false, false) => isa::xor_r32_r32(c, Gpr::RDX, Gpr::RDX).and_then(|()| isa::div_r32(c, by)),
                    (false, true) => isa::xor_r32_r32(c, Gpr::RDX, Gpr::RDX).and_then(|()| isa::div_r64(c, by)),
                })?;
                if op == Op::Div { Ok(()) } else { isa::mov_r64_r64(c, to, Gpr::RDX) }
            }
        })
    }

    fn binary_constant(&mut self, op: Op, to: Gpr, by: u64, bytes: u8, signed: bool) -> Result {
        let wide = bytes == 8;
        // What is above a narrow integer means nothing.
        let value = if wide { by as i64 } else { (by as i32).into() };
        let c = &mut self.code;
        if let Op::Shl | Op::Shr = op {
            let by = by as i64;
            return ok(match (op, wide, signed) {
                _ if by == 0 => Ok(()),
                (Op::Shl, false, _) => isa::shl_r32_u5(c, to, by),
                (Op::Shl, true, _) => isa::shl_r64_u6(c, to, by),
                (_, false, false) => isa::shr_r32_u5(c, to, by),
                (_, true, false) => isa::shr_r64_u6(c, to, by),
                (_, false, true) => isa::sar_r32_u5(c, to, by),
                (_, true, true) => isa::sar_r64_u6(c, to, by),
            });
        }
        if i32::try_from(value).is_err() {
            if to == SPARE {
                return Err(Skip("a large constant without a register"));
            }
            self.constant(SPARE, by)?;
            return self.binary(op, to, SPARE, bytes, signed);
        }
        let short = i8::try_from(value).is_ok();
        ok(match (op, wide, short) {
            (Op::Add, false, true) => isa::add_r32_i8(c, to, value),
            (Op::Add, false, false) => isa::add_r32_i32(c, to, value),
            (Op::Add, true, true) => isa::add_r64_i8(c, to, value),
            (Op::Add, true, false) => isa::add_r64_i32(c, to, value),
            (Op::Sub, false, true) => isa::sub_r32_i8(c, to, value),
            (Op::Sub, false, false) => isa::sub_r32_i32(c, to, value),
            (Op::Sub, true, true) => isa::sub_r64_i8(c, to, value),
            (Op::Sub, true, false) => isa::sub_r64_i32(c, to, value),
            (Op::And, false, true) => isa::and_r32_i8(c, to, value),
            (Op::And, false, false) => isa::and_r32_i32(c, to, value),
            (Op::And, true, true) => isa::and_r64_i8(c, to, value),
            (Op::And, true, false) => isa::and_r64_i32(c, to, value),
            (Op::Or, false, true) => isa::or_r32_i8(c, to, value),
            (Op::Or, false, false) => isa::or_r32_i32(c, to, value),
            (Op::Or, true, true) => isa::or_r64_i8(c, to, value),
            (Op::Or, true, false) => isa::or_r64_i32(c, to, value),
            (Op::Xor, false, true) => isa::xor_r32_i8(c, to, value),
            (Op::Xor, false, false) => isa::xor_r32_i32(c, to, value),
            (Op::Xor, true, true) => isa::xor_r64_i8(c, to, value),
            (Op::Xor, true, false) => isa::xor_r64_i32(c, to, value),
            (Op::Mul, false, true) => isa::imul_r32_r32_i8(c, to, to, value),
            (Op::Mul, false, false) => isa::imul_r32_r32_i32(c, to, to, value),
            (Op::Mul, true, true) => isa::imul_r64_r64_i8(c, to, to, value),
            (Op::Mul, true, false) => isa::imul_r64_r64_i32(c, to, to, value),
            _ => return Err(Skip("a division by a constant")),
        })
    }

    fn checked(&mut self, op: Op, to: Gpr, by: Gpr, bytes: u8, signed: bool) -> Result<Cond> {
        let c = &mut self.code;
        ok(match (op, bytes) {
            (Op::Add, 1) => isa::add_r8_r8(c, to, by),
            (Op::Add, 2) => isa::add_r16_r16(c, to, by),
            (Op::Add, 4) => isa::add_r32_r32(c, to, by),
            (Op::Add, 8) => isa::add_r64_r64(c, to, by),
            (Op::Sub, 1) => isa::sub_r8_r8(c, to, by),
            (Op::Sub, 2) => isa::sub_r16_r16(c, to, by),
            (Op::Sub, 4) => isa::sub_r32_r32(c, to, by),
            (Op::Sub, 8) => isa::sub_r64_r64(c, to, by),
            (Op::Mul, _) if to != Gpr::RAX => return Err(Skip("a product in another register than rax")),
            (Op::Mul, 1) if signed => isa::imul_r8(c, by),
            (Op::Mul, 2) if signed => isa::imul_r16_r16(c, to, by),
            (Op::Mul, 4) if signed => isa::imul_r32_r32(c, to, by),
            (Op::Mul, 8) if signed => isa::imul_r64_r64(c, to, by),
            (Op::Mul, 1) => isa::mul_r8(c, by),
            (Op::Mul, 2) => isa::mul_r16(c, by),
            (Op::Mul, 4) => isa::mul_r32(c, by),
            (Op::Mul, 8) => isa::mul_r64(c, by),
            _ => return Err(NO_WIDTH),
        })?;
        Ok(if signed || op == Op::Mul { Cond::Overflow } else { Cond::Below })
    }

    fn negate(&mut self, to: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 8 { isa::neg_r64(c, to) } else { isa::neg_r32(c, to) })
    }

    fn invert(&mut self, to: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 8 { isa::not_r64(c, to) } else { isa::not_r32(c, to) })
    }

    fn compare(&mut self, a: Gpr, b: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 8 { isa::cmp_r64_r64(c, a, b) } else { isa::cmp_r32_r32(c, a, b) })
    }

    fn compare_constant(&mut self, a: Gpr, b: u64, bytes: u8) -> Result {
        let wide = bytes == 8;
        let value = if wide { b as i64 } else { (b as i32).into() };
        let c = &mut self.code;
        if i32::try_from(value).is_err() {
            if a == SPARE {
                return Err(Skip("a large constant without a register"));
            }
            self.constant(SPARE, b)?;
            return self.compare(a, SPARE, bytes);
        }
        ok(match (wide, i8::try_from(value).is_ok()) {
            (false, _) if value == 0 => isa::test_r32_r32(c, a, a),
            (true, _) if value == 0 => isa::test_r64_r64(c, a, a),
            (false, true) => isa::cmp_r32_i8(c, a, value),
            (false, false) => isa::cmp_r32_i32(c, a, value),
            (true, true) => isa::cmp_r64_i8(c, a, value),
            (true, false) => isa::cmp_r64_i32(c, a, value),
        })
    }

    fn compare_memory(&mut self, at: Mem<Gpr>, b: u64, bytes: u8) -> Result {
        let (c, to) = (&mut self.code, address(at));
        ok(match bytes {
            1 => isa::cmp_m8_i8(c, to, (b as i8).into()),
            2 => isa::cmp_m16_i16(c, to, (b as i16).into()),
            4 => match i8::try_from(b as i32) {
                Ok(short) => isa::cmp_m32_i8(c, to, short.into()),
                Err(_) => isa::cmp_m32_i32(c, to, (b as i32).into()),
            },
            8 => match (i8::try_from(b as i64), i32::try_from(b as i64)) {
                (Ok(short), _) => isa::cmp_m64_i8(c, to, short.into()),
                (_, Ok(long)) => isa::cmp_m64_i32(c, to, long.into()),
                _ => {
                    self.constant(Self::B.ints[0], b)?;
                    isa::cmp_m64_r64(&mut self.code, to, Self::B.ints[0])
                }
            },
            _ => return Err(NO_WIDTH),
        })
    }

    fn set(&mut self, to: Gpr, cond: Cond) -> Result {
        let c = &mut self.code;
        ok(isa::setcc_r8(c, cc(cond), to).and_then(|()| isa::movzx_r32_r8(c, to, to)))
    }

    fn select(&mut self, to: Gpr, cond: Cond, yes: Gpr, no: Gpr) -> Result {
        if to == yes {
            return ok(isa::cmovcc_r64_r64(&mut self.code, cc(cond).negated(), to, no));
        }
        self.copy(to, no)?;
        ok(isa::cmovcc_r64_r64(&mut self.code, cc(cond), to, yes))
    }

    // ------------------------------------------------ integers of 128 bits

    fn wide(&mut self, op: Op, to: [Gpr; 2], by: [Gpr; 2], signed: bool) -> Result {
        let ([low, high], [other_low, other_high]) = (to, by);
        let c = &mut self.code;
        ok(match op {
            Op::Add => isa::add_r64_r64(c, low, other_low).and_then(|()| isa::adc_r64_r64(c, high, other_high)),
            Op::Sub => isa::sub_r64_r64(c, low, other_low).and_then(|()| isa::sbb_r64_r64(c, high, other_high)),
            Op::And => isa::and_r64_r64(c, low, other_low).and_then(|()| isa::and_r64_r64(c, high, other_high)),
            Op::Or => isa::or_r64_r64(c, low, other_low).and_then(|()| isa::or_r64_r64(c, high, other_high)),
            Op::Xor => isa::xor_r64_r64(c, low, other_low).and_then(|()| isa::xor_r64_r64(c, high, other_high)),
            _ if to != [Gpr::RAX, Gpr::RDX] || other_low != Gpr::RCX => {
                return Err(Skip("128 bits in other registers"));
            }
            Op::Mul => {
                // Only the product of the low halves needs all of its 128 bits.
                ok(isa::imul_r64_r64(c, high, other_low))?;
                ok(isa::imul_r64_r64(c, other_high, low))?;
                ok(isa::add_r64_r64(c, other_high, high))?;
                ok(isa::mul_r64(c, other_low))?;
                isa::add_r64_r64(c, high, other_high)
            }
            Op::Shl => {
                ok(isa::shld_r64_r64_cl(c, high, low))?;
                ok(isa::shl_r64_cl(c, low))?;
                ok(isa::xor_r32_r32(c, other_high, other_high))?;
                ok(isa::test_r8_i8(c, Gpr::RCX, 64))?;
                ok(isa::cmovcc_r64_r64(c, Cc::NE, high, low))?;
                isa::cmovcc_r64_r64(c, Cc::NE, low, other_high)
            }
            Op::Shr => {
                ok(isa::shrd_r64_r64_cl(c, low, high))?;
                if signed {
                    ok(isa::sar_r64_cl(c, high))?;
                    ok(isa::mov_r64_r64(c, other_high, high))?;
                    ok(isa::sar_r64_u6(c, other_high, 63))?;
                } else {
                    ok(isa::shr_r64_cl(c, high))?;
                    ok(isa::xor_r32_r32(c, other_high, other_high))?;
                }
                ok(isa::test_r8_i8(c, Gpr::RCX, 64))?;
                ok(isa::cmovcc_r64_r64(c, Cc::NE, low, high))?;
                isa::cmovcc_r64_r64(c, Cc::NE, high, other_high)
            }
            Op::Div | Op::Rem => return Err(Skip("a division of 128 bits")),
        })
    }

    fn wide_checked(&mut self, op: Op, to: [Gpr; 2], by: [Gpr; 2], signed: bool) -> Result<Cond> {
        if !matches!(op, Op::Add | Op::Sub) {
            return Err(Skip("a checked product of 128 bits"));
        }
        self.wide(op, to, by, signed)?;
        Ok(if signed { Cond::Overflow } else { Cond::Below })
    }

    fn wide_compare(&mut self, cond: Cond, a: [Gpr; 2], b: [Gpr; 2]) -> Result<Cond> {
        let (cond, [low, high], [other_low, other_high]) = match cond {
            Cond::Eq | Cond::Ne => {
                self.wide(Op::Xor, a, b, false)?;
                ok(isa::or_r64_r64(&mut self.code, a[0], a[1]))?;
                return Ok(cond);
            }
            Cond::Gt => (Cond::Lt, b, a),
            Cond::Le => (Cond::Ge, b, a),
            Cond::Above => (Cond::Below, b, a),
            Cond::BelowEq => (Cond::AboveEq, b, a),
            _ => (cond, a, b),
        };
        ok(isa::cmp_r64_r64(&mut self.code, low, other_low))?;
        ok(isa::sbb_r64_r64(&mut self.code, high, other_high))?;
        Ok(cond)
    }

    // ------------------------------------------------ bits

    fn leading_zeros(&mut self, to: Gpr, bytes: u8) -> Result {
        let other = Self::B.ints[0];
        let c = &mut self.code;
        ok(isa::bsr_r64_r64(c, SPARE, to))?;
        // Of zero there is no highest bit. 127 becomes 64 below.
        ok(isa::mov_r32_u32(c, other, 127))?;
        ok(isa::cmovcc_r64_r64(c, Cc::E, SPARE, other))?;
        ok(isa::xor_r32_i8(c, SPARE, 63))?;
        ok(isa::mov_r32_r32(c, to, SPARE))?;
        // The register has more bits above than the type.
        ok(isa::sub_r32_i8(c, to, 64 - 8 * i64::from(bytes)))
    }

    fn trailing_zeros(&mut self, to: Gpr, bytes: u8) -> Result {
        if bytes < 8 {
            // One more bit above the type, so that it is never zero.
            self.constant(SPARE, 1 << (8 * bytes))?;
            ok(isa::or_r64_r64(&mut self.code, to, SPARE))?;
            return ok(isa::bsf_r64_r64(&mut self.code, to, to));
        }
        let c = &mut self.code;
        ok(isa::bsf_r64_r64(c, SPARE, to))?;
        ok(isa::mov_r32_u32(c, to, 64))?;
        ok(isa::cmovcc_r64_r64(c, Cc::NE, to, SPARE))
    }

    fn ones(&mut self, to: Gpr, _: u8) -> Result {
        // Adds neighbours: first single bits, then pairs, then fours. The product adds the bytes.
        let other = Self::B.ints[0];
        let c = &mut self.code;
        ok(isa::mov_r64_r64(c, other, to))?;
        ok(isa::shr_r64_u6(c, other, 1))?;
        ok(isa::movabs_r64_i64(c, SPARE, 0x5555_5555_5555_5555))?;
        ok(isa::and_r64_r64(c, other, SPARE))?;
        ok(isa::sub_r64_r64(c, to, other))?;
        ok(isa::movabs_r64_i64(c, SPARE, 0x3333_3333_3333_3333))?;
        ok(isa::mov_r64_r64(c, other, to))?;
        ok(isa::and_r64_r64(c, to, SPARE))?;
        ok(isa::shr_r64_u6(c, other, 2))?;
        ok(isa::and_r64_r64(c, other, SPARE))?;
        ok(isa::add_r64_r64(c, to, other))?;
        ok(isa::mov_r64_r64(c, other, to))?;
        ok(isa::shr_r64_u6(c, other, 4))?;
        ok(isa::add_r64_r64(c, to, other))?;
        ok(isa::movabs_r64_i64(c, SPARE, 0x0f0f_0f0f_0f0f_0f0f))?;
        ok(isa::and_r64_r64(c, to, SPARE))?;
        ok(isa::movabs_r64_i64(c, SPARE, 0x0101_0101_0101_0101))?;
        ok(isa::imul_r64_r64(c, to, SPARE))?;
        ok(isa::shr_r64_u6(c, to, 56))
    }

    fn swap_bytes(&mut self, to: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            1 => Ok(()),
            2 => isa::rol_r16_u5(c, to, 8),
            4 => isa::bswap_r32(c, to),
            _ => isa::bswap_r64(c, to),
        })
    }

    fn reverse_bits(&mut self, to: Gpr, bytes: u8) -> Result {
        // Bytes first, then the halves of each byte, the pairs in those, and the bits in those.
        let other = Self::B.ints[0];
        let c = &mut self.code;
        ok(isa::bswap_r64(c, to))?;
        for (distance, mask) in [(4, 0x0f0f_0f0f_0f0f_0f0f), (2, 0x3333_3333_3333_3333), (1, 0x5555_5555_5555_5555)] {
            ok(isa::movabs_r64_i64(c, SPARE, mask))?;
            ok(isa::mov_r64_r64(c, other, to))?;
            ok(isa::shr_r64_u6(c, other, distance))?;
            ok(isa::and_r64_r64(c, other, SPARE))?;
            ok(isa::and_r64_r64(c, to, SPARE))?;
            ok(isa::shl_r64_u6(c, to, distance))?;
            ok(isa::or_r64_r64(c, to, other))?;
        }
        self.binary_constant(Op::Shr, to, 64 - 8 * u64::from(bytes), 8, false)
    }

    // ------------------------------------------------ floats

    fn load_float(&mut self, to: Xmm, at: Mem<Gpr>, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            4 => isa::movss_x_m32(c, to, address(at)),
            8 => isa::movsd_x_m64(c, to, address(at)),
            16 => isa::movups_x_m128(c, to, address(at)),
            _ => return Err(Skip("a float of 16 or 128 bits")),
        })
    }

    fn store_float(&mut self, at: Mem<Gpr>, from: Xmm, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            4 => isa::movss_m32_x(c, address(at), from),
            8 => isa::movsd_m64_x(c, address(at), from),
            16 => isa::movups_m128_x(c, address(at), from),
            _ => return Err(Skip("a float of 16 or 128 bits")),
        })
    }

    fn float_bits(&mut self, to: Xmm, from: Gpr, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match bytes {
            4 => isa::movd_x_r32(c, to, from),
            8 => isa::movq_x_r64(c, to, from),
            _ => return Err(Skip("a float of 16 or 128 bits")),
        })
    }

    fn float(&mut self, op: FloatOp, to: Xmm, by: Xmm, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(match (op, bytes) {
            (FloatOp::Add, 4) => isa::addss_x_x(c, to, by),
            (FloatOp::Add, _) => isa::addsd_x_x(c, to, by),
            (FloatOp::Sub, 4) => isa::subss_x_x(c, to, by),
            (FloatOp::Sub, _) => isa::subsd_x_x(c, to, by),
            (FloatOp::Mul, 4) => isa::mulss_x_x(c, to, by),
            (FloatOp::Mul, _) => isa::mulsd_x_x(c, to, by),
            (FloatOp::Div, 4) => isa::divss_x_x(c, to, by),
            (FloatOp::Div, _) => isa::divsd_x_x(c, to, by),
        })
    }

    fn float_compare(&mut self, cond: Cond, to: Gpr, a: Xmm, b: Xmm, bytes: u8) -> Result {
        // If a NaN takes part, the carry, zero and parity flags are all set. "Above" and "above or equal" are false then.
        let (cc, a, b) = match cond {
            Cond::Gt => (Cc::A, a, b),
            Cond::Ge => (Cc::AE, a, b),
            Cond::Lt => (Cc::A, b, a),
            Cond::Le => (Cc::AE, b, a),
            Cond::Eq => (Cc::E, a, b),
            Cond::Ne => (Cc::NE, a, b),
            _ => return Err(Skip("a comparison that floats do not have")),
        };
        self.compare_floats(a, b, bytes)?;
        let c = &mut self.code;
        ok(isa::setcc_r8(c, cc, to))?;
        if cc == Cc::E {
            ok(isa::setcc_r8(c, Cc::NP, SPARE))?;
            ok(isa::and_r8_r8(c, to, SPARE))?;
        } else if cc == Cc::NE {
            ok(isa::setcc_r8(c, Cc::P, SPARE))?;
            ok(isa::or_r8_r8(c, to, SPARE))?;
        }
        ok(isa::movzx_r32_r8(c, to, to))
    }

    fn float_resize(&mut self, to: Xmm, from: Xmm, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 4 { isa::cvtsd2ss_x_x(c, to, from) } else { isa::cvtss2sd_x_x(c, to, from) })
    }

    fn float_root(&mut self, to: Xmm, bytes: u8) -> Result {
        let c = &mut self.code;
        ok(if bytes == 4 { isa::sqrtss_x_x(c, to, to) } else { isa::sqrtsd_x_x(c, to, to) })
    }

    fn float_to_int(&mut self, to: Gpr, from: Xmm, float: u8, bytes: u8, signed: bool) -> Result {
        let (limit, other) = (xmm(3), Self::B.ints[0]);
        let bits = 8 * u32::from(bytes);
        self.truncate(to, from, float)?;
        if !signed && bytes == 8 {
            // The instruction knows only signed integers, so the upper half takes a detour below it.
            let shifted = xmm(4);
            self.float_constant(limit, 2f64.powi(63), float)?;
            ok(isa::movaps_x_x(&mut self.code, shifted, from))?;
            self.float(FloatOp::Sub, shifted, limit, float)?;
            self.truncate(other, shifted, float)?;
            self.constant(SPARE, 1 << 63)?;
            ok(isa::xor_r64_r64(&mut self.code, other, SPARE))?;
            self.compare_floats(from, limit, float)?;
            ok(isa::cmovcc_r64_r64(&mut self.code, Cc::AE, to, other))?;
        }
        let (low, high) = if signed {
            (-2f64.powi(bits as i32 - 1), 2f64.powi(bits as i32 - 1))
        } else {
            (0.0, 2f64.powi(bits as i32))
        };
        let least = if signed { (-1i64 << (bits - 1)) as u64 } else { 0 };
        let most = u64::MAX >> (64 - bits + u32::from(signed));
        self.float_constant(limit, low, float)?;
        self.constant(other, least)?;
        self.compare_floats(limit, from, float)?;
        ok(isa::cmovcc_r64_r64(&mut self.code, Cc::A, to, other))?;
        self.float_constant(limit, high, float)?;
        self.constant(other, most)?;
        self.compare_floats(from, limit, float)?;
        ok(isa::cmovcc_r64_r64(&mut self.code, Cc::AE, to, other))?;
        self.constant(other, 0)?;
        self.compare_floats(from, from, float)?;
        ok(isa::cmovcc_r64_r64(&mut self.code, Cc::P, to, other))
    }

    fn int_to_float(&mut self, to: Xmm, from: Gpr, float: u8, bytes: u8, signed: bool) -> Result {
        let convert = |machine: &mut Self| {
            let c = &mut machine.code;
            ok(if float == 4 { isa::cvtsi2ss_x_r64(c, to, from) } else { isa::cvtsi2sd_x_r64(c, to, from) })
        };
        // The instruction leaves the upper part of the register alone. This frees it from what was there.
        ok(isa::xorps_x_x(&mut self.code, to, to))?;
        if signed || bytes < 8 {
            return convert(self);
        }
        let (large, done) = (self.label(), self.label());
        ok(isa::test_r64_r64(&mut self.code, from, from))?;
        self.jump_if(Cond::Lt, large)?;
        convert(self)?;
        self.jump(done)?;
        self.bind(large);
        // Half of it, with the lost bit kept for rounding, and then twice that.
        let c = &mut self.code;
        ok(isa::mov_r64_r64(c, SPARE, from))?;
        ok(isa::shr_r64_u6(c, from, 1))?;
        ok(isa::and_r32_i8(c, SPARE, 1))?;
        ok(isa::or_r64_r64(c, from, SPARE))?;
        convert(self)?;
        self.float(FloatOp::Add, to, to, float)?;
        self.bind(done);
        Ok(())
    }

    // ------------------------------------------------ memory

    fn copy_memory(&mut self, to: Mem<Gpr>, from: Mem<Gpr>, size: u64) -> Result {
        if to == from {
            return Ok(());
        }
        if size <= 128 {
            return self.copy_small(to, from, size);
        }
        let whole = size & !31;
        self.count(whole, 32, |machine| {
            machine.copy_step(to, from, 16)?;
            machine.copy_step(to.plus(16)?, from.plus(16)?, 16)
        })?;
        if whole < size {
            let last = (size - 32) as i64;
            self.copy_small(to.plus(last)?, from.plus(last)?, 32)?;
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
            let to = at.plus(unit as i64)?;
            self.count(done, step, |machine| machine.copy_step(to, at, step))?;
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
        if bytes > 8 {
            return Err(Skip("an atomic operation on 128 bits"));
        }
        self.load(to, Mem { base: at, offset: 0 }, bytes, false)
    }

    fn atomic_store(&mut self, at: Gpr, from: Gpr, bytes: u8) -> Result {
        self.swap(Address::base(at, 0), from, bytes)
    }

    fn atomic(&mut self, op: Atomic, to: Gpr, at: Gpr, with: Gpr, bytes: u8) -> Result {
        match op {
            Atomic::Swap => {
                self.swap(Address::base(at, 0), with, bytes)?;
                self.copy(to, with)
            }
            Atomic::Add | Atomic::Sub => {
                if op == Atomic::Sub {
                    self.negate(with, 8)?;
                }
                let (c, at) = (&mut self.code, Address::base(at, 0));
                ok(match bytes {
                    1 => isa::lock_xadd_m8_r8(c, at, with),
                    2 => isa::lock_xadd_m16_r16(c, at, with),
                    4 => isa::lock_xadd_m32_r32(c, at, with),
                    8 => isa::lock_xadd_m64_r64(c, at, with),
                    _ => return Err(Skip("an atomic operation on 128 bits")),
                })?;
                self.copy(to, with)
            }
            Atomic::And | Atomic::Or | Atomic::Xor => {
                if to != Gpr::RAX || at == SPARE {
                    return Err(Skip("an atomic operation in other registers"));
                }
                self.exchange_loop(op, at, with, bytes)
            }
        }
    }

    fn atomic_exchange(&mut self, at: Gpr, expected: Gpr, new: Gpr, bytes: u8) -> Result<Cond> {
        if expected != Gpr::RAX {
            return Err(Skip("an atomic operation in other registers"));
        }
        self.compare_exchange(at, new, bytes)?;
        Ok(Cond::Eq)
    }

    fn fence(&mut self) -> Result {
        ok(isa::mfence(&mut self.code))
    }

    fn pause(&mut self) -> Result {
        ok(isa::pause(&mut self.code))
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
        ok(isa::jmp_rel32(&mut self.code, 0))?;
        self.jumps.push((self.here() - 4, to));
        Ok(())
    }

    fn jump_if(&mut self, cond: Cond, to: Label) -> Result {
        ok(isa::jcc_rel32(&mut self.code, cc(cond), 0))?;
        self.jumps.push((self.here() - 4, to));
        Ok(())
    }

    fn call(&mut self, to: Symbol, floats: Option<u8>) -> Result {
        if let Some(floats) = floats {
            self.constant(Gpr::RAX, floats.into())?;
        }
        ok(isa::call_rel32(&mut self.code, 0))?;
        self.relocate(RelocationKind::X64Call, to, -4);
        Ok(())
    }

    fn call_register(&mut self, to: Gpr) -> Result {
        ok(isa::call_r64(&mut self.code, to))
    }

    fn call_memory(&mut self, at: Mem<Gpr>) -> Result {
        ok(isa::call_m64(&mut self.code, address(at)))
    }

    fn trap(&mut self) -> Result {
        ok(isa::ud2(&mut self.code))
    }
}
