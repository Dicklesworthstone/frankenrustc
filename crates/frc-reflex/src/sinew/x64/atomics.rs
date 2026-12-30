//! Memory that several threads use at the same time, and memory that each of them has for itself.
//!
//! Plain loads and stores of up to 8 bytes happen at once, and all threads see those of one thread in the order in which
//! they were made. Only a load may come before an earlier store of the same thread to another place. So nothing but a
//! sequential store or fence takes more than any other load or store. An instruction that reads and writes happens at
//! once if it has the prefix `lock`, which `xchg` does not need, and nothing passes it.

use super::*;

type OnMemory<By> = [fn(&mut Code, Mem, By) -> std::result::Result<(), Refused>; 4];

/// For operations without a result: the instructions that take a register and a number.
fn locked(op: Op) -> Option<(OnMemory<Gpr>, OnMemory<i64>)> {
    macro_rules! of {
        ($($r:ident)+, $($i:ident)+) => { Some(([$(isa::$r),+], [$(isa::$i),+])) };
    }
    match op {
        Op::AtomicAdd => of!(lock_add_m8_r8 lock_add_m16_r16 lock_add_m32_r32 lock_add_m64_r64,
                             lock_add_m8_i8 lock_add_m16_i16 lock_add_m32_i32 lock_add_m64_i32),
        Op::AtomicSub => of!(lock_sub_m8_r8 lock_sub_m16_r16 lock_sub_m32_r32 lock_sub_m64_r64,
                             lock_sub_m8_i8 lock_sub_m16_i16 lock_sub_m32_i32 lock_sub_m64_i32),
        Op::AtomicAnd => of!(lock_and_m8_r8 lock_and_m16_r16 lock_and_m32_r32 lock_and_m64_r64,
                             lock_and_m8_i8 lock_and_m16_i16 lock_and_m32_i32 lock_and_m64_i32),
        Op::AtomicOr => of!(lock_or_m8_r8 lock_or_m16_r16 lock_or_m32_r32 lock_or_m64_r64,
                            lock_or_m8_i8 lock_or_m16_i16 lock_or_m32_i32 lock_or_m64_i32),
        Op::AtomicXor => of!(lock_xor_m8_r8 lock_xor_m16_r16 lock_xor_m32_r32 lock_xor_m64_r64,
                             lock_xor_m8_i8 lock_xor_m16_i16 lock_xor_m32_i32 lock_xor_m64_i32),
        _ => None,
    }
}

const EXCHANGE: OnMemory<Gpr> = [isa::xchg_m8_r8, isa::xchg_m16_r16, isa::xchg_m32_r32, isa::xchg_m64_r64];
const ADD: OnMemory<Gpr> =
    [isa::lock_xadd_m8_r8, isa::lock_xadd_m16_r16, isa::lock_xadd_m32_r32, isa::lock_xadd_m64_r64];
const COMPARE: OnMemory<Gpr> =
    [isa::lock_cmpxchg_m8_r8, isa::lock_cmpxchg_m16_r16, isa::lock_cmpxchg_m32_r32, isa::lock_cmpxchg_m64_r64];

impl Walk64<'_, '_> {
    pub(super) fn atomic_load(&mut self, result: &[u32], a: u32, at: Value) -> Result {
        // Two loads may find halves of different values.
        self.whole(at.0)?;
        self.load(result, a, 0)
    }

    pub(super) fn atomic_store(&mut self, inst: &Inst) -> Result {
        let [a, b, ..] = inst.words;
        self.whole(b)?;
        if inst.flags.only(Flags::ORDER) == Flags::SEQUENTIAL {
            // A load behind this one waits until everybody sees it.
            self.bring(self.one(b), SPARE.number())?;
            return self.with_spare(EXCHANGE, a, b);
        }
        self.store(a, b, 0)
    }

    /// An instruction on the memory at `a`, with the spare register. The size is that of `b`.
    fn with_spare(&mut self, all: OnMemory<Gpr>, a: u32, b: u32) -> Result {
        let write = all[self.bytes(b).trailing_zeros() as usize];
        let at = self.reach(self.one(a), 0)?;
        self.target.access(at, |c, at| write(c, at, SPARE))?;
        self.unlock();
        Ok(())
    }

    /// The operations that give back what was there before.
    pub(super) fn atomic_change(&mut self, result: u32, inst: &Inst) -> Result {
        let [a, b, ..] = inst.words;
        self.whole(b)?;
        let bytes = self.bytes(b);
        let by = self.one(b);
        let is_wanted = self.piece(result).uses != 0;
        if let (Some((with_register, with_number)), false) = (locked(inst.op), is_wanted) {
            return match self.known(by, bytes).filter(|_| !self.is_link(a)) {
                Some(number) => {
                    let write = with_number[bytes.trailing_zeros() as usize];
                    let at = self.reach(self.one(a), 0)?;
                    self.target.access(at, |c, at| write(c, at, number.into()))
                }
                None => {
                    self.bring(by, SPARE.number())?;
                    self.with_spare(with_register, a, b)
                }
            };
        }
        match inst.op {
            Op::AtomicSwap => {
                self.bring(by, SPARE.number())?;
                self.with_spare(EXCHANGE, a, b)?;
            }
            Op::AtomicAdd | Op::AtomicSub => {
                self.bring(by, SPARE.number())?;
                if inst.op == Op::AtomicSub {
                    ok(isa::neg_r64(self.target.code(), SPARE))?;
                }
                self.with_spare(ADD, a, b)?;
            }
            _ => return self.atomic_loop(result, inst),
        }
        if is_wanted {
            let to = gpr(self.define(result)?);
            ok(isa::mov_r64_r64(self.target.code(), to, SPARE))?;
        }
        Ok(())
    }

    /// Computes what has to be there from what is there, and starts again if somebody has changed that in the meantime.
    fn atomic_loop(&mut self, result: u32, inst: &Inst) -> Result {
        let [a, b, ..] = inst.words;
        let bytes = self.bytes(b);
        let size = bytes.trailing_zeros() as usize;
        let signed = inst.flags.has(Flags::SIGNED);
        self.claim(RAX)?;
        // The other one is right if the comparison says so.
        let chosen = match (inst.op, signed) {
            (Op::AtomicMin, true) => Some(Cond::G),
            (Op::AtomicMin, false) => Some(Cond::A),
            (Op::AtomicMax, true) => Some(Cond::L),
            (Op::AtomicMax, false) => Some(Cond::B),
            _ => None,
        };
        let wide = bytes.max(4);
        let by = match chosen {
            Some(_) => Operand::Register(gpr(self.need(self.one(b))?)),
            None => self.operand(self.one(b), wide)?,
        };
        let at = self.reach(self.one(a), 0)?;
        self.target.access(at, |c, at| match bytes {
            1 => isa::movzx_r32_m8(c, Gpr::RAX, at),
            2 => isa::movzx_r32_m16(c, Gpr::RAX, at),
            4 => isa::mov_r32_m32(c, Gpr::RAX, at),
            _ => isa::mov_r64_m64(c, Gpr::RAX, at),
        })?;
        let again = self.target.label();
        self.target.bind(again);
        let c = self.target.code();
        ok(isa::mov_r64_r64(c, SPARE, Gpr::RAX))?;
        match (inst.op, chosen, by) {
            (_, Some(cond), Operand::Register(by)) => {
                two(c, Two::Compare, bytes, SPARE, Operand::Register(by))?;
                ok(isa::cmovcc_r64_r64(c, cond, SPARE, by))?;
            }
            (Op::AtomicAnd, ..) => two(c, Two::And, wide, SPARE, by)?,
            (Op::AtomicNand, ..) => {
                two(c, Two::And, wide, SPARE, by)?;
                ok(isa::not_r64(c, SPARE))?;
            }
            (Op::AtomicOr, ..) => two(c, Two::Or, wide, SPARE, by)?,
            (Op::AtomicXor, ..) => two(c, Two::Xor, wide, SPARE, by)?,
            _ => return Err(Skip(inst.op.row().name)),
        }
        self.target.access(at, |c, at| COMPARE[size](c, at, SPARE))?;
        self.target.jump_one(Cond::NE, again)?;
        self.put(result, RAX);
        Ok(())
    }

    /// The value before, and whether it was the expected one.
    pub(super) fn atomic_compare_swap(&mut self, result: &[u32], inst: &Inst) -> Result {
        let [a, b, c, _] = inst.words;
        self.whole(b)?;
        let &[before, is_done] = result else { return Err(Skip("an operation without its results")) };
        let write = COMPARE[self.bytes(b).trailing_zeros() as usize];
        let [a, expected, new] = [a, b, c].map(|value| self.one(value));
        let again = self.plan.takes(a, expected) || self.plan.takes(new, expected);
        self.claim_with(RAX, expected, again)?;
        let new = gpr(self.need(new)?);
        let at = self.reach(a, 0)?;
        self.target.access(at, |c, at| write(c, at, new))?;
        self.put(before, RAX);
        self.flags = Some((is_done, Test::One(Cond::E)));
        Ok(())
    }

    /// The address of this thread's own variable. The first word of its memory holds the address of that memory.
    pub(super) fn thread_local(&mut self, result: u32, link: Link) -> Result {
        let (to, distance) = self.target.links.thread_local(link);
        let own = Mem::absolute(0).in_segment(Segment::Fs);
        let note = |the: &mut X64<'_>, back, kind, addend| {
            let at = the.here() - back;
            the.relocations.push(Relocation { at, kind, to, addend });
        };
        if distance == Distance::Loaded {
            // The linker knows exactly these two instructions. The function leaves all other registers alone.
            self.claim(RAX)?;
            ok(isa::lea_r64_mem(self.target.code(), Gpr::RAX, Mem::rip(0)))?;
            note(&mut self.target, 4, RelocationKind::X64ThreadLocalFinder, -4);
            note(&mut self.target, 0, RelocationKind::X64ThreadLocalFind, 0);
            ok(isa::call_m64(self.target.code(), Mem::base(Gpr::RAX, 0)))?;
            ok(isa::add_r64_m64(self.target.code(), Gpr::RAX, own))?;
            self.put(result, RAX);
            return Ok(());
        }
        let register = gpr(self.define(result)?);
        ok(isa::mov_r64_m64(self.target.code(), register, own))?;
        if distance == Distance::Here {
            ok(isa::add_r64_i32(self.target.code(), register, 0))?;
            note(&mut self.target, 4, RelocationKind::X64ThreadLocal, 0);
        } else {
            ok(isa::add_r64_m64(self.target.code(), register, Mem::rip(0)))?;
            note(&mut self.target, 4, RelocationKind::X64ThreadLocalTable, -4);
        }
        Ok(())
    }

    pub(super) fn fence(&mut self, inst: &Inst) -> Result {
        let is_strong = inst.flags.only(Flags::ORDER) == Flags::SEQUENTIAL && !inst.flags.has(Flags::ONE_THREAD);
        // For the others it is enough that no code moves across them, and here none does.
        if is_strong { ok(isa::mfence(self.target.code())) } else { Ok(()) }
    }
}
