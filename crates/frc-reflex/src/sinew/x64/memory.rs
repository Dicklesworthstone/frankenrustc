//! Memory that is copied, filled and compared. A few bytes, if their number is known here, take a few instructions, and
//! the C library does the rest.

use super::*;

/// The most steps that are written one after the other.
const STEPS: u32 = 8;

/// How many bytes such an operation takes, if it needs no call.
pub(super) fn small(body: &Body, inst: &Inst) -> Option<u32> {
    let known = |value: u32| {
        let inst = body.inst(Value(value));
        (inst.op == Op::Const).then(|| inst.bits())
    };
    let size = u32::try_from(known(inst.words[2])?).ok()?;
    let most = match inst.op {
        Op::Copy => 16 * STEPS,
        // In one step, so that everything is read before anything is written.
        Op::Move if size.is_power_of_two() => 16,
        Op::Fill if known(inst.words[1])? == 0 => 16 * STEPS,
        Op::Fill => 8 * STEPS,
        _ => 0,
    };
    (size <= most).then_some(size)
}

/// Where steps begin and how many bytes they take, so that they cover so many bytes and no others. Some may overlap.
fn steps(size: u32, largest: u32) -> impl Iterator<Item = (u32, u32)> {
    let mut done = 0;
    std::iter::from_fn(move || {
        let left = size - done;
        let enough = left.next_power_of_two().min(largest);
        let bytes = if enough <= size { enough } else { enough / 2 };
        let at = done.min(size - bytes);
        done = at + bytes;
        (left > 0).then_some((at, bytes))
    })
}

fn further(from: Reached, by: u32) -> Result<Reached> {
    Ok(Reached { offset: from.offset.checked_add_unsigned(by).ok_or(FAR)?, ..from })
}

impl Walk64<'_, '_> {
    pub(super) fn copy(&mut self, inst: &Inst) -> Result {
        let [to, from, size, _] = inst.words;
        match small(self.body, inst) {
            Some(size) => {
                let to = self.reach(self.one(to), 0)?;
                let from = self.reach(self.one(from), 0)?;
                self.copy_steps(to, from, size)
            }
            None if inst.op == Op::Copy => self.memory("memcpy", [to, from, size], &[]),
            None => self.memory("memmove", [to, from, size], &[]),
        }
    }

    /// Copies so many bytes through registers that never hold a piece.
    pub(super) fn copy_steps(&mut self, to: Reached, from: Reached, size: u32) -> Result {
        let through = xmm(SPARE_VECTOR);
        for (at, bytes) in steps(size, 16) {
            self.target.access(further(from, at)?, |c, at| match bytes {
                16 => isa::movups_x_m128(c, through, at),
                8 => isa::mov_r64_m64(c, SPARE, at),
                4 => isa::mov_r32_m32(c, SPARE, at),
                2 => isa::movzx_r32_m16(c, SPARE, at),
                _ => isa::movzx_r32_m8(c, SPARE, at),
            })?;
            self.write_step(further(to, at)?, bytes)?;
        }
        Ok(())
    }

    fn write_step(&mut self, to: Reached, bytes: u32) -> Result {
        self.target.access(to, |c, at| match bytes {
            16 => isa::movups_m128_x(c, at, xmm(SPARE_VECTOR)),
            8 => isa::mov_m64_r64(c, at, SPARE),
            4 => isa::mov_m32_r32(c, at, SPARE),
            2 => isa::mov_m16_r16(c, at, SPARE),
            _ => isa::mov_m8_r8(c, at, SPARE),
        })
    }

    pub(super) fn fill_memory(&mut self, inst: &Inst) -> Result {
        let [to, byte, size, _] = inst.words;
        let Some(size) = small(self.body, inst) else { return self.memory("memset", [to, byte, size], &[]) };
        let byte = self.body.inst(Value(byte)).bits() as u8;
        let largest = if byte == 0 { 16 } else { 8 };
        let to = self.reach(self.one(to), 0)?;
        if steps(size, largest).any(|(_, bytes)| bytes == 16) {
            self.target.number(Class::Vector, SPARE_VECTOR, 0)?;
        }
        if steps(size, largest).any(|(_, bytes)| bytes < 16) {
            self.target.number(Class::General, SPARE.number(), u64::from_ne_bytes([byte; 8]))?;
        }
        steps(size, largest).try_for_each(|(at, bytes)| self.write_step(further(to, at)?, bytes))
    }

    pub(super) fn compare_memory(&mut self, result: &[u32], inst: &Inst) -> Result {
        let [one, other, size, _] = inst.words;
        if small(self.body, inst).is_some() {
            // Nothing is equal to nothing.
            let to = self.define(result[0])?;
            return self.target.number(Class::General, to, 0);
        }
        self.memory("memcmp", [one, other, size], result)
    }
}

#[test]
fn steps_cover_all_bytes_and_no_others() {
    for largest in [8, 16] {
        for size in 0..=16 * STEPS {
            let mut covered = 0;
            for (at, bytes) in steps(size, largest) {
                assert!(bytes.is_power_of_two() && bytes <= largest && at <= covered && at + bytes > covered);
                covered = at + bytes;
            }
            assert_eq!(covered, size);
            assert!(steps(size, largest).count() as u32 <= size.div_ceil(largest).max(2), "{size}");
        }
    }
}
