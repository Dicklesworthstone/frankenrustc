//! Where values are while code is written: in registers as long as there are any, and in the frame from then on.
//!
//! A piece that an instruction computes is in a register, or it has been stored to a place in the frame that belongs to it
//! for as long as it lives. Numbers and addresses are never stored, but made again. The first edge to a block decides
//! which registers its values are in when it begins, and every other edge moves them there.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use frc_sinew::{Block, Body};

use super::plan::{Address, Base, Class, FRAME_ALIGN, How, NONE, Piece, Plan, params};
use crate::machine::{Result, Skip};

/// A register, by its number: those for integers and addresses from 0, those for floats and vectors from 32.
pub type Register = u8;
/// Registers, one bit for each.
pub type Set = u64;

const NO_REGISTER: Register = u8::MAX;
const GENERAL: Set = 0xffff_ffff;

pub fn bit(register: Register) -> Set {
    1 << register
}

fn each(mut set: Set) -> impl Iterator<Item = Register> {
    std::iter::from_fn(move || {
        let register = set.trailing_zeros() as Register;
        set &= set.wrapping_sub(1);
        (register < 64).then_some(register)
    })
}

/// What a processor has to do for the walk. None of this may change the outcome of a comparison.
pub trait Target {
    /// The outcome of a comparison that is still in the flags.
    type Outcome: Copy;

    /// Registers that a callee gives back as it found them.
    const SAVED: Set;

    fn copy(&mut self, class: Class, to: Register, from: Register) -> Result;
    /// From or to a place in the frame, by its distance from the frame pointer.
    fn load(&mut self, class: Class, bytes: u8, to: Register, from: i32) -> Result;
    fn store(&mut self, class: Class, bytes: u8, to: i32, from: Register) -> Result;
    fn number(&mut self, class: Class, to: Register, number: u64) -> Result;
    /// Puts an address into a register. `base` and `index` are the registers of its pieces.
    fn address(&mut self, to: Register, address: Reached) -> Result;
    /// 0 or 1.
    fn outcome(&mut self, to: Register, outcome: Self::Outcome) -> Result;
    /// A register that never holds a piece.
    fn spare(class: Class) -> Register;
}

/// An address whose pieces are in registers, so that an instruction can take it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Reached {
    pub base: Start,
    /// A register and 1, 2, 4 or 8.
    pub index: Option<(Register, u8)>,
    pub offset: i32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Start {
    Nothing,
    Register(Register),
    /// The frame pointer.
    Frame,
    Link(u32),
    Table(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Register(Register),
    /// In the frame, by the distance from the frame pointer.
    Frame(i32),
    /// Not what is there, but the address of that place. Nothing can move to it.
    Near(i32),
    /// Nowhere. This piece is a number or an address that takes no register to make.
    Made(u32),
}

#[derive(Clone, Copy, Debug)]
pub struct Move {
    pub to: Place,
    pub from: Place,
    pub class: Class,
    pub bytes: u8,
}

/// Where a piece is. If it is in no register, it is in the frame.
#[derive(Clone, Copy, Debug)]
struct Home {
    register: Register,
    /// 0 if it has no place there yet.
    frame: i32,
}

/// A piece that is in a register when a block begins.
#[derive(Clone, Copy, Debug)]
struct Held {
    piece: u32,
    register: Register,
    /// Whether it is nowhere else.
    alone: bool,
}

pub struct Walk<'b, T: Target> {
    pub body: &'b Body,
    pub plan: &'b Plan,
    pub target: T,
    /// The instruction for which code is being written.
    pub now: u32,
    /// The registers that may hold pieces.
    allowed: Set,
    /// Those that ever did, so that the function can give them back.
    pub touched: Set,
    /// A comparison whose outcome is only in the flags so far.
    pub flags: Option<(u32, T::Outcome)>,
    homes: Vec<Home>,
    /// What is in each register that is `taken`.
    held: [u32; 64],
    taken: Set,
    /// Registers with a piece that is nowhere else.
    alone: Set,
    /// Registers that the present instruction needs as they are.
    locked: Set,
    /// Others that it has read.
    read: Set,
    /// How blocks begin that an edge leads to already, as parts of `states`.
    entries: Vec<Option<(u32, u32)>>,
    states: Vec<Held>,
    pub moves: Vec<Move>,
    /// Addresses that were put into the frame only for the edges here.
    lent: Vec<u32>,
    pub frame: Frame,
    /// Where the slots of the body are, see [`Frame::room`].
    pub slots: Vec<i32>,
}

/// The part of the frame below the frame pointer.
#[derive(Default)]
pub struct Frame {
    pub depth: u32,
    /// Free places, with 8 and with 16 bytes.
    free: [Vec<i32>; 2],
    /// Until which instruction a place is needed.
    ends: BinaryHeap<Reverse<(u32, i32, bool)>>,
}

impl Frame {
    /// A new place. No code runs into it, so frames may not become so large that a distance does not fit. If the place needs
    /// more than the alignment of the frame, it begins at the first multiple in here, and there is room for that.
    pub fn room(&mut self, bytes: u64, align: u64) -> Result<i32> {
        let bytes = bytes.checked_add(align.saturating_sub(FRAME_ALIGN));
        let depth = bytes.and_then(|bytes| bytes.checked_add(self.depth.into()));
        match depth.and_then(|depth| depth.checked_next_multiple_of(align.min(FRAME_ALIGN))) {
            Some(depth @ ..=0x4000_0000) => {
                self.depth = depth as u32;
                Ok(-(depth as i32))
            }
            _ => Err(Skip("a frame of more than 1 GiB")),
        }
    }

    /// A place for a piece that is needed until `last`.
    fn place(&mut self, now: u32, last: u32, is_wide: bool) -> Result<i32> {
        while let Some(&Reverse((end, at, is_wide))) = self.ends.peek().filter(|end| end.0.0 < now) {
            debug_assert!(end < now);
            self.ends.pop();
            self.free[usize::from(is_wide)].push(at);
        }
        let at = match self.free[usize::from(is_wide)].pop() {
            Some(at) => at,
            None => {
                let bytes = if is_wide { 16 } else { 8 };
                self.room(bytes, bytes)?
            }
        };
        self.ends.push(Reverse((last, at, is_wide)));
        Ok(at)
    }
}

const NOWHERE: Skip = Skip("a value that is in no register and not in the frame");
const TOO_FEW: Skip = Skip("too few registers for an instruction");

impl<'b, T: Target> Walk<'b, T> {
    pub fn new(body: &'b Body, plan: &'b Plan, target: T, allowed: Set) -> Result<Walk<'b, T>> {
        let mut frame = Frame::default();
        let slots = body.slots.iter().map(|slot| frame.room(slot.size.max(1), slot.align)).collect::<Result<_>>()?;
        Ok(Walk {
            body,
            plan,
            target,
            now: 0,
            allowed,
            touched: 0,
            flags: None,
            homes: vec![Home { register: NO_REGISTER, frame: 0 }; plan.pieces.len()],
            held: [NONE; 64],
            taken: 0,
            alone: 0,
            locked: 0,
            read: 0,
            entries: vec![None; body.blocks.len()],
            states: Vec::new(),
            moves: Vec::new(),
            lent: Vec::new(),
            frame,
            slots,
        })
    }

    pub fn piece(&self, piece: u32) -> &'b Piece {
        &self.plan.pieces[piece as usize]
    }

    /// The registers for pieces of a class.
    fn class(&self, class: Class) -> Set {
        self.allowed
            & match class {
                Class::General => GENERAL,
                Class::Vector => !GENERAL,
            }
    }

    // ---------------------------------------------------------------- one instruction

    /// Whether nothing needs the piece after this instruction.
    pub fn ends(&self, piece: u32) -> bool {
        self.piece(piece).last <= self.now
    }

    /// Puts a piece into a register, where it stays until [`Walk::finish`].
    pub fn need(&mut self, piece: u32) -> Result<Register> {
        self.settle_piece(piece)?;
        let home = self.homes[piece as usize];
        if home.register != NO_REGISTER {
            self.locked |= bit(home.register);
            return Ok(home.register);
        }
        let before = self.locked;
        // The registers from which it is made are needed first, and may be used by others afterwards.
        let reached = self.pieces_of_address(piece)?;
        let to = self.free(piece)?;
        self.make(piece, to, reached)?;
        self.set(to, piece, false);
        self.lock_only(before | bit(to));
        Ok(to)
    }

    /// Everything else that was locked has been read.
    pub fn lock_only(&mut self, registers: Set) {
        self.read |= self.locked & !registers;
        self.locked = registers;
    }

    /// The code so far has read all that it needs from registers, or has written its results to them. So others may have
    /// them, although the instruction goes on.
    pub fn unlock(&mut self) {
        self.lock_only(0);
    }

    /// Whatever this locks is locked only until it ends.
    pub fn briefly(&mut self, what: impl FnOnce(&mut Self) -> Result) -> Result {
        let before = self.locked;
        what(self)?;
        self.lock_only(before);
        Ok(())
    }

    /// A free register for the result `piece`, which the code that follows has to fill.
    pub fn define(&mut self, piece: u32) -> Result<Register> {
        let to = self.free(piece)?;
        self.set(to, piece, true);
        self.locked |= bit(to);
        Ok(to)
    }

    /// Registers for the result `piece` and for `from`, for one instruction that reads the second before it writes the
    /// first. They are the same if nothing else needs `from`.
    pub fn follow(&mut self, piece: u32, from: u32) -> Result<(Register, Register)> {
        let before = self.locked;
        let register = self.need(from)?;
        let is_same_class = self.piece(piece).class == self.piece(from).class;
        if self.ends(from) && is_same_class && before & bit(register) == 0 {
            self.release(register);
            self.set(register, piece, true);
            return Ok((register, register));
        }
        Ok((self.define(piece)?, register))
    }

    /// A register for the result `piece` that has the value of `from` and may be changed.
    pub fn renew(&mut self, piece: u32, from: u32) -> Result<Register> {
        self.settle_piece(from)?;
        let home = self.homes[from as usize];
        if home.register != NO_REGISTER && self.ends(from) && self.locked & bit(home.register) == 0 {
            self.release(home.register);
            self.set(home.register, piece, true);
            self.locked |= bit(home.register);
            return Ok(home.register);
        }
        if home.register != NO_REGISTER {
            self.locked |= bit(home.register);
        }
        let before = self.locked;
        let reached = self.pieces_of_address(from)?;
        let to = self.free(piece)?;
        self.make(from, to, reached)?;
        self.set(to, piece, true);
        self.lock_only(before | bit(to));
        Ok(to)
    }

    /// The registers that hold a piece.
    pub fn taken(&self) -> Set {
        self.taken
    }

    /// Takes a certain register for the present instruction, whatever is in it now. An instruction claims registers
    /// before it needs any others.
    pub fn claim(&mut self, register: Register) -> Result {
        debug_assert!(self.locked & bit(register) == 0);
        self.clear(register)?;
        self.touched |= bit(register);
        self.locked |= bit(register);
        Ok(())
    }

    /// Puts the value of a piece into a certain register, which the instruction may change. `again` if the instruction needs
    /// the piece once more after that.
    pub fn claim_with(&mut self, register: Register, piece: u32, again: bool) -> Result {
        debug_assert!(self.locked & bit(register) == 0);
        self.settle_piece(piece)?;
        let home = self.homes[piece as usize].register;
        if home != NO_REGISTER {
            self.read |= bit(home);
        }
        if home == register {
            if again || !self.ends(piece) {
                // The value goes elsewhere, and stays here as well.
                self.clear(register)?;
            } else {
                self.release(register);
            }
            self.locked |= bit(register);
            return Ok(());
        }
        self.claim(register)?;
        self.bring(piece, register)?;
        let home = self.homes[piece as usize].register;
        if home != NO_REGISTER && !again && self.ends(piece) && self.locked & bit(home) == 0 {
            // Otherwise the next one that is claimed might be this one, and the value would move for nothing.
            self.release(home);
        }
        Ok(())
    }

    /// Copies a piece into a register that the present instruction may change: one that it has claimed, or one that never
    /// holds pieces.
    pub fn bring(&mut self, piece: u32, to: Register) -> Result {
        self.settle_piece(piece)?;
        let home = self.homes[piece as usize].register;
        if home != NO_REGISTER {
            self.read |= bit(home);
        }
        let before = self.locked;
        let reached = self.pieces_of_address(piece)?;
        self.make(piece, to, reached)?;
        self.lock_only(before);
        Ok(())
    }

    /// The result `piece` is in a register that was claimed.
    pub fn put(&mut self, piece: u32, register: Register) {
        debug_assert!(self.locked & bit(register) != 0 && self.taken & bit(register) == 0);
        self.set(register, piece, true);
    }

    /// A register for the present instruction alone, of the kind that the piece `like` takes.
    pub fn scratch(&mut self, like: u32) -> Result<Register> {
        let register = self.free(like)?;
        self.touched |= bit(register);
        self.locked |= bit(register);
        Ok(register)
    }

    /// The address in a piece, with its pieces in registers, for an instruction that takes it apart itself.
    pub fn reach(&mut self, piece: u32, offset: i32) -> Result<Reached> {
        let alone = |base, offset| Reached { base, index: None, offset };
        if self.homes[piece as usize].register == NO_REGISTER {
            match self.piece(piece).how {
                How::Number(number) => {
                    if let Ok(offset) = i32::try_from((number as i64).wrapping_add(i64::from(offset))) {
                        return Ok(alone(Start::Nothing, offset));
                    }
                }
                How::Address(n) => {
                    let address = self.plan.addresses[n as usize];
                    if let (Some(offset), false) =
                        (address.offset.checked_add(offset), matches!(address.base, Base::Table(_)))
                    {
                        return self.reach_address(Address { offset, ..address });
                    }
                }
                How::Computed => {}
            }
        }
        Ok(alone(Start::Register(self.need(piece)?), offset))
    }

    fn reach_address(&mut self, address: Address) -> Result<Reached> {
        let mut offset = address.offset;
        let base = match address.base {
            Base::Nothing => Start::Nothing,
            Base::Piece(base) => Start::Register(self.need(base)?),
            Base::Slot(slot) => {
                offset = offset.checked_add(self.slots[slot as usize]).ok_or(Skip("an offset beyond 2 GiB"))?;
                Start::Frame
            }
            Base::Link(link) => Start::Link(link),
            Base::Table(link) => Start::Table(link),
        };
        let index = match address.index {
            NONE => None,
            index => Some((self.need(index)?, address.scale)),
        };
        Ok(Reached { base, index, offset })
    }

    /// If a piece is an address that is in no register, the registers from which it is made.
    fn pieces_of_address(&mut self, piece: u32) -> Result<Option<Reached>> {
        let home = self.homes[piece as usize];
        match self.piece(piece).how {
            How::Address(n) if home.register == NO_REGISTER && home.frame == 0 => {
                self.reach_address(self.plan.addresses[n as usize]).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// Writes the value of a piece into a register, whoever that belongs to.
    fn make(&mut self, piece: u32, to: Register, reached: Option<Reached>) -> Result {
        let Piece { how, class, bytes, .. } = *self.piece(piece);
        let home = self.homes[piece as usize];
        if home.register != NO_REGISTER {
            return self.target.copy(class, to, home.register);
        }
        if home.frame != 0 {
            return self.target.load(class, bytes, to, home.frame);
        }
        match (how, reached) {
            (How::Number(number), _) => self.target.number(class, to, number),
            (_, Some(reached)) => self.target.address(to, reached),
            _ => Err(NOWHERE),
        }
    }

    /// The outcome of a comparison goes from the flags to a register, if something still needs it. The code that follows
    /// may change the flags.
    pub fn settle(&mut self) -> Result {
        let Some((piece, outcome)) = self.flags else { return Ok(()) };
        if self.piece(piece).last >= self.now {
            let to = self.free(piece)?;
            self.target.outcome(to, outcome)?;
            self.set(to, piece, true);
        }
        self.flags = None;
        Ok(())
    }

    /// The same, if this piece is the outcome.
    fn settle_piece(&mut self, piece: u32) -> Result {
        if self.flags.is_some_and(|(flag, _)| flag == piece) { self.settle() } else { Ok(()) }
    }

    /// The present instruction is written. Whatever it needed may leave its register, and is gone if nothing needs it.
    pub fn finish(&mut self) {
        let used = std::mem::take(&mut self.locked) | std::mem::take(&mut self.read);
        for register in each(used & self.taken) {
            if self.ends(self.held[register as usize]) {
                self.release(register);
            }
        }
    }

    // ---------------------------------------------------------------- registers

    fn set(&mut self, register: Register, piece: u32, alone: bool) {
        debug_assert!(self.taken & bit(register) == 0);
        self.touched |= bit(register);
        self.taken |= bit(register);
        self.held[register as usize] = piece;
        self.homes[piece as usize].register = register;
        if alone && self.piece(piece).how == How::Computed {
            self.alone |= bit(register);
        }
    }

    fn release(&mut self, register: Register) {
        self.homes[self.held[register as usize] as usize].register = NO_REGISTER;
        self.taken &= !bit(register);
        self.alone &= !bit(register);
    }

    /// The best of these registers for a piece. There is at least one.
    fn best(&self, open: Set, piece: u32) -> Register {
        // What lives through a call has to be stored, unless it is in a register that the callee gives back. Those cost
        // something as well, so nobody else takes them first.
        let first = if self.plan.outlives_a_call(piece) { T::SAVED } else { !T::SAVED };
        (if open & first != 0 { open & first } else { open }).trailing_zeros() as Register
    }

    /// Finds a register for a piece, and stores what is in it if there is no other way.
    fn free(&mut self, piece: u32) -> Result<Register> {
        let among = self.class(self.piece(piece).class) & !self.locked;
        let open = among & !self.taken;
        if open != 0 {
            return Ok(self.best(open, piece));
        }
        let mut found = None;
        for register in each(among) {
            let last = self.piece(self.held[register as usize]).last;
            if last < self.now {
                found = Some((0, register));
                break;
            }
            // What is needed furthest away goes first, and rather something that need not be stored.
            let distance = u64::from(last - self.now + 1) * if self.alone & bit(register) != 0 { 1 } else { 2 };
            if found.is_none_or(|(most, _)| distance > most) {
                found = Some((distance, register));
            }
        }
        let (_, register) = found.ok_or(TOO_FEW)?;
        self.give_up(register)?;
        Ok(register)
    }

    /// Takes the piece out of a register. If it is needed later, it is in the frame from now on.
    fn give_up(&mut self, register: Register) -> Result {
        let piece = self.held[register as usize];
        if self.alone & bit(register) != 0 && self.piece(piece).last >= self.now {
            let to = self.place_in_frame(piece)?;
            let Piece { class, bytes, .. } = *self.piece(piece);
            self.target.store(class, bytes, to, register)?;
        }
        self.release(register);
        Ok(())
    }

    /// Makes a certain register free. The piece in it goes to another one if there is one.
    fn clear(&mut self, register: Register) -> Result {
        if self.taken & bit(register) == 0 {
            return Ok(());
        }
        let piece = self.held[register as usize];
        let the = self.piece(piece);
        let open = self.class(the.class) & !self.taken & !self.locked;
        if the.last < self.now || the.how != How::Computed && self.plan.registers(piece) == 0 || open == 0 {
            return self.give_up(register);
        }
        let to = self.best(open, piece);
        self.target.copy(the.class, to, register)?;
        let alone = self.alone & bit(register) != 0;
        self.release(register);
        self.set(to, piece, alone);
        Ok(())
    }

    /// Stores what is needed by the instruction `from` or further down and is in one of these registers, because a callee
    /// may change them. The registers keep what is in them.
    pub fn store_all(&mut self, among: Set, from: u32) -> Result {
        for register in each(self.alone & among) {
            // What the present instruction makes is no use to whoever comes after a panic in it.
            let the = self.piece(self.held[register as usize]);
            if the.last >= from && the.made < self.now {
                self.save(register)?;
            }
        }
        Ok(())
    }

    /// Stores the piece in a register, which keeps it.
    fn save(&mut self, register: Register) -> Result {
        let piece = self.held[register as usize];
        let to = self.place_in_frame(piece)?;
        let Piece { class, bytes, .. } = *self.piece(piece);
        self.target.store(class, bytes, to, register)?;
        self.alone &= !bit(register);
        Ok(())
    }

    /// Makes sure that these pieces are still somewhere when a callee has changed all registers that it may.
    pub fn hold(&mut self, pieces: &[u32]) -> Result {
        for &piece in pieces {
            let register = self.homes[piece as usize].register;
            if self.plan.registers(piece) != 0 {
                self.briefly(|walk| {
                    let register = walk.need(piece)?;
                    walk.lend(piece, register)
                })?;
            } else if register != NO_REGISTER && self.alone & !T::SAVED & bit(register) != 0 {
                self.save(register)?;
            }
        }
        Ok(())
    }

    /// Stores an address to a place in the frame, for the present instruction.
    fn lend(&mut self, piece: u32, register: Register) -> Result {
        if self.homes[piece as usize].frame == 0 {
            let to = self.frame.place(self.now, self.now, false)?;
            self.target.store(Class::General, 8, to, register)?;
            self.homes[piece as usize].frame = to;
            self.lent.push(piece);
        }
        Ok(())
    }

    /// Writes code for a way that never comes back here. After it, everything is where it was before.
    pub fn dead_end(&mut self, write: impl FnOnce(&mut Self) -> Result) -> Result {
        let before = (self.held, self.taken, self.alone, self.locked, self.read);
        let lent = self.lent.len();
        write(self)?;
        for piece in self.lent.drain(lent..) {
            self.homes[piece as usize].frame = 0;
        }
        for register in each(self.taken) {
            self.homes[self.held[register as usize] as usize].register = NO_REGISTER;
        }
        (self.held, self.taken, self.alone, self.locked, self.read) = before;
        for register in each(self.taken) {
            self.homes[self.held[register as usize] as usize].register = register;
        }
        Ok(())
    }

    /// Nothing is in these registers any more. What is needed later has been stored.
    pub fn forget(&mut self, among: Set) {
        for register in each(self.taken & among) {
            self.release(register);
        }
        self.locked &= !among;
    }

    /// 8 bytes in the frame that nothing else uses during this instruction.
    pub fn place_for_now(&mut self) -> Result<i32> {
        self.frame.place(self.now, self.now, false)
    }

    fn place_in_frame(&mut self, piece: u32) -> Result<i32> {
        let home = self.homes[piece as usize].frame;
        if home != 0 {
            return Ok(home);
        }
        let the = self.piece(piece);
        let at = self.frame.place(self.now, the.last, the.bytes == 16)?;
        self.homes[piece as usize].frame = at;
        Ok(at)
    }

    // ---------------------------------------------------------------- moves

    /// Where a piece is right now.
    pub fn place(&self, piece: u32) -> Option<Place> {
        let home = self.homes[piece as usize];
        if home.register != NO_REGISTER {
            Some(Place::Register(home.register))
        } else if home.frame != 0 {
            Some(Place::Frame(home.frame))
        } else {
            (self.piece(piece).how != How::Computed).then_some(Place::Made(piece))
        }
    }

    /// Makes sure that pieces can be moved together: an address that takes registers to make is made now.
    pub fn prepare(&mut self, pieces: &[u32]) -> Result {
        for &piece in pieces {
            self.settle_piece(piece)?;
            if self.plan.registers(piece) == 0 {
                continue;
            }
            let register = self.need(piece)?;
            // Making the next one can take three registers.
            if (self.class(Class::General) & !self.locked).count_ones() < 3 {
                self.lend(piece, register)?;
                self.release(register);
                self.locked &= !bit(register);
            }
        }
        Ok(())
    }

    /// Takes back the places in the frame that [`Walk::prepare`] and [`Walk::hold`] used.
    pub fn take_back(&mut self) {
        for piece in self.lent.drain(..) {
            self.homes[piece as usize].frame = 0;
        }
    }

    /// A move for each of these pieces to its place, if it is not there yet.
    pub fn moves_to(&mut self, pieces: &[u32], places: &[Place]) -> Result {
        debug_assert_eq!(pieces.len(), places.len());
        for (&piece, &to) in pieces.iter().zip(places) {
            let from = self.place(piece).ok_or(NOWHERE)?;
            self.moves_push(to, from, piece);
        }
        Ok(())
    }

    fn moves_push(&mut self, to: Place, from: Place, piece: u32) {
        if to != from {
            let Piece { class, bytes, .. } = *self.piece(piece);
            self.moves.push(Move { to, from, class, bytes });
        }
    }

    /// Writes the code for moves that happen at the same time. No register changes its owner by that.
    pub fn go(&mut self, moves: &mut Vec<Move>) -> Result {
        // What has been put aside, so that something else could take its place.
        let mut aside = None;
        let is_made = |one: &Move| matches!(one.from, Place::Made(_) | Place::Near(_));
        loop {
            let mut at = 0;
            let mut changed = false;
            while let Some(&one) = moves.get(at) {
                // Numbers and addresses come last, since nobody waits for them.
                if is_made(&one) || moves.iter().any(|other| other.from == one.to) {
                    at += 1;
                    continue;
                }
                self.one_move(one, aside)?;
                moves.swap_remove(at);
                if let Some(class) = aside
                    && !moves.iter().any(|other| other.from == Place::Register(T::spare(class)))
                {
                    aside = None;
                }
                changed = true;
            }
            if changed {
                continue;
            }
            // Every place that is left is needed as it is by another move, so they go around in circles.
            let Some(&one) = moves.iter().find(|one| !is_made(one)) else { break };
            debug_assert!(aside.is_none());
            // Whoever reads this place knows what is in it.
            let reader = *moves.iter().find(|other| other.from == one.to).unwrap_or(&one);
            let spare = Place::Register(T::spare(reader.class));
            self.one_move(Move { to: spare, ..reader }, None)?;
            moves.iter_mut().filter(|other| other.from == one.to).for_each(|other| other.from = spare);
            aside = Some(reader.class);
        }
        for one in moves.drain(..) {
            let to = match one.to {
                Place::Register(to) => to,
                _ => T::spare(one.class),
            };
            match one.from {
                Place::Near(at) => {
                    self.target.address(to, Reached { base: Start::Frame, index: None, offset: at })?;
                }
                Place::Made(piece) => {
                    let reached = match self.piece(piece).how {
                        How::Address(n) => Some(self.reach_address(self.plan.addresses[n as usize])?),
                        _ => None,
                    };
                    self.make(piece, to, reached)?;
                }
                _ => continue,
            }
            self.one_move(Move { from: Place::Register(to), ..one }, None)?;
        }
        Ok(())
    }

    fn one_move(&mut self, one: Move, aside: Option<Class>) -> Result {
        let Move { to, from, class, bytes } = one;
        // A register for floats keeps 16 bytes only if somebody needs them.
        let whole = if class == Class::General { 8 } else { bytes };
        let target = &mut self.target;
        match (to, from) {
            (to, from) if to == from => Ok(()),
            (Place::Register(to), Place::Register(from)) => target.copy(class, to, from),
            (Place::Register(to), Place::Frame(from)) => target.load(class, whole, to, from),
            (Place::Frame(to), Place::Register(from)) => target.store(class, whole, to, from),
            (Place::Frame(to), Place::Frame(from)) => {
                // Not through the register where something has been put aside.
                let through = match aside {
                    Some(Class::Vector) => Class::General,
                    Some(Class::General) => Class::Vector,
                    None => class,
                };
                let steps = if whole == 16 && through == Class::General { 2 } else { 1 };
                for step in 0..steps {
                    let (further, bytes) = (8 * step, if steps == 2 { 8 } else { whole });
                    let spare = T::spare(through);
                    target.load(through, bytes, spare, from + further)?;
                    target.store(through, bytes, to + further, spare)?;
                }
                Ok(())
            }
            (_, Place::Made(_) | Place::Near(_)) | (Place::Made(_) | Place::Near(_), _) => Err(NOWHERE),
        }
    }

    // ---------------------------------------------------------------- edges

    /// Collects the moves for an edge from here to a block, with these arguments. If the edge is the first one, it
    /// decides where values are when the block begins.
    pub fn lead(&mut self, to: Block, args: &[u32]) -> Result {
        let first = self.body.blocks[to.index()].first;
        // The pieces of the block's arguments have numbers in a row.
        let own = params(self.body, to).flat_map(|value| self.plan.of(value)).next().copied().unwrap_or(0);
        let plan = self.plan;
        let is_needed_there = |piece: u32| {
            let the = &plan.pieces[piece as usize];
            the.uses > 0 && the.made < first && the.last >= first && the.how == How::Computed
        };
        let Some((from, end)) = self.entries[to.index()] else {
            let keep = if self.plan.calls_in_loop(first) == Some(true) { T::SAVED } else { !0 };
            let from = self.states.len() as u32;
            let mut full = 0;
            for register in each(self.taken) {
                let piece = self.held[register as usize];
                let alone = self.alone & bit(register) != 0;
                if !is_needed_there(piece) {
                    continue;
                }
                if keep & bit(register) != 0 {
                    self.states.push(Held { piece, register, alone });
                    full |= bit(register);
                } else if alone {
                    let to = self.place_in_frame(piece)?;
                    self.moves_push(Place::Frame(to), Place::Register(register), piece);
                }
            }
            for (piece, &arg) in (own..).zip(args) {
                let the = self.piece(piece);
                if the.uses == 0 {
                    continue;
                }
                let from = self.place(arg).ok_or(NOWHERE)?;
                let among = self.class(the.class) & !full;
                let to = match from {
                    Place::Register(register) if among & bit(register) != 0 => Place::Register(register),
                    _ if among == 0 => Place::Frame(self.place_in_frame(piece)?),
                    // Rather one that is free already, so that the moves do not wait for each other.
                    _ if among & !self.taken != 0 => Place::Register(self.best(among & !self.taken, piece)),
                    _ => Place::Register(self.best(among, piece)),
                };
                if let Place::Register(register) = to {
                    self.states.push(Held { piece, register, alone: true });
                    full |= bit(register);
                    self.touched |= bit(register);
                }
                self.moves_push(to, from, piece);
            }
            self.entries[to.index()] = Some((from, self.states.len() as u32));
            return Ok(());
        };

        let held = from as usize..end as usize;
        for n in held.clone() {
            let Held { piece, register, alone } = self.states[n];
            if let Some(&arg) = piece.checked_sub(own).and_then(|n| args.get(n as usize)) {
                let from = self.place(arg).ok_or(NOWHERE)?;
                self.moves_push(Place::Register(register), from, piece);
                continue;
            }
            // If the value does not exist on this way, the block does not need it, although it looked like that.
            let Some(from) = self.place(piece) else { continue };
            self.moves_push(Place::Register(register), from, piece);
            if let (false, Place::Register(from)) = (alone, from)
                && self.alone & bit(from) != 0
            {
                if first > self.now {
                    // The block is not written yet, so it can still learn that the value is not in the frame.
                    self.states[n].alone = true;
                } else {
                    let to = self.place_in_frame(piece)?;
                    self.moves_push(Place::Frame(to), Place::Register(from), piece);
                }
            }
        }
        for (piece, &arg) in (own..).zip(args) {
            if self.piece(piece).uses == 0 || self.states[held.clone()].iter().any(|held| held.piece == piece) {
                continue;
            }
            let from = self.place(arg).ok_or(NOWHERE)?;
            let to = self.place_in_frame(piece)?;
            self.moves_push(Place::Frame(to), from, piece);
        }
        for register in each(self.taken & self.alone) {
            let piece = self.held[register as usize];
            if is_needed_there(piece) && !self.states[held.clone()].iter().any(|held| held.piece == piece) {
                let to = self.place_in_frame(piece)?;
                self.moves_push(Place::Frame(to), Place::Register(register), piece);
            }
        }
        Ok(())
    }

    /// Goes on with a block. From here on, values are where the first edge to it has left them.
    pub fn enter(&mut self, block: Block) -> Result {
        self.now = self.body.blocks[block.index()].first;
        for register in each(self.taken) {
            self.release(register);
        }
        self.unlock();
        self.read = 0;
        self.flags = None;
        // The plan counts on this order as well.
        let (from, end) = self.entries[block.index()].ok_or(Skip("a block that no block before it leads to"))?;
        for n in from as usize..end as usize {
            let Held { piece, register, alone } = self.states[n];
            self.set(register, piece, alone);
        }
        Ok(())
    }

    /// The function begins. Its arguments are at these places.
    pub fn arrive(&mut self, places: &[Place]) -> Result {
        let mut full = 0;
        let pieces: Vec<u32> = params(self.body, Block(0)).flat_map(|value| self.plan.of(value)).copied().collect();
        if pieces.len() != places.len() {
            return Err(Skip("a function with other arguments than its first block"));
        }
        let mut moves = std::mem::take(&mut self.moves);
        let mut found = Vec::with_capacity(pieces.len());
        for (&piece, &from) in pieces.iter().zip(places) {
            let the = self.piece(piece);
            if the.uses == 0 {
                continue;
            }
            let among = self.class(the.class) & !full;
            let to = match from {
                Place::Register(register)
                    if among & bit(register) != 0 && !(self.plan.outlives_a_call(piece) && among & T::SAVED != 0) =>
                {
                    from
                }
                _ if among == 0 => Place::Frame(self.place_in_frame(piece)?),
                _ => Place::Register(self.best(among, piece)),
            };
            if let Place::Register(register) = to {
                full |= bit(register);
                found.push((register, piece));
            }
            if to != from {
                moves.push(Move { to, from, class: the.class, bytes: the.bytes });
            }
        }
        self.go(&mut moves)?;
        self.moves = moves;
        for (register, piece) in found {
            self.set(register, piece, true);
        }
        Ok(())
    }
}
