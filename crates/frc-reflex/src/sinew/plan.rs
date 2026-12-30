//! What the walk over a body has to know before it writes the first instruction: where the loops are, which pieces a value
//! consists of, and where each of them is needed for the last time.
//!
//! A piece is what fits into one register. It lives from where it is made to where it is needed last, counted along the
//! instructions as they stand. What a loop needs from outside lives until the end of the loop, since the next round needs
//! it again. That is more than the exact answer, and it takes one look at each instruction.
//!
//! It holds because an edge from an earlier block leads to every block but the first. So nothing that is made further
//! down can be needed there, whichever way control came. The walk refuses bodies in another order.

use frc_sinew::ops::{Op, Word};
use frc_sinew::{
    Block, Body, Convention, Edge, Inst, Kind, Link, List, Panic, PanicData, Pass, Scalar, SlotData, Type, Value,
};

use crate::machine::{Result, Skip};

pub const NONE: u32 = u32::MAX;

/// Both ends of a frame are at a multiple of this.
pub const FRAME_ALIGN: u64 = 16;

/// Which registers a piece can be in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    General,
    Vector,
}

/// Where a piece comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    /// An instruction computes it once, so it has to be kept.
    Computed,
    /// It is this number. Bits above its size mean nothing.
    Number(u64),
    /// It is an address, which is made again wherever it is needed. An entry of [`Plan::addresses`].
    Address(u32),
}

#[derive(Clone, Copy, Debug)]
pub struct Piece {
    pub how: How,
    /// The instruction that makes it.
    pub made: u32,
    /// The last instruction that needs it, or the end of the last loop that does. `made` if nothing needs it.
    pub last: u32,
    pub uses: u32,
    pub class: Class,
    /// 1, 2, 4 or 8, and in a vector register also 16.
    pub bytes: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Base {
    Nothing,
    Piece(u32),
    Slot(u32),
    /// Something in the same output, by its number in the body.
    Link(u32),
    /// The entry of the linker's table that holds the address of something. Nothing can be added to it.
    Table(u32),
}

/// `base + index * scale + offset`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Address {
    pub base: Base,
    /// A piece, or [`NONE`].
    pub index: u32,
    /// 1, 2, 4 or 8.
    pub scale: u8,
    pub offset: i32,
}

/// The instructions from `first` to `end`, both included. Two loops are apart, or one contains the other.
#[derive(Clone, Copy, Debug)]
pub struct Loop {
    pub first: u32,
    pub end: u32,
    /// The next larger loop, or [`NONE`].
    pub outer: u32,
}

#[derive(Default)]
pub struct Plan {
    pub pieces: Vec<Piece>,
    pub addresses: Vec<Address>,
    /// The loops, in the order of their beginnings.
    pub loops: Vec<Loop>,
    /// Which part of `list` belongs to each value.
    values: Vec<(u32, u32)>,
    list: Vec<u32>,
    /// How many calls stand before each instruction, and before the end.
    calls: Vec<u32>,
    back: Vec<(u32, u32)>,
}

/// The pieces of a type.
pub fn shape(ty: Type, mut each: impl FnMut(Class, u8)) -> Result {
    let mut scalar = |of: Scalar| match of {
        Scalar::I128 => {
            each(Class::General, 8);
            each(Class::General, 8);
            Ok(())
        }
        Scalar::F16 | Scalar::F128 => Err(Skip("a float of 16 or 128 bits")),
        of if of.is_float() => {
            each(Class::Vector, of.bytes() as u8);
            Ok(())
        }
        of => {
            each(Class::General, of.bytes() as u8);
            Ok(())
        }
    };
    match ty.kind() {
        Kind::Nothing => Ok(()),
        Kind::Scalar(of) => scalar(of),
        Kind::Tuple { parts } => (0..parts).filter_map(|n| ty.part(n)?.as_scalar()).try_for_each(&mut scalar),
        // This is how LLVM lets it travel.
        Kind::Vector { of, lanes: 1 } => scalar(of),
        Kind::Vector { of, lanes } => {
            let mut left = of.bytes() * u64::from(lanes);
            if left > MOST_BYTES {
                return Err(Skip("a vector of more than 512 bytes"));
            }
            for bytes in [16, 8, 4, 2, 1] {
                while left >= bytes {
                    each(Class::Vector, bytes as u8);
                    left -= bytes;
                }
            }
            Ok(())
        }
        Kind::Generic(_) => Err(Skip("a type with parameters")),
    }
}

/// The largest vector that a processor of this kind has a register for has 64 bytes. All others are rare.
const MOST_BYTES: u64 = 512;

/// Whether a value of one type lies in the same pieces as one of the other type, which has as many bytes.
pub fn is_like(one: Type, other: Type) -> bool {
    let is_general = |ty: Type| ty.lane().is_some_and(|of| !of.is_float()) && ty.lanes().is_none_or(|lanes| lanes == 1);
    is_general(one) == is_general(other)
}

impl Plan {
    /// Looks at a body. `is_far` says of a link whether its address has to come from the linker's table, and `calls` of an
    /// instruction whether it takes all registers that a callee may use.
    pub fn fill(&mut self, body: &Body, is_far: impl Fn(Link) -> bool, calls: impl Fn(&Inst) -> bool) -> Result {
        let Plan { pieces, addresses, loops, values, list, calls: counts, back } = self;
        pieces.clear();
        addresses.clear();
        loops.clear();
        values.clear();
        list.clear();
        counts.clear();
        back.clear();
        self.find_loops(body);

        // The innermost loop here, and the next one to come.
        let (mut inside, mut next) = (NONE, 0);
        let mut count = 0;
        for (at, inst) in (0..).zip(&body.insts) {
            while inside != NONE && self.loops[inside as usize].end < at {
                inside = self.loops[inside as usize].outer;
            }
            if self.loops.get(next).is_some_and(|the| the.first == at) {
                inside = next as u32;
                next += 1;
            }
            self.calls.push(count);
            count += u32::from(calls(inst));

            let start = self.list.len() as u32;
            if !self.same(body, inst) {
                // Nobody computes something only to promise that it is true.
                for value in body.operands(inst).filter(|_| inst.op != Op::Assume).chain(hidden(body, inst)) {
                    let (from, to) = self.values[value.index()];
                    for n in from..to {
                        self.need(self.list[n as usize], at, inside);
                    }
                }
                self.keep(body, inst, at + 1);
                let how = self.again(inst, &body.slots, &is_far);
                shape(inst.ty, |class, bytes| {
                    self.list.push(self.pieces.len() as u32);
                    self.pieces.push(Piece { how: How::Computed, made: at, last: at, uses: 0, class, bytes });
                })?;
                match how {
                    How::Computed => {}
                    // Both halves of a number of 128 bits, or all parts of something undefined.
                    How::Number(_) => {
                        for (n, piece) in (0..).zip(&self.list[start as usize..]) {
                            self.pieces[*piece as usize].how = How::Number(inst.bits().unbounded_shr(64 * n) as u64);
                        }
                    }
                    How::Address(_) => self.pieces[self.list[start as usize] as usize].how = how,
                }
            }
            self.values.push((start, self.list.len() as u32));
        }
        self.calls.push(count);
        Ok(())
    }

    /// Finds the loops: whatever lies between an edge back and the block that it leads to.
    fn find_loops(&mut self, body: &Body) {
        let mut at = 0;
        while let Some(inst) = body.insts.get(at as usize) {
            let end = body.blocks[inst.block.index()].end - 1;
            for edge in body.edges(&body.insts[end as usize]) {
                let first = body.blocks[body.edge(edge).0.index()].first;
                if first <= at {
                    self.back.push((first, end));
                }
            }
            at = end + 1;
        }
        self.back.sort_unstable();
        // Those that are open where the next one begins.
        let mut open: Vec<u32> = Vec::new();
        for &(first, end) in &self.back {
            while open.last().is_some_and(|last| self.loops[*last as usize].end < first) {
                open.pop();
            }
            // Loops that overlap otherwise become one inside of the other.
            for outer in open.iter().rev().map(|outer| *outer as usize) {
                if self.loops[outer].end >= end {
                    break;
                }
                self.loops[outer].end = end;
            }
            if open.last().is_none_or(|last| self.loops[*last as usize].first != first) {
                let outer = open.last().copied().unwrap_or(NONE);
                open.push(self.loops.len() as u32);
                self.loops.push(Loop { first, end, outer });
            }
        }
    }

    /// If the result of an instruction is nothing but pieces that are there already, gives them to the result as well.
    fn same(&mut self, body: &Body, inst: &Inst) -> bool {
        let [a, b, ..] = inst.words;
        let part = |ty: Type, n: u32| match ty.part(n) {
            Some(Type::I128) => 2,
            _ => 1,
        };
        let (skip, count) = match inst.op {
            Op::Tuple => {
                for value in body.list(List(a)) {
                    let (from, to) = self.values[value.index()];
                    self.list.extend_from_within(from as usize..to as usize);
                }
                return true;
            }
            Op::Part => {
                let ty = body.inst(Value(a)).ty;
                ((0..b).map(|n| part(ty, n)).sum(), part(ty, b))
            }
            Op::Truncate if inst.ty.as_scalar().is_some_and(|to| to != Scalar::Bool) => {
                (0, if inst.ty == Type::I128 { 2 } else { 1 })
            }
            Op::Number | Op::Expose | Op::FromExposed if inst.ty.as_scalar().is_some() => (0, 1),
            Op::Opaque => (0, u32::MAX),
            Op::Bits => {
                if !is_like(body.inst(Value(a)).ty, inst.ty) {
                    return false;
                }
                (0, u32::MAX)
            }
            _ => return false,
        };
        let (from, to) = self.values[a as usize];
        let from = from + skip;
        self.list.extend_from_within(from as usize..from.saturating_add(count).min(to) as usize);
        true
    }

    /// Whether the result can be made again where it is needed, instead of being kept.
    fn again(&mut self, inst: &Inst, slots: &[SlotData], is_far: &impl Fn(Link) -> bool) -> How {
        let [a, b, c, d] = inst.words;
        let alone = |base, offset| Address { base, index: NONE, scale: 1, offset };
        if matches!(inst.op, Op::Const | Op::Undefined) {
            // The caller puts in the numbers. A value that is not defined may as well be zero.
            return How::Number(0);
        }
        if inst.ty != Type::ADDRESS {
            return How::Computed;
        }
        let address = match inst.op {
            Op::Slot if slots[a as usize].align <= FRAME_ALIGN => Some(alone(Base::Slot(a), b as i32)),
            Op::Link => match (is_far(Link(a)), i32::try_from(inst.long(1))) {
                (false, Ok(offset)) => Some(alone(Base::Link(a), offset)),
                (true, Ok(0)) => Some(alone(Base::Table(a), 0)),
                _ => None,
            },
            Op::Offset => self.further(self.one(Value(a)), Some(inst.long(1))),
            Op::Index => {
                let (base, index) = (self.one(Value(a)), self.one(Value(b)));
                match self.pieces[index as usize].how {
                    How::Number(times) => {
                        let bytes = (times as i64).wrapping_mul(i64::from(c)).wrapping_add(i64::from(d as i32));
                        self.further(base, Some(bytes))
                    }
                    _ if matches!(c, 1 | 2 | 4 | 8) => {
                        let base = self.further(base, Some(i64::from(d as i32))).filter(|address| {
                            address.index == NONE
                                && matches!(address.base, Base::Nothing | Base::Piece(_) | Base::Slot(_))
                        });
                        let base = base.unwrap_or(alone(Base::Piece(self.one(Value(a))), d as i32));
                        // An address that itself needs two registers would need three with this index.
                        let whole = match base.base {
                            Base::Piece(piece) => self.registers(piece) < 2,
                            _ => true,
                        };
                        whole.then_some(Address { index, scale: c as u8, ..base })
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        match address {
            Some(address) => {
                self.addresses.push(address);
                How::Address(self.addresses.len() as u32 - 1)
            }
            None => How::Computed,
        }
    }

    /// The address that is `bytes` behind the one in a piece, if the distance fits into an instruction.
    fn further(&self, piece: u32, bytes: Option<i64>) -> Option<Address> {
        let start = match self.pieces[piece as usize].how {
            How::Address(n) if !matches!(self.addresses[n as usize].base, Base::Table(_)) => self.addresses[n as usize],
            How::Number(number) => {
                let offset = i32::try_from(number as i64).ok()?;
                Address { base: Base::Nothing, index: NONE, scale: 1, offset }
            }
            _ => Address { base: Base::Piece(piece), index: NONE, scale: 1, offset: 0 },
        };
        let offset = i32::try_from(i64::from(start.offset).checked_add(bytes?)?).ok()?;
        Some(Address { offset, ..start })
    }

    /// How many registers it takes to make a piece.
    pub fn registers(&self, piece: u32) -> u32 {
        match self.pieces[piece as usize].how {
            How::Address(n) => {
                let address = self.addresses[n as usize];
                u32::from(matches!(address.base, Base::Piece(_))) + u32::from(address.index != NONE)
            }
            _ => 0,
        }
    }

    /// Whether a piece is this other one, or an address that is made from it.
    pub fn takes(&self, piece: u32, other: u32) -> bool {
        let How::Address(n) = self.pieces[piece as usize].how else { return piece == other };
        let Address { base, index, .. } = self.addresses[n as usize];
        let is_base = matches!(base, Base::Piece(base) if self.takes(base, other));
        piece == other || is_base || index != NONE && self.takes(index, other)
    }

    /// A piece is needed here, and with it whatever it takes to make it.
    fn need(&mut self, piece: u32, at: u32, inside: u32) {
        let the = &mut self.pieces[piece as usize];
        the.uses += 1;
        let (mut last, mut around) = (at, inside);
        while let Some(the_loop) = self.loops.get(around as usize).filter(|the_loop| the_loop.first > the.made) {
            (last, around) = (the_loop.end, the_loop.outer);
        }
        the.last = the.last.max(last);
        if let How::Address(n) = the.how {
            let Address { base, index, .. } = self.addresses[n as usize];
            if let Base::Piece(base) = base {
                self.need(base, at, inside);
            }
            if index != NONE {
                self.need(index, at, inside);
            }
        }
    }

    /// What comes after a panic in this instruction needs some of its operands once more. So they live until the next one,
    /// and no result takes their registers.
    fn keep(&mut self, body: &Body, inst: &Inst, last: u32) {
        let args = cold(inst).into_iter().flat_map(|edge| body.edge(edge).1);
        let [_, data, handler, _] = inst.words;
        let caught = [data, handler].into_iter().filter(|_| inst.op == Op::Catch).map(Value);
        for value in args.chain(caught) {
            let (from, to) = self.values[value.index()];
            for n in from..to {
                self.keep_piece(self.list[n as usize], last);
            }
        }
    }

    fn keep_piece(&mut self, piece: u32, last: u32) {
        let the = &mut self.pieces[piece as usize];
        the.last = the.last.max(last);
        if let How::Address(n) = the.how {
            let Address { base, index, .. } = self.addresses[n as usize];
            if let Base::Piece(base) = base {
                self.keep_piece(base, last);
            }
            if index != NONE {
                self.keep_piece(index, last);
            }
        }
    }

    /// The pieces of a value.
    pub fn of(&self, value: Value) -> &[u32] {
        let (from, to) = self.values[value.index()];
        &self.list[from as usize..to as usize]
    }

    /// The piece of a value that has only one.
    pub fn one(&self, value: Value) -> u32 {
        self.list[self.values[value.index()].0 as usize]
    }

    /// Whether there is a call between where a piece is made and where it is needed last.
    pub fn outlives_a_call(&self, piece: u32) -> bool {
        let Piece { made, last, .. } = self.pieces[piece as usize];
        last > made && self.calls[last as usize] > self.calls[made as usize + 1]
    }

    /// Whether there is a call in the loop that begins with this instruction. `None` if none begins there.
    pub fn calls_in_loop(&self, first: u32) -> Option<bool> {
        let at = self.loops.binary_search_by_key(&first, |the| the.first).ok()?;
        let Loop { first, end, .. } = self.loops[at];
        Some(self.calls[end as usize + 1] > self.calls[first as usize])
    }
}

/// Where a panic in a call or a check leads to, if this function has something to clean up then.
pub fn cold(inst: &Inst) -> Option<Edge> {
    let at = inst.op.row().words.iter().position(|word| *word == Word::Cold)?;
    Some(inst.words[at]).filter(|edge| *edge != NONE).map(Edge)
}

/// What a check calls if it fails, and the place in the source if that is an argument of this function.
pub fn failure(body: &Body, inst: &Inst) -> Option<(PanicData, Option<Value>)> {
    let at = inst.op.row().words.iter().position(|word| *word == Word::Panic)?;
    let panic = body.panic(Panic(inst.words[at]));
    let place = if panic.place.is_none() { params(body, Block(0)).last() } else { None };
    Some((panic, place))
}

/// An argument of the function that an instruction needs without naming it: where the caller stands in the source, for a
/// check that fails, or the address of the result, which a C function returns as well.
pub fn hidden(body: &Body, inst: &Inst) -> Option<Value> {
    if inst.op != Op::Return {
        return failure(body, inst)?.1;
    }
    let signature = body.signature(body.signature?);
    let at = signature.params.iter().position(|(_, pass)| *pass == Pass::Result)?; // ubs:ignore - no secret
    if signature.convention == Convention::C { params(body, Block(0)).nth(at) } else { None }
}

/// The arguments of a block, by the instructions that stand for them.
pub fn params(body: &Body, block: Block) -> impl Iterator<Item = Value> {
    body.block(block).take_while(|(_, inst)| inst.op == Op::Param).map(|(value, _)| value)
}
