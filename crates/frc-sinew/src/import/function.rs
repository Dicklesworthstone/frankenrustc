//! One function: its blocks, places, values and statements.
//!
//! The decisions follow `compiler/rustc_codegen_ssa/src/mir/mod.rs`, `compiler/rustc_codegen_ssa/src/mir/operand.rs`,
//! `compiler/rustc_codegen_ssa/src/mir/place.rs`, `compiler/rustc_codegen_ssa/src/mir/rvalue.rs`,
//! `compiler/rustc_codegen_ssa/src/mir/statement.rs` and `compiler/rustc_codegen_ssa/src/size_of_val.rs` of `rustc` at
//! 6f5af70d5 (MIT or Apache-2.0).

use frc_export as x;
use frc_export::{AllocId, InstId, Operand, Projection, Rvalue, SpanId, StatementKind, TyId};

use super::locals::Kind;
use super::program::{Part, Program, Read, Shape};
use super::{Import, Result, Scratch, Source, Target, missing};
use crate::body::{Block, Builder, NONE, Slot, SlotData, State, Value, mask};
use crate::ops::{Flags, Op};
use crate::types::{Scalar, Type};

/// A value while the instructions are written that use it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Held {
    /// It has no bytes.
    Nothing,
    One(Value),
    Two(Value, Value),
    /// It is in memory. Only for types that no register holds.
    At(Spot),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Base {
    Slot(Slot),
    Address(Value),
}

/// A place in memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Spot {
    pub base: Base,
    pub offset: i64,
    /// The length or the vtable, if the type has no size of its own.
    pub meta: Option<Value>,
    /// What the address is certainly a multiple of.
    pub align: u64,
    /// Whether nobody ever changes it.
    pub fixed: bool,
    pub ty: TyId,
}

impl Spot {
    /// What lies `offset` bytes further on.
    pub fn plus(self, offset: u64, ty: TyId) -> Spot {
        Spot { offset: self.offset + offset as i64, align: restrict(self.align, offset), ty, meta: None, ..self }
    }
}

/// Where a local is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Home {
    /// Its definition is still to come.
    Pending,
    Value(Held),
    Memory(Spot),
}

/// Where a result goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Into {
    Local(x::Local),
    Memory(Spot),
}

/// What marks a value as one of a variant.
enum Tag {
    /// The variant needs no mark.
    None,
    /// No value of this variant can exist.
    Never,
    Is {
        offset: u64,
        ty: Type,
        bits: u128,
    },
}

/// The alignment of an address that lies `offset` bytes behind one that has this alignment.
pub(super) fn restrict(align: u64, offset: u64) -> u64 {
    if offset == 0 { align } else { align.min(1 << offset.trailing_zeros()) }
}

pub(super) struct Function<'w, 'f, 'a> {
    pub s: Source<'f, 'a>,
    pub p: &'f Program<'a>,
    pub b: Builder,
    pub w: &'w mut Scratch,
    places: Vec<(SpanId, x::Scope)>,
    /// The block that is being written, and whether it runs while the stack is unwound.
    block: Block,
    pub cleanup: bool,
    /// From where the function was called, if it wants to know.
    pub location: Option<Value>,
    pub abort: Option<InstId>,
    /// Blocks that nothing reaches: a normal one and a cleanup.
    never: [Option<Block>; 2],
    /// Cleanups that end the program, and the functions that they call for it.
    pub stops: Vec<(InstId, Block)>,
    /// The first place in the order whose block was announced since the present one began.
    earliest: usize,
}

pub(super) fn import(s: Source<'_, '_>, w: &mut Scratch, old: Import) -> Result<Import> {
    let Import { body, mut places, .. } = old;
    places.clear();
    let mut function = Function {
        s,
        p: s.p,
        b: Builder::reuse(body, State::Concrete),
        w,
        places,
        block: Block(0),
        cleanup: false,
        location: None,
        abort: None,
        never: [None; 2],
        stops: Vec::new(),
        earliest: usize::MAX,
    };
    function.whole()?;
    Ok(Import { body: function.b.finish(), places: function.places, abort: function.abort })
}

impl<'f> Function<'_, 'f, '_> {
    // ---------------------------------------------------------------- blocks

    fn whole(&mut self) -> Result {
        self.w.start(self.s.body.blocks.len());
        self.at(self.s.body.span, x::Scope(0));
        let entry = self.b.block(false);
        self.enter(entry);
        self.receive()?;
        for n in 0..self.w.homes.len() {
            if self.w.kinds[n] == Kind::Memory && self.w.homes[n] == Home::Pending {
                let spot = self.room(self.s.local_ty(x::Local(n as u32)))?;
                self.w.homes[n] = Home::Memory(spot);
            }
        }
        if self.w.flow.ways[0] == 0 {
            self.chain(x::Block(0))?;
        } else {
            // Nothing leads back to the first block of a body.
            let first = self.target(x::Block(0));
            self.b.jump(first, &[]);
        }
        self.rest(false)?;
        self.rest(true)
    }

    pub fn enter(&mut self, block: Block) {
        self.b.enter(block);
        self.block = block;
        self.cleanup = self.b.body().blocks[block.index()].cleanup;
    }

    /// The scope of the instructions that are being written.
    pub fn scope(&self) -> x::Scope {
        self.places.last().map_or(x::Scope(0), |(_, scope)| *scope)
    }

    /// Notes where the instructions from here on come from.
    fn at(&mut self, span: SpanId, scope: x::Scope) {
        if self.places.last() != Some(&(span, scope)) {
            self.places.push((span, scope));
        }
        self.b.at = self.places.len() as u32;
    }

    /// The new block for an old one, for an edge that leads there.
    pub fn target(&mut self, to: x::Block) -> Block {
        if self.s.filled.dead.contains(&to) {
            return self.never();
        }
        let known = self.w.blocks[to.index()];
        if known != NONE {
            return Block(known);
        }
        let cleanup = self.s.body.blocks[to.index()].cleanup;
        let new = self.b.block(cleanup);
        self.w.blocks[to.index()] = new.0;
        if cleanup == self.cleanup {
            self.earliest = self.earliest.min(self.w.flow.place(to));
        }
        new
    }

    /// A block that nothing reaches.
    pub fn never(&mut self) -> Block {
        let known = self.never[usize::from(self.cleanup)];
        known.unwrap_or_else(|| {
            let new = self.b.block(self.cleanup);
            self.never[usize::from(self.cleanup)] = Some(new);
            new
        })
    }

    /// Writes all blocks of one kind that something leads to.
    fn rest(&mut self, cleanup: bool) -> Result {
        self.cleanup = cleanup;
        let mut next = 0;
        while let Some(&block) = self.w.flow.order.get(next) {
            next += 1;
            let new = self.w.blocks[block as usize];
            if new == NONE || self.is_written(Block(new)) || self.s.body.blocks[block as usize].cleanup != cleanup {
                continue;
            }
            self.earliest = usize::MAX;
            self.enter(Block(new));
            self.chain(x::Block(block))?;
            // Fewer ways lead to a block than its place in the order takes into account, so it can be the turn of an
            // earlier one again.
            next = next.min(self.earliest);
        }
        if cleanup {
            for (inst, block) in std::mem::take(&mut self.stops) {
                self.enter(block);
                self.stop(inst)?;
            }
        }
        if let Some(block) = self.never[usize::from(cleanup)] {
            self.enter(block);
            self.unreachable();
        }
        Ok(())
    }

    fn is_written(&self, block: Block) -> bool {
        self.b.body().blocks[block.index()].end != 0
    }

    /// Writes a block, and those behind it that nothing else leads to.
    fn chain(&mut self, mut block: x::Block) -> Result {
        let body = self.s.body;
        loop {
            let data = &body.blocks[block.index()];
            for statement in &data.statements {
                self.at(statement.span, statement.scope);
                self.statement(&statement.kind)?;
            }
            self.at(data.end.span, data.end.scope);
            let Some(to) = self.end(&data.end)? else { return Ok(()) };
            let alone = self.w.flow.ways[to.index()] == 1 && self.w.blocks[to.index()] == NONE;
            if !alone || body.blocks[to.index()].cleanup != self.cleanup {
                let to = self.target(to);
                self.b.jump(to, &[]);
                return Ok(());
            }
            block = to;
        }
    }

    pub fn unreachable(&mut self) {
        self.b.push(Op::Unreachable, Flags::NONE, Type::NOTHING, [0; 4]);
    }

    /// Says that nothing gets here, without ending the block.
    pub fn impossible(&mut self) {
        let no = self.b.number(Type::BOOL, 0);
        self.b.one(Op::Assume, Flags::NONE, Type::NOTHING, no);
    }

    // ---------------------------------------------------------------- numbers and types

    pub fn ty(&self, value: Value) -> Type {
        self.b.body().inst(value).ty
    }

    /// The number that a value is in every run.
    pub fn known(&self, value: Value) -> Option<u128> {
        let inst = self.b.body().inst(value);
        (inst.op == Op::Const).then(|| inst.bits())
    }

    pub fn word(&mut self, number: u64) -> Value {
        self.b.number(Type::I64, number.into())
    }

    /// An `i64` times a constant, which does not exceed 64 bits.
    pub fn times(&mut self, value: Value, by: u64) -> Value {
        match (self.known(value), by) {
            (_, 1) => value,
            (Some(number), _) => self.word((number as u64).wrapping_mul(by)),
            _ => {
                let by = self.word(by);
                self.b.two(Op::Mul, Flags::NO_WRAP, Type::I64, value, by)
            }
        }
    }

    /// Turns integers, or lanes of them, into others that may have another size.
    pub fn resize(&mut self, value: Value, signed: bool, to: Type) -> Value {
        let from = self.ty(value);
        let bits = |ty: Type| ty.lane().map_or(0, |lane| if lane == Scalar::Bool { 1 } else { 8 * lane.bytes() });
        match bits(from).cmp(&bits(to)) {
            _ if from == to => value,
            std::cmp::Ordering::Less => {
                let flags = if signed && from.lane() != Some(Scalar::Bool) { Flags::SIGNED } else { Flags::NONE };
                self.b.one(Op::Extend, flags, to, value)
            }
            std::cmp::Ordering::Equal => self.b.one(Op::Bits, Flags::NONE, to, value),
            std::cmp::Ordering::Greater => self.b.one(Op::Truncate, Flags::NONE, to, value),
        }
    }

    /// The same bytes as a value of another type, if that has as many.
    pub fn convert(&mut self, value: Value, to: Type) -> Option<Value> {
        let from = self.ty(value);
        if from == to {
            return Some(value);
        }
        if from.bytes().is_none() || from.bytes() != to.bytes() {
            return None;
        }
        let mut value = value;
        if from == Type::BOOL {
            value = self.b.one(Op::Extend, Flags::NONE, Type::I8, value);
        }
        if to == Type::BOOL && self.ty(value) == Type::I8 {
            return Some(self.b.one(Op::Truncate, Flags::NONE, to, value));
        }
        Some(if self.ty(value) == to { value } else { self.b.one(Op::Bits, Flags::NONE, to, value) })
    }

    // ---------------------------------------------------------------- memory

    pub fn slot(&mut self, size: u64, align: u64) -> Slot {
        self.w.slots.push((NONE, Value(0)));
        self.b.slot(SlotData { ty: Type::NOTHING, size, align })
    }

    /// Memory for a value of this type.
    pub fn room(&mut self, ty: TyId) -> Result<Spot> {
        let layout = self.p.layout(ty)?;
        if !layout.sized {
            return Err(missing("a local without a size"));
        }
        Ok(self.larger_room(ty, layout.size, layout.align))
    }

    pub fn larger_room(&mut self, ty: TyId, size: u64, align: u64) -> Spot {
        Spot { base: Base::Slot(self.slot(size, align)), offset: 0, meta: None, align, fixed: false, ty }
    }

    fn base(&mut self, spot: Spot) -> Value {
        match spot.base {
            Base::Address(address) => address,
            Base::Slot(slot) => {
                let (block, value) = self.w.slots[slot.index()];
                if block == self.block.0 {
                    return value;
                }
                let value = self.b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot.0, 0, 0, 0]);
                self.w.slots[slot.index()] = (self.block.0, value);
                value
            }
        }
    }

    /// An address and a distance that memory operations can add themselves.
    fn access(&mut self, spot: Spot, more: u64) -> (Value, u32) {
        let spot = Spot { offset: spot.offset + more as i64, ..spot };
        match i32::try_from(spot.offset) {
            Ok(offset) => (self.base(spot), offset as u32),
            Err(_) => (self.address(spot), 0),
        }
    }

    pub fn address(&mut self, spot: Spot) -> Value {
        match (spot.base, i32::try_from(spot.offset)) {
            (_, Ok(0)) => self.base(spot),
            (Base::Slot(slot), Ok(offset)) => {
                self.b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot.0, offset as u32, 0, 0])
            }
            _ => {
                let base = self.base(spot);
                self.further(base, spot.offset, true)
            }
        }
    }

    /// The address so many bytes further on.
    fn further(&mut self, address: Value, offset: i64, in_bounds: bool) -> Value {
        if offset == 0 {
            return address;
        }
        let flags = if in_bounds { Flags::IN_BOUNDS } else { Flags::NONE };
        let bits = offset as u64;
        self.b.push(Op::Offset, flags, Type::ADDRESS, [address.0, bits as u32, (bits >> 32) as u32, 0])
    }

    /// Address `address + index * stride + offset`.
    pub fn index(&mut self, address: Value, index: Value, stride: u64, offset: i64, in_bounds: bool) -> Value {
        if let Some(index) = self.known(index) {
            return self.further(address, (index as i64).wrapping_mul(stride as i64).wrapping_add(offset), in_bounds);
        }
        if stride == 0 {
            return self.further(address, offset, in_bounds);
        }
        let flags = if in_bounds { Flags::IN_BOUNDS } else { Flags::NONE };
        let (index, stride) = match u32::try_from(stride) {
            Ok(stride) => (index, stride),
            Err(_) => {
                let stride = self.word(stride);
                (self.b.two(Op::Mul, Flags::NONE, Type::I64, index, stride), 1)
            }
        };
        let near = i32::try_from(offset).unwrap_or(0);
        let there = self.b.push(Op::Index, flags, Type::ADDRESS, [address.0, index.0, stride, near as u32]);
        self.further(there, offset - i64::from(near), in_bounds)
    }

    /// The flags for memory of this alignment. The one of the type itself needs no mention.
    pub fn alignment(align: u64, ty: Type) -> Flags {
        match ty.bytes() {
            Some(bytes) if bytes.is_power_of_two() && align >= bytes => Flags::NONE,
            _ => Flags::align(align),
        }
    }

    pub fn load_as(&mut self, spot: Spot, more: u64, part: Part, flags: Flags) -> Value {
        let mut flags = flags | Self::alignment(restrict(spot.align, more), part.ty);
        if spot.fixed {
            flags = flags | Flags::FIXED;
        }
        if part.partial {
            flags = flags | Flags::PARTIAL;
        }
        let range = match part.valid {
            Some(valid) if part.ty.as_scalar().is_some() => self.range(valid),
            _ => NONE,
        };
        let (address, offset) = self.access(spot, more);
        self.b.push(Op::Load, flags, part.ty, [address.0, offset, 0, range])
    }

    fn range(&mut self, valid: (u128, u128)) -> u32 {
        if let Some((_, range)) = self.w.ranges.iter().find(|(known, _)| *known == valid) {
            return range.0;
        }
        let range = self.b.range(valid.0, valid.1);
        self.w.ranges.push((valid, range));
        range.0
    }

    /// Reads a value, unless no register can hold it.
    pub fn load(&mut self, spot: Spot) -> Result<Held> {
        Ok(match self.p.shape(spot.ty)? {
            Shape::Nothing => Held::Nothing,
            Shape::One(part) => Held::One(self.load_as(spot, 0, part, Flags::NONE)),
            Shape::Two(a, b, offset) => {
                let a = self.load_as(spot, 0, a, Flags::NONE);
                Held::Two(a, self.load_as(spot, offset, b, Flags::NONE))
            }
            Shape::Memory => Held::At(spot),
        })
    }

    pub fn store_as(&mut self, spot: Spot, more: u64, value: Value, flags: Flags) {
        let flags = flags | Self::alignment(restrict(spot.align, more), self.ty(value));
        let (address, offset) = self.access(spot, more);
        self.b.push(Op::Store, flags, Type::NOTHING, [address.0, value.0, 0, offset]);
    }

    /// Puts a value of type `ty` into memory.
    pub fn store(&mut self, to: Spot, held: Held, ty: TyId) -> Result {
        self.store_with(to, held, ty, Flags::NONE)
    }

    /// Whether a value is held as its type asks for. The verifier cannot know that a store of four bytes into a `bool`
    /// goes too far.
    fn check_shape(&self, held: Held, ty: TyId) -> Result {
        let is_right = match (held, self.p.shape(ty)?) {
            (Held::At(_), _) | (Held::Nothing, Shape::Nothing) => true,
            (Held::One(value), Shape::One(part)) => self.ty(value) == part.ty,
            (Held::Two(a, b), Shape::Two(first, second, _)) => self.ty(a) == first.ty && self.ty(b) == second.ty,
            _ => false,
        };
        if is_right { Ok(()) } else { Err(missing("a value in other registers than those of its type")) }
    }

    pub fn store_with(&mut self, to: Spot, held: Held, ty: TyId, flags: Flags) -> Result {
        self.check_shape(held, ty)?;
        match held {
            Held::Nothing => {}
            Held::One(value) => self.store_as(to, 0, value, flags),
            Held::Two(a, b) => {
                let Shape::Two(_, _, offset) = self.p.shape(ty)? else {
                    return Err(missing("two registers for a type of another shape"));
                };
                self.store_as(to, 0, a, flags);
                self.store_as(to, offset, b, flags);
            }
            Held::At(from) if (from.base, from.offset) == (to.base, to.offset) => {}
            Held::At(from) => {
                let size = self.p.layout(to.ty)?.size;
                self.copy(to, from, size, flags);
            }
        }
        Ok(())
    }

    pub fn copy(&mut self, to: Spot, from: Spot, size: u64, flags: Flags) {
        if size != 0 {
            let flags = flags | Flags::align(to.align.min(from.align));
            let (to, from) = (self.address(to), self.address(from));
            let size = self.word(size);
            self.b.push(Op::Copy, flags, Type::NOTHING, [to.0, from.0, size.0, 0]);
        }
    }

    /// Puts a value into memory, unless it is there already.
    pub fn spill(&mut self, held: Held, ty: TyId) -> Result<Spot> {
        if let Held::At(spot) = held {
            return Ok(Spot { ty, ..spot });
        }
        let spot = self.room(ty)?;
        self.store(spot, held, ty)?;
        Ok(spot)
    }

    /// Any value of a type.
    pub fn undefined(&mut self, ty: TyId) -> Result<Held> {
        let mut any = |part: Part| self.b.push(Op::Undefined, Flags::NONE, part.ty, [0; 4]);
        Ok(match self.p.shape(ty)? {
            Shape::Nothing => Held::Nothing,
            Shape::One(part) => Held::One(any(part)),
            Shape::Two(a, b, _) => Held::Two(any(a), any(b)),
            Shape::Memory => Held::At(self.room(ty)?),
        })
    }

    /// Takes the bytes of a value for one of another type, which has the same size.
    pub fn fit(&mut self, held: Held, from: TyId, to: TyId) -> Result<Held> {
        if let Held::At(spot) = held {
            return self.load(Spot { ty: to, ..spot });
        }
        if from == to {
            return Ok(held);
        }
        let shape = self.p.shape(to)?;
        match (held, shape) {
            (_, Shape::Nothing) => return Ok(Held::Nothing),
            (Held::Nothing, _) => return self.undefined(to),
            (Held::One(value), Shape::One(part)) => {
                if let Some(value) = self.convert(value, part.ty) {
                    return Ok(Held::One(value));
                }
            }
            (Held::Two(a, b), Shape::Two(first, second, offset)) => {
                let same = matches!(self.p.shape(from)?, Shape::Two(_, _, other) if other == offset);
                let fits = |value, part: Part| self.ty(value).bytes() == part.ty.bytes();
                if same && fits(a, first) && fits(b, second) {
                    let a = self.convert(a, first.ty).expect("as many bytes");
                    return Ok(Held::Two(a, self.convert(b, second.ty).expect("as many bytes")));
                }
            }
            _ => {}
        }
        let (one, other) = (self.p.layout(from)?, self.p.layout(to)?);
        let spot = self.larger_room(from, one.size.max(other.size), one.align.max(other.align));
        self.store(spot, held, from)?;
        self.load(Spot { ty: to, ..spot })
    }

    /// The address of constant memory, a function or a static.
    pub fn object(&mut self, to: AllocId, offset: u64) -> Value {
        let target = match *self.p.alloc(to) {
            x::Alloc::Memory { .. } => Target::Memory(to),
            x::Alloc::Vtable { memory, .. } => Target::Memory(memory),
            x::Alloc::Function { inst } => Target::Instance(inst),
            x::Alloc::Static { def } => Target::Static(def),
            // Nobody reads these. Only their number counts.
            x::Alloc::TypeId { .. } => return self.b.number(Type::ADDRESS, offset.into()),
        };
        self.link(target, offset)
    }

    pub fn link(&mut self, target: Target, offset: u64) -> Value {
        let link = self.b.link(target.number());
        self.b.push(Op::Link, Flags::NONE, Type::ADDRESS, [link.0, offset as u32, (offset >> 32) as u32, 0])
    }

    // ---------------------------------------------------------------- places

    /// Where a place is in memory.
    pub fn place(&mut self, place: &'f x::Place) -> Result<Spot> {
        let ty = self.s.local_ty(place.local);
        match (self.w.homes[place.local.index()], &place.projection[..]) {
            (Home::Memory(spot), steps) => self.walk(spot, steps),
            (Home::Value(held), [Projection::Deref, steps @ ..]) => {
                let spot = self.behind(held, ty)?;
                self.walk(spot, steps)
            }
            (Home::Value(_), _) => Err(missing("the address of a value")),
            (Home::Pending, _) => Err(missing("a local that is used before it has a value")),
        }
    }

    /// Where a pointer points to.
    pub fn behind(&mut self, pointer: Held, ty: TyId) -> Result<Spot> {
        let ty = self.p.pointee(ty)?;
        let (address, meta) = match pointer {
            Held::One(address) => (address, None),
            Held::Two(address, meta) => (address, Some(meta)),
            Held::Nothing | Held::At(_) => return Err(missing("a pointer of an unusual form")),
        };
        let align = self.p.layout(ty)?.align;
        Ok(Spot { base: Base::Address(address), offset: 0, meta, align, fixed: false, ty })
    }

    fn walk(&mut self, mut spot: Spot, steps: &'f [Projection]) -> Result<Spot> {
        let mut variant = None;
        for step in steps {
            let within = variant.take();
            match step {
                Projection::Deref => {
                    let pointer = self.load(spot)?;
                    spot = self.behind(pointer, spot.ty)?;
                }
                Projection::Field { index, ty } => {
                    let offset = self.p.field(spot.ty, within, *index)?;
                    spot = self.field(spot, offset, self.s.slot_ty(*ty))?;
                }
                Projection::Index { local } => {
                    let (of, stride, _) = self.p.elements(spot.ty)?;
                    let index = match self.read_local(*local)? {
                        Held::One(index) if self.ty(index) == Type::I64 => index,
                        _ => return Err(missing("an index of an unusual type")),
                    };
                    if let Some(index) = self.known(index) {
                        spot = spot.plus((index as u64).wrapping_mul(stride), of);
                    } else {
                        let base = self.base(spot);
                        let there = self.index(base, index, stride, spot.offset, true);
                        let align = restrict(spot.align, stride);
                        spot = Spot { base: Base::Address(there), offset: 0, meta: None, align, ty: of, ..spot };
                    }
                }
                Projection::ConstantIndex { offset, from_end, .. } => {
                    let (of, stride, count) = self.p.elements(spot.ty)?;
                    spot = match (from_end, spot.meta) {
                        (false, _) => spot.plus(offset * stride, of),
                        (true, None) => spot.plus((count - offset) * stride, of),
                        (true, Some(len)) => {
                            let base = self.base(spot);
                            let there = self.index(base, len, stride, spot.offset - (offset * stride) as i64, true);
                            let align = restrict(spot.align, stride);
                            Spot { base: Base::Address(there), offset: 0, meta: None, align, ty: of, ..spot }
                        }
                    };
                }
                Projection::Subslice { from, to, from_end } => {
                    let (_, stride, _) = self.p.elements(spot.ty)?;
                    let meta = match spot.meta {
                        Some(len) if *from_end => {
                            let less = self.word(from + to);
                            Some(self.b.two(Op::Sub, Flags::NO_WRAP, Type::I64, len, less))
                        }
                        Some(_) => return Err(missing("a piece of a slice that is counted from its start")),
                        None => None,
                    };
                    spot = Spot { meta, ..spot.plus(from * stride, spot.ty) };
                }
                Projection::Downcast { variant: to } => variant = Some(*to),
                Projection::OpaqueCast { ty } | Projection::UnwrapBinder { ty } => spot.ty = self.s.slot_ty(*ty),
                Projection::PhantomDeref | Projection::MaybeDangling | Projection::View { .. } => {
                    return Err(missing("a projection that no final body has"));
                }
            }
        }
        Ok(spot)
    }

    /// A field of what is in memory.
    pub fn field(&mut self, spot: Spot, offset: u64, ty: TyId) -> Result<Spot> {
        if self.p.layout(ty)?.sized {
            return Ok(spot.plus(offset, ty));
        }
        let meta = spot.meta;
        let (Some(table), true) = (meta, offset != 0 && self.p.ends_in_object(ty)) else {
            return Ok(Spot { meta, ..spot.plus(offset, ty) });
        };
        // The field begins at a multiple of its alignment, which only the vtable knows.
        let mut align = self.align_of(ty, table)?;
        if let Some(pack) = self.p.pack(spot.ty) {
            align = self.least(align, pack);
        }
        let offset = self.word(offset);
        let offset = self.round_up(offset, align);
        let address = self.address(spot);
        let there = self.index(address, offset, 1, 0, true);
        // As much as the type promises without its object.
        let align = spot.align.min(self.p.layout(ty)?.align);
        Ok(Spot { base: Base::Address(there), offset: 0, meta, align, ty, ..spot })
    }

    fn least(&mut self, a: Value, b: u64) -> Value {
        let b = self.word(b);
        self.b.two(Op::Min, Flags::NONE, Type::I64, a, b)
    }

    /// The next multiple of a power of two.
    fn round_up(&mut self, value: Value, to: Value) -> Value {
        let one = self.word(1);
        let last = self.b.two(Op::Sub, Flags::NO_WRAP, Type::I64, to, one);
        let beyond = self.b.two(Op::Add, Flags::NO_WRAP, Type::I64, value, last);
        let rest = self.b.one(Op::Not, Flags::NONE, Type::I64, last);
        self.b.two(Op::And, Flags::NONE, Type::I64, beyond, rest)
    }

    /// Entry `n` of a vtable that is a number: 1 for the size and 2 for the alignment.
    pub fn number_in_vtable(&mut self, table: Value, n: u32) -> Value {
        self.b.push(Op::Entry, Flags::NONE, Type::I64, [table.0, n, 0, 0])
    }

    /// The last field of a type without a size, and where it would begin if its alignment were 1.
    fn last(&self, ty: TyId) -> Result<x::Placed> {
        let last = self.p.fields(ty, None)?.and_then(|fields| fields.last());
        last.copied().ok_or(missing("a type without a size that has no fields"))
    }

    /// The alignment of what a wide pointer points to.
    pub fn align_of(&mut self, ty: TyId, meta: Value) -> Result<Value> {
        if let x::Type::Dyn { .. } = self.p.ty(ty) {
            return Ok(self.number_in_vtable(meta, 2));
        }
        let align = self.p.layout(ty)?.align;
        if !self.p.ends_in_object(ty) {
            return Ok(self.word(align));
        }
        let mut last = self.align_of(self.last(ty)?.ty, meta)?;
        if let Some(pack) = self.p.pack(ty) {
            last = self.least(last, pack);
        }
        let align = self.word(align);
        Ok(self.b.two(Op::Max, Flags::NONE, Type::I64, last, align))
    }

    /// How many bytes that has.
    pub fn size_of(&mut self, ty: TyId, meta: Value) -> Result<Value> {
        match self.p.ty(ty) {
            x::Type::Dyn { .. } => return Ok(self.number_in_vtable(meta, 1)),
            x::Type::Slice { .. } | x::Type::Str => {
                let (_, stride, _) = self.p.elements(ty)?;
                return Ok(self.times(meta, stride));
            }
            x::Type::Foreign { .. } => return Err(missing("the size of a type that nobody knows")),
            _ => {}
        }
        let last = self.last(ty)?;
        let size = self.size_of(last.ty, meta)?;
        let before = self.word(last.offset);
        let size = self.b.two(Op::Add, Flags::NO_WRAP, Type::I64, before, size);
        let align = self.align_of(ty, meta)?;
        Ok(self.round_up(size, align))
    }

    pub fn read_local(&mut self, local: x::Local) -> Result<Held> {
        match self.w.homes[local.index()] {
            Home::Memory(spot) => self.load(spot),
            Home::Value(held) => Ok(held),
            Home::Pending => Err(missing("a local that is used before it has a value")),
        }
    }

    /// The value of a place.
    pub fn read(&mut self, place: &'f x::Place) -> Result<(Held, TyId)> {
        if let Home::Value(mut held) = self.w.homes[place.local.index()]
            && !matches!(place.projection.first(), Some(Projection::Deref))
        {
            let mut ty = self.s.local_ty(place.local);
            let mut variant = None;
            for step in &place.projection {
                let next = self.s.step(ty, step)?;
                match step {
                    Projection::Field { index, .. } => held = self.extract(held, ty, variant.take(), *index, next)?,
                    Projection::Downcast { variant: to } => variant = Some(*to),
                    _ => return Err(missing("a part of a value that is no field")),
                }
                ty = next;
            }
            return Ok((held, ty));
        }
        let spot = self.place(place)?;
        Ok((self.load(spot)?, spot.ty))
    }

    /// A field of a value.
    pub fn extract(&mut self, held: Held, ty: TyId, variant: Option<u32>, index: u32, field: TyId) -> Result<Held> {
        let shape = self.p.shape(field)?;
        if shape == Shape::Nothing {
            return Ok(Held::Nothing);
        }
        let offset = self.p.field(ty, variant, index)?;
        match (held, shape) {
            (Held::Nothing, _) => return self.undefined(field),
            (Held::At(spot), _) => return self.load(spot.plus(offset, field)),
            (Held::One(value), Shape::One(part)) if offset == 0 => {
                if let Some(value) = self.convert(value, part.ty) {
                    return Ok(Held::One(value));
                }
            }
            (Held::Two(a, b), Shape::One(part)) => {
                let second = matches!(self.p.shape(ty)?, Shape::Two(_, _, at) if at == offset);
                if offset == 0 || second {
                    let value = self.convert(if second { b } else { a }, part.ty);
                    if let Some(value) = value {
                        return Ok(Held::One(value));
                    }
                }
            }
            (Held::Two(..), Shape::Two(..)) if offset == 0 => return self.fit(held, ty, field),
            _ => {}
        }
        let spot = self.spill(held, ty)?;
        self.load(spot.plus(offset, field))
    }

    pub fn operand(&mut self, operand: &'f Operand) -> Result<(Held, TyId)> {
        match operand {
            Operand::Copy { place } | Operand::Move { place } => self.read(place),
            Operand::Const { value } => {
                let constant = self.s.constant(*value);
                let ty = constant.ty.ok_or(missing("a constant without a type"))?;
                Ok((self.constant(&constant.value, ty)?, ty))
            }
            Operand::Check { which } => {
                let value = self.b.number(Type::BOOL, self.s.check(*which).into());
                Ok((Held::One(value), self.p.bool_()?))
            }
        }
    }

    /// An operand that is a single value.
    pub fn single(&mut self, operand: &'f Operand) -> Result<Value> {
        match self.operand(operand)?.0 {
            Held::One(value) => Ok(value),
            _ => Err(missing("an operand that is no single value")),
        }
    }

    fn constant(&mut self, value: &'f x::ConstValue, ty: TyId) -> Result<Held> {
        let shape = self.p.shape(ty)?;
        if shape == Shape::Nothing {
            return Ok(Held::Nothing);
        }
        match (value, shape) {
            (x::ConstValue::ZeroSized, _) => Ok(Held::Nothing),
            (x::ConstValue::Bits { bits, .. }, Shape::One(part)) => {
                let scalar = part.ty.as_scalar().ok_or(missing("a vector from one number"))?;
                Ok(Held::One(self.b.number(part.ty, bits & mask(scalar))))
            }
            (x::ConstValue::Pointer { to, offset }, Shape::One(part)) => {
                let address = self.object(*to, *offset);
                self.convert(address, part.ty).map(Held::One).ok_or(missing("a pointer of another size"))
            }
            (x::ConstValue::Slice { to, len }, Shape::Two(..)) => {
                let address = self.object(*to, 0);
                Ok(Held::Two(address, self.word(*len)))
            }
            (x::ConstValue::Memory { at, offset }, _) => {
                let x::Alloc::Memory { align, .. } = *self.p.alloc(*at) else {
                    return Err(missing("a constant that is no memory"));
                };
                match shape {
                    Shape::One(part) => self.stored(*at, *offset, part).map(Held::One),
                    Shape::Two(a, b, second) => {
                        let a = self.stored(*at, *offset, a)?;
                        Ok(Held::Two(a, self.stored(*at, offset + second, b)?))
                    }
                    _ => {
                        let base = Base::Address(self.link(Target::Memory(*at), 0));
                        let spot = Spot { base, offset: 0, meta: None, align, fixed: true, ty };
                        Ok(Held::At(spot.plus(*offset, ty)))
                    }
                }
            }
            (x::ConstValue::Bits { .. } | x::ConstValue::Pointer { .. }, _) => {
                Err(missing("a constant number of a type that is none"))
            }
            (x::ConstValue::Slice { .. }, _) => Err(missing("a constant slice of a type that is none")),
            (x::ConstValue::Tree { .. }, _) => Err(missing("a constant of the type system")),
            (x::ConstValue::Failed, _) => Err(missing("a constant whose evaluation failed")),
            (x::ConstValue::Param { .. } | x::ConstValue::Unevaluated { .. }, _) => {
                Err(missing("a constant without a value"))
            }
            (x::ConstValue::Other { .. }, _) => Err(missing("a constant of an unknown form")),
        }
    }

    /// A part of a constant that stands in memory.
    fn stored(&mut self, at: AllocId, offset: u64, part: Part) -> Result<Value> {
        let Some(scalar) = part.ty.as_scalar() else { return self.stored_vector(at, offset, part) };
        Ok(match self.p.read(at, offset, scalar.bytes())? {
            Read::Number(bits) => self.b.number(part.ty, bits & mask(scalar)),
            Read::Pointer { to, offset } => {
                let address = self.object(to, offset);
                self.convert(address, part.ty).expect("addresses and what `read` was asked for have 8 bytes")
            }
            Read::Undefined => self.b.push(Op::Undefined, Flags::NONE, part.ty, [0; 4]),
            Read::Mixed => return self.stored_vector(at, offset, part),
        })
    }

    /// The same for what no instruction can state.
    fn stored_vector(&mut self, at: AllocId, offset: u64, part: Part) -> Result<Value> {
        let x::Alloc::Memory { align, .. } = *self.p.alloc(at) else {
            return Err(missing("a constant that is no memory"));
        };
        let base = Base::Address(self.link(Target::Memory(at), 0));
        // Only the address of the spot matters.
        let spot = Spot { base, offset: 0, meta: None, align, fixed: true, ty: TyId(0) };
        Ok(self.load_as(spot, offset, Part { partial: true, valid: None, ..part }, Flags::NONE))
    }

    // ---------------------------------------------------------------- statements

    fn statement(&mut self, statement: &'f StatementKind) -> Result {
        match statement {
            StatementKind::Assign { to, value } => {
                let into = self.destination(to)?;
                self.assign(into, value)
            }
            StatementKind::SetDiscriminant { place, variant } => {
                let spot = self.place(place)?;
                self.set_variant(spot, Some(*variant))
            }
            StatementKind::StorageLive { local } => self.storage(Op::Live, *local),
            StatementKind::StorageDead { local } => self.storage(Op::Dead, *local),
            StatementKind::Assume { value } => {
                let value = self.single(value)?;
                if self.known(value) != Some(1) {
                    self.b.one(Op::Assume, Flags::NONE, Type::NOTHING, value);
                }
                Ok(())
            }
            StatementKind::CopyNonOverlapping { from, to, count } => {
                let (_, ty) = self.operand(to)?;
                let of = self.p.pointee(ty)?;
                let (from, to, count) = (self.single(from)?, self.single(to)?, self.single(count)?);
                self.copy_many(Op::Copy, to, from, count, of, Flags::NONE)
            }
            StatementKind::Coverage => Err(missing("a counter of test coverage")),
            // Storage is allocated from the beginning, as in `rustc`.
            StatementKind::StorageAlloc { .. }
            | StatementKind::FakeRead { .. }
            | StatementKind::Mention { .. }
            | StatementKind::Ascribe { .. }
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop
            | StatementKind::DropHint { .. } => Ok(()),
        }
    }

    fn storage(&mut self, op: Op, local: x::Local) -> Result {
        if let Home::Memory(Spot { base: Base::Slot(slot), .. }) = self.w.homes[local.index()] {
            self.b.push(op, Flags::NONE, Type::NOTHING, [slot.0, 0, 0, 0]);
        }
        Ok(())
    }

    /// Copies `count` values of a type.
    pub fn copy_many(&mut self, op: Op, to: Value, from: Value, count: Value, of: TyId, flags: Flags) -> Result {
        let layout = self.p.layout(of)?;
        if layout.size != 0 {
            let bytes = self.times(count, layout.size);
            let flags = flags | Flags::align(layout.align);
            self.b.push(op, flags, Type::NOTHING, [to.0, from.0, bytes.0, 0]);
        }
        Ok(())
    }

    /// Where a result will go. This comes before what computes it.
    pub fn destination(&mut self, place: &'f x::Place) -> Result<Into> {
        match self.s.local(place) {
            Some(local) if self.w.kinds[local.index()] != Kind::Memory => Ok(Into::Local(local)),
            _ => self.place(place).map(Into::Memory),
        }
    }

    pub fn put(&mut self, into: Into, held: Held, ty: TyId) -> Result {
        match into {
            Into::Local(local) => {
                self.check_shape(held, ty)?;
                let held = self.fit(held, ty, self.s.local_ty(local))?;
                self.w.homes[local.index()] = Home::Value(held);
                Ok(())
            }
            Into::Memory(spot) => self.store(spot, held, ty),
        }
    }

    /// The type of what belongs into a place.
    pub fn wanted_ty(&self, into: Into) -> TyId {
        match into {
            Into::Local(local) => self.s.local_ty(local),
            Into::Memory(spot) => spot.ty,
        }
    }

    fn assign(&mut self, into: Into, value: &'f Rvalue) -> Result {
        let ty = self.wanted_ty(into);
        if let Into::Memory(spot) = into {
            match value {
                Rvalue::Repeat { value, .. } => return self.repeat(spot, value),
                Rvalue::Aggregate { kind, fields } if !matches!(kind, x::Aggregate::RawPtr { .. }) => {
                    return self.aggregate_into(spot, *kind, fields);
                }
                Rvalue::Cast { kind: x::Cast::Unsize, value, link, .. } if self.p.shape(ty)? == Shape::Memory => {
                    let (held, from) = self.operand(value)?;
                    let from = self.spill(held, from)?;
                    return self.unsize_fields(from, spot, self.unsizing(*link)?);
                }
                Rvalue::Cast {
                    kind: x::Cast::Transmute | x::Cast::BoxDerefTransmute | x::Cast::Subtype,
                    value,
                    ..
                } => {
                    let (held, from) = self.operand(value)?;
                    self.transmutes(from, ty)?;
                    return self.store(spot, held, from);
                }
                Rvalue::Use { value } | Rvalue::UseWithoutRetag { value } | Rvalue::WrapBinder { value, .. } => {
                    let (held, from) = self.operand(value)?;
                    return self.store(spot, held, from);
                }
                _ => {}
            }
        }
        let held = self.rvalue(value, ty)?;
        self.put(into, held, ty)
    }

    // ---------------------------------------------------------------- values

    /// Computes a value of this type.
    fn rvalue(&mut self, value: &'f Rvalue, to: TyId) -> Result<Held> {
        match value {
            Rvalue::Use { value } | Rvalue::UseWithoutRetag { value } | Rvalue::WrapBinder { value, .. } => {
                let (held, from) = self.operand(value)?;
                self.fit(held, from, to)
            }
            Rvalue::CopyForDeref { place } | Rvalue::Reborrow { place, .. } => {
                let (held, from) = self.read(place)?;
                self.fit(held, from, to)
            }
            Rvalue::Ref { place, .. } | Rvalue::RawPtr { place, .. } => {
                let spot = self.place(place)?;
                let address = self.address(spot);
                Ok(spot.meta.map_or(Held::One(address), |meta| Held::Two(address, meta)))
            }
            Rvalue::ThreadLocal { link, .. } => self.thread_local(self.s.link(*link)),
            Rvalue::Cast { kind, value, link, .. } => self.cast(*kind, value, to, *link),
            Rvalue::Binary { op, a, b } => self.binary(*op, a, b, to),
            Rvalue::Unary { op, a } => self.unary(*op, a),
            Rvalue::Discriminant { place } => {
                let Shape::One(part) = self.p.shape(to)? else {
                    return Err(missing("a discriminant that is no number"));
                };
                let (held, ty) = match self.w.homes[place.local.index()] {
                    Home::Value(_) if !matches!(place.projection.first(), Some(Projection::Deref)) => {
                        self.read(place)?
                    }
                    _ => {
                        let spot = self.place(place)?;
                        (Held::At(spot), spot.ty)
                    }
                };
                self.discriminant(held, ty, part.ty).map(Held::One)
            }
            Rvalue::Aggregate { kind: x::Aggregate::RawPtr { .. }, fields } => {
                let [pointer, meta] = &fields[..] else { return Err(missing("a pointer of other parts")) };
                let pointer = self.single(pointer)?;
                let (meta, ty) = self.operand(meta)?;
                match (meta, self.p.shape(to)?) {
                    (Held::Nothing, _) => Ok(Held::One(pointer)),
                    (Held::One(_), Shape::Two(_, part, _)) => {
                        let meta = self.fit(meta, ty, ty)?;
                        let Held::One(meta) = meta else { unreachable!("it was a single value before") };
                        let meta = self.convert(meta, part.ty).ok_or(missing("metadata of another size"))?;
                        Ok(Held::Two(pointer, meta))
                    }
                    _ => Err(missing("a pointer of other parts")),
                }
            }
            Rvalue::Aggregate { kind, fields } => self.aggregate(*kind, fields, to),
            Rvalue::Repeat { value, .. } => {
                if self.p.shape(to)? == Shape::Nothing {
                    return Ok(Held::Nothing);
                }
                let spot = self.room(to)?;
                self.repeat(spot, value)?;
                self.load(spot)
            }
        }
    }

    fn unary(&mut self, op: x::Unary, a: &'f Operand) -> Result<Held> {
        let (held, _) = self.operand(a)?;
        let value = match (op, held) {
            (x::Unary::PtrMetadata, Held::Two(_, meta)) => return Ok(Held::One(meta)),
            (x::Unary::PtrMetadata, Held::One(_)) => return Ok(Held::Nothing),
            (_, Held::One(value)) => value,
            _ => return Err(missing("arithmetic on something else than numbers")),
        };
        let ty = self.ty(value);
        let op = match op {
            x::Unary::Not => Op::Not,
            _ if ty.lane().is_some_and(Scalar::is_float) => Op::FloatNeg,
            _ => Op::Neg,
        };
        Ok(Held::One(self.b.one(op, Flags::NONE, ty, value)))
    }

    /// Whether the numbers of a type have a sign.
    pub fn is_signed(&self, ty: TyId) -> Result<bool> {
        Ok(matches!(self.p.shape(ty)?, Shape::One(Part { signed: true, .. })))
    }

    fn binary(&mut self, op: x::Binary, a: &'f Operand, b: &'f Operand, to: TyId) -> Result<Held> {
        let ((a, ty), (b, _)) = (self.operand(a)?, self.operand(b)?);
        let (a, b) = match (a, b) {
            (Held::One(a), Held::One(b)) => (a, b),
            (Held::Two(a, first), Held::Two(b, second)) => return self.wide_compare(op, (a, first), (b, second)),
            _ => return Err(missing("arithmetic on something else than numbers")),
        };
        if op == x::Binary::Offset {
            let of = self.p.pointee(ty)?;
            let stride = self.p.layout(of)?.size;
            let b = self.convert(b, Type::I64).ok_or(missing("a distance of an unusual size"))?;
            return Ok(Held::One(self.index(a, b, stride, 0, true)));
        }
        let signed = self.is_signed(ty)?;
        let of = self.ty(a);
        if of.lane().is_some_and(Scalar::is_float) {
            return self.float_binary(op, a, b).map(Held::One);
        }
        let sign = if signed { Flags::SIGNED } else { Flags::NONE };
        let (op, flags) = match op {
            x::Binary::Add => (Op::Add, Flags::NONE),
            x::Binary::Sub => (Op::Sub, Flags::NONE),
            x::Binary::Mul => (Op::Mul, Flags::NONE),
            x::Binary::AddUnchecked => (Op::Add, sign | Flags::NO_WRAP),
            x::Binary::SubUnchecked => (Op::Sub, sign | Flags::NO_WRAP),
            x::Binary::MulUnchecked => (Op::Mul, sign | Flags::NO_WRAP),
            x::Binary::Div => (Op::Div, sign),
            x::Binary::Rem => (Op::Rem, sign),
            x::Binary::BitXor => (Op::Xor, Flags::NONE),
            x::Binary::BitAnd => (Op::And, Flags::NONE),
            x::Binary::BitOr => (Op::Or, Flags::NONE),
            x::Binary::Shl => (Op::Shl, Flags::NONE),
            x::Binary::Shr => (Op::Shr, sign),
            // Here `no_wrap` is about the distance.
            x::Binary::ShlUnchecked => (Op::Shl, Flags::NO_WRAP),
            x::Binary::ShrUnchecked => (Op::Shr, sign | Flags::NO_WRAP),
            x::Binary::AddWithOverflow | x::Binary::SubWithOverflow | x::Binary::MulWithOverflow => {
                let op = match op {
                    x::Binary::AddWithOverflow => Op::AddOver,
                    x::Binary::SubWithOverflow => Op::SubOver,
                    _ => Op::MulOver,
                };
                let int = of.as_scalar().ok_or(missing("arithmetic on something else than numbers"))?;
                let both = self.b.two(op, sign, Type::tuple(&[int, Scalar::Bool]), a, b);
                let (value, over) = self.parts(both);
                return self.pair(to, value, over);
            }
            x::Binary::Eq | x::Binary::Ne | x::Binary::Lt | x::Binary::Le | x::Binary::Gt | x::Binary::Ge => {
                return Ok(Held::One(self.compare(op, a, b, signed)));
            }
            x::Binary::Cmp => {
                let order = self.b.two(Op::Compare, sign, Type::I8, a, b);
                return Ok(Held::One(order));
            }
            x::Binary::Offset => unreachable!("handled above"),
        };
        Ok(Held::One(self.b.two(op, flags, of, a, b)))
    }

    /// Both values of a tuple.
    pub fn parts(&mut self, both: Value) -> (Value, Value) {
        let ty = self.ty(both);
        let mut part = |n| {
            let ty = ty.part(n).expect("a tuple of two");
            self.b.push(Op::Part, Flags::NONE, ty, [both.0, n, 0, 0])
        };
        (part(0), part(1))
    }

    /// A Rust tuple of two values. Either of them can come first in memory.
    pub fn pair(&mut self, ty: TyId, a: Value, b: Value) -> Result<Held> {
        let mut parts = [(0, Held::One(a), ty), (0, Held::One(b), ty)];
        for (n, part) in (0..).zip(&mut parts) {
            (part.0, part.2) = self.member(ty, None, n)?;
        }
        self.assemble(ty, &parts, Tag::None)
    }

    /// Compares integers, addresses or floats, also in lanes. The result has the type that such a comparison has.
    pub fn compare(&mut self, op: x::Binary, a: Value, b: Value, signed: bool) -> Value {
        let of = self.ty(a);
        let float = of.lane().is_some_and(Scalar::is_float);
        let (op, a, b) = match op {
            x::Binary::Eq => (if float { Op::FloatEq } else { Op::Eq }, a, b),
            x::Binary::Ne => (if float { Op::FloatNe } else { Op::Ne }, a, b),
            x::Binary::Lt => (if float { Op::FloatLt } else { Op::Lt }, a, b),
            x::Binary::Le => (if float { Op::FloatLe } else { Op::Le }, a, b),
            x::Binary::Gt => (if float { Op::FloatLt } else { Op::Lt }, b, a),
            x::Binary::Ge => (if float { Op::FloatLe } else { Op::Le }, b, a),
            _ => unreachable!("only comparisons get here"),
        };
        let flags = if signed && matches!(op, Op::Lt | Op::Le) { Flags::SIGNED } else { Flags::NONE };
        let ty = match (of.lanes(), of.lane()) {
            (Some(_), Some(lane)) => of.with_lane(Scalar::int(lane.bytes()).expect("lanes have the size of integers")),
            _ => Type::BOOL,
        };
        self.b.two(op, flags, ty, a, b)
    }

    fn float_binary(&mut self, op: x::Binary, a: Value, b: Value) -> Result<Value> {
        let op = match op {
            x::Binary::Add => Op::FloatAdd,
            x::Binary::Sub => Op::FloatSub,
            x::Binary::Mul => Op::FloatMul,
            x::Binary::Div => Op::FloatDiv,
            x::Binary::Rem => Op::FloatRem,
            x::Binary::Eq | x::Binary::Ne | x::Binary::Lt | x::Binary::Le | x::Binary::Gt | x::Binary::Ge => {
                return Ok(self.compare(op, a, b, false));
            }
            _ => return Err(missing("arithmetic that floats do not have")),
        };
        let ty = self.ty(a);
        Ok(self.b.two(op, Flags::NONE, ty, a, b))
    }

    /// Compares wide pointers: the addresses first, and then the metadata.
    fn wide_compare(&mut self, op: x::Binary, a: (Value, Value), b: (Value, Value)) -> Result<Held> {
        let strict = match op {
            x::Binary::Eq | x::Binary::Ne => {
                let first = self.compare(op, a.0, b.0, false);
                let second = self.compare(op, a.1, b.1, false);
                let both = if op == x::Binary::Eq { Op::And } else { Op::Or };
                return Ok(Held::One(self.b.two(both, Flags::NONE, Type::BOOL, first, second)));
            }
            x::Binary::Lt | x::Binary::Le => x::Binary::Lt,
            x::Binary::Gt | x::Binary::Ge => x::Binary::Gt,
            _ => return Err(missing("arithmetic on wide pointers")),
        };
        let first = self.compare(strict, a.0, b.0, false);
        let same = self.compare(x::Binary::Eq, a.0, b.0, false);
        let second = self.compare(op, a.1, b.1, false);
        let rest = self.b.two(Op::And, Flags::NONE, Type::BOOL, same, second);
        Ok(Held::One(self.b.two(Op::Or, Flags::NONE, Type::BOOL, first, rest)))
    }

    /// Notes that code for types of different sizes never runs, which only generic code has.
    fn transmutes(&mut self, from: TyId, to: TyId) -> Result {
        let (from, to) = (self.p.layout(from)?, self.p.layout(to)?);
        if from.size != to.size || to.uninhabited {
            self.impossible();
        }
        Ok(())
    }

    fn cast(&mut self, kind: x::Cast, value: &'f Operand, to: TyId, link: Option<x::LinkSlot>) -> Result<Held> {
        let (held, from) = self.operand(value)?;
        match kind {
            x::Cast::Transmute | x::Cast::BoxDerefTransmute | x::Cast::Subtype => {
                self.transmutes(from, to)?;
                return self.fit(held, from, to);
            }
            x::Cast::ReifyFnPointer | x::Cast::ClosureFnPointer => {
                let Some(x::Link::Code { inst }) = link.map(|link| self.s.link(link)) else {
                    return Err(missing("a pointer to an unknown function"));
                };
                return Ok(Held::One(self.link(Target::Instance(*inst), 0)));
            }
            x::Cast::Unsize => {
                let link = self.unsizing(link)?;
                return match (held, self.p.shape(to)?) {
                    (Held::One(_) | Held::Two(..), Shape::Two(a, b, _)) => self.unsize(held, link, (a.ty, b.ty)),
                    _ => Err(missing("an unsizing cast of an unusual struct")),
                };
            }
            _ => {}
        }
        let part = match (self.p.shape(to)?, held) {
            // Pointers of all kinds. One that is wide may lose its metadata.
            (Shape::Two(..), Held::Two(..)) => return self.fit(held, from, to),
            (Shape::One(part), _) => part,
            _ => return Err(missing("a cast to something else than a number")),
        };
        let (Held::One(value) | Held::Two(value, _)) = held else {
            return Err(missing("a cast from something else than a number"));
        };
        let signed = self.is_signed(from)?;
        let sign = |signed| if signed { Flags::SIGNED } else { Flags::NONE };
        Ok(Held::One(match kind {
            x::Cast::IntToInt => self.resize(value, signed, part.ty),
            x::Cast::FloatToInt => self.b.one(Op::FloatToInt, sign(part.signed), part.ty, value),
            x::Cast::IntToFloat => {
                let value = if self.ty(value) == Type::BOOL { self.resize(value, false, Type::I8) } else { value };
                self.b.one(Op::IntToFloat, sign(signed), part.ty, value)
            }
            x::Cast::FloatToFloat if self.ty(value) == part.ty => value,
            x::Cast::FloatToFloat => self.b.one(Op::FloatToFloat, Flags::NONE, part.ty, value),
            x::Cast::ExposeProvenance => {
                let number = self.b.one(Op::Expose, Flags::NONE, Type::I64, value);
                self.resize(number, false, part.ty)
            }
            x::Cast::WithExposedProvenance => {
                let number = self.resize(value, signed, Type::I64);
                self.b.one(Op::FromExposed, Flags::NONE, Type::ADDRESS, number)
            }
            x::Cast::PtrToPtr
            | x::Cast::FnPtrToPtr
            | x::Cast::UnsafeFnPointer
            | x::Cast::MutToConstPointer
            | x::Cast::ArrayToPointer => self.convert(value, part.ty).ok_or(missing("a pointer of another size"))?,
            x::Cast::Transmute
            | x::Cast::BoxDerefTransmute
            | x::Cast::Subtype
            | x::Cast::ReifyFnPointer
            | x::Cast::ClosureFnPointer
            | x::Cast::Unsize => unreachable!("handled above"),
        }))
    }

    fn unsizing(&self, link: Option<x::LinkSlot>) -> Result<&'f x::Link> {
        link.map(|link| self.s.link(link)).ok_or(missing("an unsizing cast without metadata"))
    }

    /// Turns a pointer into a wide one, or a wide one into another.
    fn unsize(&mut self, held: Held, link: &x::Link, (address, meta): (Type, Type)) -> Result<Held> {
        let (first, second) = match (held, link) {
            (Held::One(pointer), x::Link::Length { len }) => (pointer, self.word(*len)),
            (Held::One(pointer), x::Link::Vtable { memory }) => (pointer, self.link(Target::Memory(*memory), 0)),
            (Held::Two(pointer, table), x::Link::SameVtable) => (pointer, table),
            (Held::Two(pointer, table), x::Link::SuperVtable { entry }) => {
                (pointer, self.b.push(Op::Entry, Flags::NONE, Type::ADDRESS, [table.0, *entry, 0, 0]))
            }
            _ => return Err(missing("an unsizing cast of an unusual struct")),
        };
        match (self.convert(first, address), self.convert(second, meta)) {
            (Some(first), Some(second)) => Ok(Held::Two(first, second)),
            _ => Err(missing("an unsizing cast of an unusual struct")),
        }
    }

    /// The same for the one pointer that is somewhere in a struct.
    fn unsize_fields(&mut self, from: Spot, to: Spot, link: &x::Link) -> Result {
        if let Shape::Two(a, b, _) = self.p.shape(to.ty)?
            && let held @ (Held::One(_) | Held::Two(..)) = self.load(from)?
        {
            let held = self.unsize(held, link, (a.ty, b.ty))?;
            return self.store(to, held, to.ty);
        }
        let (Some(old), Some(new)) = (self.p.fields(from.ty, None)?, self.p.fields(to.ty, None)?) else {
            return Err(missing("an unsizing cast of an unusual struct"));
        };
        for (old, new) in old.iter().zip(new) {
            let (from, to) = (from.plus(old.offset, old.ty), to.plus(new.offset, new.ty));
            if self.p.shape(new.ty)? == Shape::Nothing {
                continue;
            }
            if old.ty == new.ty {
                let held = self.load(from)?;
                self.store(to, held, new.ty)?;
            } else {
                self.unsize_fields(from, to, link)?;
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------- structs and enums

    /// Where a field of a new value goes, and its type.
    fn member(&self, ty: TyId, variant: Option<u32>, index: u32) -> Result<(u64, TyId)> {
        if let x::Shape::Array { stride, of, .. } = self.p.layout(ty)?.shape {
            return Ok((u64::from(index) * stride, of));
        }
        let fields = self.p.fields(ty, variant)?.unwrap_or(&[]);
        let field = fields.get(index as usize).ok_or(missing("a field that the type does not have"))?;
        Ok((field.offset, field.ty))
    }

    /// The fields that an aggregate gives values to, and which variant it makes.
    fn plan(&self, kind: x::Aggregate, ty: TyId) -> Result<(Option<u32>, Option<TyId>)> {
        Ok(match kind {
            x::Aggregate::Adt { field: Some(field), .. } => match &self.p.layout(ty)?.shape {
                x::Shape::Union { fields } => {
                    let of = fields.get(field as usize).ok_or(missing("a field that the type does not have"))?;
                    (None, Some(*of))
                }
                _ => return Err(missing("a union of an unusual form")),
            },
            x::Aggregate::Adt { variant, .. } => (Some(variant), None),
            x::Aggregate::Array { .. }
            | x::Aggregate::Tuple
            | x::Aggregate::Closure { .. }
            | x::Aggregate::Coroutine { .. }
            | x::Aggregate::CoroutineClosure { .. } => (None, None),
            x::Aggregate::RawPtr { .. } => return Err(missing("a pointer of other parts")),
        })
    }

    fn mark(&self, kind: x::Aggregate, ty: TyId, variant: Option<u32>) -> Result<Tag> {
        match kind {
            // A coroutine begins in its first state.
            x::Aggregate::Coroutine { .. } => self.tag(ty, 0),
            _ => variant.map_or(Ok(Tag::None), |variant| self.tag(ty, variant)),
        }
    }

    fn aggregate_into(&mut self, to: Spot, kind: x::Aggregate, fields: &'f [Operand]) -> Result {
        let (variant, only) = self.plan(kind, to.ty)?;
        let tag = self.mark(kind, to.ty, variant)?;
        if let Tag::Never = tag {
            self.impossible();
            return Ok(());
        }
        for (n, field) in (0..).zip(fields) {
            let (held, from) = self.operand(field)?;
            if held == Held::Nothing {
                continue;
            }
            let (offset, ty) = match only {
                Some(ty) => (0, ty),
                None => self.member(to.ty, variant, n)?,
            };
            self.store(to.plus(offset, ty), held, from)?;
        }
        self.set_tag(to, tag);
        Ok(())
    }

    fn aggregate(&mut self, kind: x::Aggregate, fields: &'f [Operand], ty: TyId) -> Result<Held> {
        let (variant, only) = self.plan(kind, ty)?;
        let tag = self.mark(kind, ty, variant)?;
        if let Tag::Never = tag {
            self.impossible();
            return self.undefined(ty);
        }
        let mut parts = std::mem::take(&mut self.w.parts);
        parts.clear();
        for (n, field) in (0..).zip(fields) {
            let (held, from) = self.operand(field)?;
            if held == Held::Nothing {
                continue;
            }
            let (offset, to) = match only {
                Some(to) => (0, to),
                None => self.member(ty, variant, n)?,
            };
            parts.push((offset, self.fit(held, from, to)?, to));
        }
        let held = self.assemble(ty, &parts, tag)?;
        self.w.parts = parts;
        Ok(held)
    }

    /// Puts a value together from its fields.
    fn assemble(&mut self, ty: TyId, parts: &[(u64, Held, TyId)], tag: Tag) -> Result<Held> {
        let shape = self.p.shape(ty)?;
        if shape == Shape::Nothing {
            return Ok(Held::Nothing);
        }
        let mut got = [None; 2];
        let mut fits = shape != Shape::Memory;
        for (offset, held, of) in parts {
            match *held {
                Held::Nothing => {}
                Held::One(value) => fits &= self.settle(shape, &mut got, *offset, value),
                Held::Two(a, b) => {
                    let Shape::Two(_, _, second) = self.p.shape(*of)? else { return Err(missing("a pair of a type")) };
                    fits &= self.settle(shape, &mut got, *offset, a);
                    fits &= self.settle(shape, &mut got, offset + second, b);
                }
                Held::At(_) => fits = false,
            }
        }
        if let Tag::Is { offset, ty, bits } = tag
            && fits
        {
            let tag = self.b.number(ty, bits);
            fits = self.settle(shape, &mut got, offset, tag);
        }
        if !fits {
            let spot = self.room(ty)?;
            for (offset, held, of) in parts {
                self.store(spot.plus(*offset, *of), *held, *of)?;
            }
            self.set_tag(spot, tag);
            return self.load(spot);
        }
        let mut part =
            |n: usize, part: Part| got[n].unwrap_or_else(|| self.b.push(Op::Undefined, Flags::NONE, part.ty, [0; 4]));
        Ok(match shape {
            Shape::One(a) => Held::One(part(0, a)),
            Shape::Two(a, b, _) => Held::Two(part(0, a), part(1, b)),
            Shape::Nothing | Shape::Memory => unreachable!("handled above"),
        })
    }

    /// Takes a value as the part of a larger one that begins at this offset. Fails if there is no part like that.
    fn settle(&mut self, shape: Shape, got: &mut [Option<Value>; 2], offset: u64, value: Value) -> bool {
        let (n, part) = match shape {
            Shape::One(part) | Shape::Two(part, ..) if offset == 0 => (0, part),
            Shape::Two(_, part, second) if offset == second => (1, part),
            _ => return false,
        };
        let value = self.convert(value, part.ty);
        got[n] = value;
        value.is_some()
    }

    /// How a value of a variant is marked.
    fn tag(&self, ty: TyId, variant: u32) -> Result<Tag> {
        let (tag, offset, encoding, all) = match &self.p.layout(ty)?.variants {
            x::Variants::None => return Ok(Tag::Never),
            x::Variants::One { index } if *index != variant => return Ok(Tag::Never),
            x::Variants::One { .. } => return Ok(Tag::None),
            x::Variants::Many { tag, tag_offset, encoding, all } => (tag, *tag_offset, encoding, all),
        };
        let one = all.get(variant as usize).ok_or(missing("a variant that the type does not have"))?;
        if one.uninhabited {
            return Ok(Tag::Never);
        }
        let bits = match encoding {
            x::TagEncoding::Direct => one.discriminant.unwrap_or(variant.into()),
            x::TagEncoding::Niche { untagged, .. } if *untagged == variant => return Ok(Tag::None),
            x::TagEncoding::Niche { first, start, .. } => {
                start.wrapping_add(u128::from(variant).wrapping_sub((*first).into()))
            }
        };
        let of = super::program::scalar(tag.kind)?;
        Ok(Tag::Is { offset, ty: Type::scalar(of), bits: bits & mask(of) })
    }

    fn set_tag(&mut self, to: Spot, tag: Tag) {
        match tag {
            Tag::None => {}
            Tag::Never => self.impossible(),
            Tag::Is { offset, ty, bits } => {
                let value = self.b.number(ty, bits);
                self.store_as(to, offset, value, Flags::NONE);
            }
        }
    }

    fn set_variant(&mut self, to: Spot, variant: Option<u32>) -> Result {
        let tag = self.tag(to.ty, variant.unwrap_or(0))?;
        self.set_tag(to, tag);
        Ok(())
    }

    /// Which variant a value is, as the number that it was declared with.
    fn discriminant(&mut self, held: Held, ty: TyId, to: Type) -> Result<Value> {
        let layout = self.p.layout(ty)?;
        let of = to.as_scalar().ok_or(missing("a discriminant that is no number"))?;
        if layout.uninhabited {
            return Ok(self.b.push(Op::Undefined, Flags::NONE, to, [0; 4]));
        }
        let (tag, offset, encoding) = match &layout.variants {
            x::Variants::None => return Ok(self.b.push(Op::Undefined, Flags::NONE, to, [0; 4])),
            x::Variants::One { index } => {
                let number = self.p.declared(ty, *index);
                return Ok(self.b.number(to, number & mask(of)));
            }
            x::Variants::Many { tag, tag_offset, encoding, .. } => (super::program::part(*tag)?, *tag_offset, encoding),
        };
        let mut value = match (held, self.p.shape(ty)?) {
            (Held::At(spot), _) => self.load_as(spot, offset, tag, Flags::NONE),
            (Held::One(value) | Held::Two(value, _), _) if offset == 0 => value,
            (Held::Two(_, value), Shape::Two(_, _, second)) if offset == second => value,
            _ => {
                let spot = self.spill(held, ty)?;
                self.load_as(spot, offset, tag, Flags::NONE)
            }
        };
        value = self.convert(value, tag.ty).ok_or(missing("a tag that shares its place with other bytes"))?;
        let x::TagEncoding::Niche { untagged, first, last, start } = *encoding else {
            return Ok(self.resize(value, tag.signed, to));
        };
        if first == last {
            let start = self.b.number(tag.ty, start & mask(tag.ty.as_scalar().expect("a tag is a scalar")));
            if (first, untagged) == (1, 0) || (first, untagged) == (0, 1) {
                let op = if first == 1 { Op::Eq } else { Op::Ne };
                let is = self.b.two(op, Flags::NONE, Type::BOOL, value, start);
                return Ok(self.resize(is, false, to));
            }
            let is = self.b.two(Op::Eq, Flags::NONE, Type::BOOL, value, start);
            let (yes, no) = (self.b.number(to, first.into()), self.b.number(to, untagged.into()));
            return Ok(self.b.push(Op::Select, Flags::NONE, to, [is.0, yes.0, no.0, 0]));
        }
        // An address counts as its number here.
        if tag.ty == Type::ADDRESS {
            value = self.b.one(Op::Number, Flags::NONE, Type::I64, value);
        }
        if tag.ty == Type::BOOL {
            value = self.resize(value, false, Type::I8);
        }
        let int = self.ty(value);
        let bits = mask(int.as_scalar().expect("a tag is a scalar"));
        if start != 0 {
            let start = self.b.number(int, start & bits);
            value = self.b.two(Op::Sub, Flags::NONE, int, value, start);
        }
        let count = self.b.number(int, u128::from(last - first) & bits);
        let is = self.b.two(Op::Le, Flags::NONE, Type::BOOL, value, count);
        let mut number = self.resize(value, false, to);
        if first != 0 {
            let first = self.b.number(to, first.into());
            number = self.b.two(Op::Add, Flags::NONE, to, number, first);
        }
        let no = self.b.number(to, untagged.into());
        Ok(self.b.push(Op::Select, Flags::NONE, to, [is.0, number.0, no.0, 0]))
    }

    /// Fills an array with one value.
    fn repeat(&mut self, to: Spot, value: &'f Operand) -> Result {
        let (held, from) = self.operand(value)?;
        let (of, stride, count) = self.p.elements(to.ty)?;
        let size = self.p.layout(to.ty)?.size;
        if size == 0 || held == Held::Nothing {
            return Ok(());
        }
        if let Some(byte) = self.same_bytes(held) {
            let byte = match byte {
                Some(byte) => self.b.number(Type::I8, byte.into()),
                None => return Ok(()),
            };
            let address = self.address(to);
            let size = self.word(size);
            self.b.push(Op::Fill, Flags::align(to.align), Type::NOTHING, [address.0, byte.0, size.0, 0]);
            return Ok(());
        }
        if count <= 2 {
            return (0..count).try_for_each(|n| self.store(to.plus(n * stride, of), held, from));
        }
        let base = self.address(to);
        let (again, done) = (self.b.block(self.cleanup), self.b.block(self.cleanup));
        let zero = self.word(0);
        self.b.jump(again, &[zero]);
        self.enter(again);
        let n = self.b.param(Type::I64);
        let there = self.index(base, n, stride, 0, true);
        let align = restrict(to.align, stride);
        self.store(Spot { base: Base::Address(there), offset: 0, align, ty: of, ..to }, held, from)?;
        let one = self.word(1);
        let next = self.b.two(Op::Add, Flags::NO_WRAP, Type::I64, n, one);
        let count = self.word(count);
        let more = self.b.two(Op::Lt, Flags::NONE, Type::BOOL, next, count);
        let (again, end) = (self.b.edge(again, &[next]), self.b.edge(done, &[]));
        self.b.push(Op::Branch, Flags::NONE, Type::NOTHING, [more.0, again.0, end.0, 0]);
        self.enter(done);
        Ok(())
    }

    /// The byte that a value consists of, or no byte if it has no particular value. Nothing if it has several.
    fn same_bytes(&self, held: Held) -> Option<Option<u8>> {
        let Held::One(value) = held else { return None };
        let inst = self.b.body().inst(value);
        if inst.op == Op::Undefined {
            return Some(None);
        }
        let bytes = usize::try_from(inst.ty.bytes()?).ok()?;
        let all = self.known(value)?.to_le_bytes();
        all[..bytes].iter().all(|byte| *byte == all[0]).then_some(Some(all[0]))
    }

    /// The address of a thread-local variable.
    fn thread_local(&mut self, link: &'f x::Link) -> Result<Held> {
        match link {
            x::Link::Static { def } => {
                let link = self.b.link(Target::Static(*def).number());
                let address = self.b.push(Op::ThreadLocal, Flags::NONE, Type::ADDRESS, [link.0, 0, 0, 0]);
                Ok(Held::One(address))
            }
            // Another crate has a function that knows how to find it.
            x::Link::Code { inst } => self.ask(*inst),
            _ => Err(missing("a thread-local variable of an unknown form")),
        }
    }
}
