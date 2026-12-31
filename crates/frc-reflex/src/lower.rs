//! The walk over one body, the same for every target.
//!
//! Every local has a place in the frame, as in rustc's own debug builds. A statement loads what it needs, computes, and
//! stores the result. Two pairs of statements are taken together because nearly every function has them: a comparison and
//! the branch on it, and checked arithmetic and the assertion after it.

use frc_export::*;

use crate::convention::{Convention, Spot, Way};
use crate::debug::Row;
use crate::machine::{Cond, Distance, FloatOp, Label, Machine, Mem, Op, Result, Set, Skip, Symbol};
use crate::program::{Callee, Class, Prim, PrimKind, Program, Value};
use crate::unwind::{self, Landing, Pad, Site};

/// No limit for an alignment. All of them are powers of two.
const ANY: u64 = 1 << 63;

/// Where a local lives.
#[derive(Clone, Copy, Debug)]
pub enum Home<R> {
    At(Mem<R>),
    /// The frame only has its address: an argument passed by address, or a result that the caller has room for.
    Behind(Mem<R>),
}

/// The metadata of a place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Metadata {
    None,
    /// In the second register that the place was evaluated with.
    Register,
}

/// An evaluated place.
#[derive(Clone, Copy, Debug)]
pub struct At<R> {
    pub mem: Mem<R>,
    pub ty: TyId,
    pub metadata: Metadata,
}

/// An operand before it is loaded.
#[derive(Clone, Copy, Debug)]
pub enum Source<'p, R> {
    At(Mem<R>),
    /// A value of unknown size, which travels as its address and the metadata in this register.
    Unsized(Mem<R>, R),
    /// A constant that is not in memory, and how far into it the operand starts.
    Const(&'p ConstValue, i32),
    Number(u64),
    Address(Symbol),
}

/// An argument of a call.
#[derive(Clone, Copy)]
pub enum Arg<'p> {
    Operand(&'p Operand),
    /// One field of a tuple whose fields travel on their own.
    Field {
        of: &'p Operand,
        offset: i32,
        ty: TyId,
    },
    /// Where the call is, for functions that report their caller.
    Location,
}

/// The panic of a failed assertion, written after everything else.
struct Cold {
    label: Label,
    block: u32,
}

/// Memory that is used again for each function.
pub struct Buffers<R> {
    homes: Vec<Home<R>>,
    tys: Vec<TyId>,
    live: Vec<bool>,
    work: Vec<u32>,
    cold: Vec<Cold>,
    /// What a panic finds in this function.
    sites: Vec<Site>,
    pads: Vec<Pad>,
    /// The landing pad of each cleanup block, if it has one.
    cleanup: Vec<Option<u32>>,
    /// Where the code comes from. Empty if there is no debug information to write.
    pub rows: Vec<Row>,
}

impl<R> Default for Buffers<R> {
    fn default() -> Self {
        let (homes, tys, live, work) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (cold, sites, pads, cleanup, rows) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Buffers { homes, tys, live, work, cold, sites, pads, cleanup, rows }
    }
}

impl<R> Buffers<R> {
    /// Appends the table of the last function, if a panic does more there than leave it. Returns where the table starts.
    pub fn table(&self, out: &mut Vec<u8>) -> Option<u32> {
        let start = out.len() as u32;
        (!self.pads.is_empty()).then(|| unwind::table(&self.sites, &self.pads, out)).map(|()| start)
    }
}

pub struct Walk<'r, 'p, M: Machine> {
    pub p: &'p Program<'p>,
    pub m: &'r mut M,
    pub conventions: &'p [Convention],
    pub instance: &'p Instance,
    pub body: &'p Body,
    pub filled: &'p Filled,
    pub buffers: &'r mut Buffers<M::Reg>,
    /// Where this function keeps the location it was called from.
    pub location: Option<Mem<M::Reg>>,
    /// Where it keeps the exception while a cleanup block runs.
    exception: Option<Mem<M::Reg>>,
    /// The local whose value the end of the block tests, if the last statement computes it.
    tested: Option<Local>,
    /// The condition that this statement left behind instead of storing it.
    condition: Option<Cond>,
}

/// Writes the code of one instance into the machine.
pub fn function<'p, M: Machine>(
    p: &'p Program<'p>,
    m: &mut M,
    conventions: &'p [Convention],
    buffers: &mut Buffers<M::Reg>,
    inst: InstId,
) -> Result {
    let instance = &p.instances[inst.index()];
    let filled = instance.filled.as_ref().ok_or(Skip("no code here"))?;
    let body = p.body(filled.body).map_err(|_| Skip("a body that is damaged"))?;
    let body = &body.ok_or(Skip("no final body"))?;
    if instance.attributes.naked {
        return Err(Skip("a naked function"));
    }
    if instance.attributes.section.is_some() {
        return Err(Skip("a function in a section of its own"));
    }
    m.start(body.blocks.len());
    let abi = instance.abi.ok_or(Skip("no calling convention"))?;
    buffers.sites.clear();
    buffers.pads.clear();
    buffers.cleanup.clear();
    buffers.cleanup.resize(body.blocks.len(), None);
    buffers.rows.clear();
    let (location, exception, tested, condition) = (None, None, None, None);
    let mut walk = Walk { p, m, conventions, instance, body, filled, buffers, location, exception, tested, condition };
    walk.comes_from(body.span, OUTERMOST);
    walk.frame(&conventions[abi.index()])?;
    walk.blocks()?;
    walk.cold()?;
    walk.comes_from(body.span, OUTERMOST);
    walk.landings()?;
    walk.m.finish()
}

/// Whether `-C overflow-checks=no` drops an assertion.
fn is_optional(why: &Assertion) -> bool {
    match why {
        Assertion::NegOverflow { .. } => true,
        Assertion::Overflow { op, .. } => {
            matches!(op, Binary::Add | Binary::Sub | Binary::Mul | Binary::Shl | Binary::Shr)
        }
        _ => false,
    }
}

/// The scope of a function's own code.
const OUTERMOST: Scope = Scope(0);

/// The alignment of a frame.
const ALIGN: u64 = 16;

impl<'p, M: Machine> Walk<'_, 'p, M> {
    // ---------------------------------------------------------------- types

    pub fn slot_ty(&self, slot: TySlot) -> TyId {
        self.filled.types[slot.index()]
    }

    pub fn class(&self, ty: TyId) -> Result<Class> {
        self.p.class(ty).ok_or(Skip("a type without a layout"))
    }

    pub fn layout(&self, ty: TyId) -> Result<&'p Layout> {
        self.p.layout(ty).ok_or(Skip("a type without a layout"))
    }

    pub fn pointee(&self, ty: TyId) -> Result<TyId> {
        self.p.pointee(ty).ok_or(Skip("a pointer of an unknown kind"))
    }

    fn element(&self, ty: TyId) -> Result<(TyId, u64, u64)> {
        match self.layout(ty)?.shape {
            Shape::Array { stride, count, of } => Ok((of, stride, count)),
            _ => Err(Skip("an index into something else than an array")),
        }
    }

    /// Offset of a field. A variant that no value can have has no fields, and code for it never runs.
    fn field_offset(&self, ty: TyId, variant: Option<u32>, index: u32) -> Result<u64> {
        let layout = self.layout(ty)?;
        let fields = match (&layout.variants, variant, &layout.shape) {
            (Variants::Many { all, .. }, Some(variant), _) => {
                &all.get(variant as usize).ok_or(Skip("no variant"))?.fields
            }
            (Variants::None, Some(_), _) => return Ok(0),
            (Variants::One { index }, Some(variant), _) if *index != variant => return Ok(0),
            (_, _, Shape::Struct { fields }) => fields,
            (_, _, Shape::Union { .. }) => return Ok(0),
            _ => return Err(Skip("a field of something without fields")),
        };
        fields.get(index as usize).map(|field| field.offset).ok_or(Skip("no such field"))
    }

    pub fn place_ty(&self, place: &Place) -> Result<TyId> {
        let mut ty = self.buffers.tys[place.local.index()];
        for step in &place.projection {
            ty = match step {
                Projection::Deref => self.pointee(ty)?,
                Projection::Field { ty, .. }
                | Projection::Subslice { ty, .. }
                | Projection::OpaqueCast { ty }
                | Projection::UnwrapBinder { ty } => self.slot_ty(*ty),
                Projection::Index { .. } | Projection::ConstantIndex { .. } => self.element(ty)?.0,
                Projection::Downcast { .. } => ty,
                _ => return Err(Skip("a projection that no final body has")),
            };
        }
        Ok(ty)
    }

    pub fn operand_ty(&self, operand: &Operand) -> Result<TyId> {
        match operand {
            Operand::Copy { place } | Operand::Move { place } => self.place_ty(place),
            Operand::Const { value } => {
                self.p.consts[self.filled.consts[value.index()].index()].ty.ok_or(Skip("a constant without a type"))
            }
            Operand::Check { .. } => Err(Skip("the type of a check")),
        }
    }

    // ---------------------------------------------------------------- the frame

    fn frame(&mut self, convention: &'p Convention) -> Result {
        let (body, filled) = (self.body, self.filled);
        self.buffers.homes.clear();
        self.buffers.tys.clear();
        self.buffers.tys.extend(body.locals.iter().map(|local| filled.types[local.ty.index()]));
        let mut late = false;
        for index in 0..body.locals.len() {
            let class = self.class(self.buffers.tys[index])?;
            let home = if !class.sized {
                return Err(Skip("an unsized local"));
            } else if self.by_address(convention, index) {
                Home::Behind(self.m.slot(8, 8)?)
            } else if class.align > ALIGN {
                late = true;
                Home::Behind(self.m.slot(8, 8)?)
            } else if class.value == Value::Nothing {
                Home::At(Mem { base: M::FRAME, offset: 0 })
            } else {
                Home::At(self.m.slot(class.size, class.align)?)
            };
            self.buffers.homes.push(home);
        }
        if self.instance.track_caller {
            self.location = Some(self.m.slot(8, 8)?);
        }
        self.m.prologue()?;
        if late {
            for index in 0..body.locals.len() {
                let class = self.class(self.buffers.tys[index])?;
                if let Home::Behind(slot) = self.buffers.homes[index]
                    && class.align > ALIGN
                    && !self.by_address(convention, index)
                {
                    self.settle(slot, class)?;
                }
            }
        }
        self.receive(convention)
    }

    /// Finds an address in the frame for a value with more alignment than the frame has, and keeps it in a slot.
    fn settle(&mut self, slot: Mem<M::Reg>, class: Class) -> Result {
        let room = self.m.slot(class.size + class.align - ALIGN, ALIGN)?;
        let address = M::FROM[0];
        self.m.address(address, room.plus((class.align - ALIGN) as i64)?)?;
        self.m.binary_constant(Op::And, address, !(class.align - 1), 8, false)?;
        self.m.store(slot, address, 8)
    }

    /// Room in the frame for a copy.
    fn room(&mut self, class: Class) -> Result<Home<M::Reg>> {
        if class.align <= ALIGN {
            return Ok(Home::At(self.m.slot(class.size, class.align)?));
        }
        let slot = self.m.slot(8, 8)?;
        self.settle(slot, class)?;
        Ok(Home::Behind(slot))
    }

    fn at_home(&mut self, home: Home<M::Reg>, through: M::Reg) -> Result<Mem<M::Reg>> {
        match home {
            Home::At(mem) => Ok(mem),
            Home::Behind(slot) => {
                self.m.load(through, slot, 8, false)?;
                Ok(Mem { base: through, offset: 0 })
            }
        }
    }

    /// Whether the frame gets only the address of this local.
    fn by_address(&self, convention: &Convention, local: usize) -> bool {
        if local == 0 {
            return matches!(convention.result, Way::Pointer(_));
        }
        let spread = self.body.spread.map_or(usize::MAX, Local::index);
        local <= self.body.args as usize
            && local < spread
            && matches!(convention.args.get(local - 1), Some(Way::Pointer(_)))
    }

    /// Stores the arguments, first those in registers, because the rest needs registers to work with.
    fn receive(&mut self, convention: &'p Convention) -> Result {
        if let (Way::Pointer(_), Home::Behind(slot)) = (convention.result, self.buffers.homes[0]) {
            self.m.store(slot, M::RESULT_ADDRESS.unwrap_or(M::ARGS[0]), 8)?;
        }
        if let Way::Unsupported(why) = convention.result {
            return Err(Skip(why));
        }
        for late in [false, true] {
            let mut ways = convention.args.iter();
            for local in 1..=self.body.args as usize {
                if self.body.spread.map(Local::index) == Some(local) {
                    let ty = self.buffers.tys[local];
                    let Shape::Struct { fields } = &self.layout(ty)?.shape else { return Err(Skip("no tuple")) };
                    let Home::At(home) = self.buffers.homes[local] else {
                        return Err(Skip("a spread tuple with a large alignment"));
                    };
                    for field in fields {
                        let way = ways.next().ok_or(Skip("fewer arguments than parameters"))?;
                        self.receive_one(convention, *way, home.plus(field.offset as i64)?, field.ty, late, true)?;
                    }
                } else {
                    let way = ways.next().ok_or(Skip("fewer arguments than parameters"))?;
                    let (Home::At(home) | Home::Behind(home)) = self.buffers.homes[local];
                    self.receive_one(convention, *way, home, self.buffers.tys[local], late, false)?;
                }
            }
            if let Some(location) = self.location {
                let way = ways.next().ok_or(Skip("no argument for the location"))?;
                self.receive_one(convention, *way, location, self.buffers.tys[0], late, false)?;
            }
        }
        Ok(())
    }

    /// `whole` asks for the value itself, even if only its address arrives.
    fn receive_one(
        &mut self,
        convention: &'p Convention,
        way: Way,
        home: Mem<M::Reg>,
        ty: TyId,
        late: bool,
        whole: bool,
    ) -> Result {
        match way {
            Way::Ignore => Ok(()),
            Way::Unsupported(why) => Err(Skip(why)),
            Way::Pieces { first, count, loose } => {
                let pieces = &convention.pieces[first as usize..][..count as usize];
                if loose {
                    // A whole register may be wider than what is left of the value.
                    let size = self.class(ty)?.size;
                    for piece in pieces {
                        let to = home.plus(piece.offset.into())?;
                        match piece.spot {
                            Spot::Int(n) if !late => {
                                self.store_low(to, M::ARGS[usize::from(n)], size - piece.offset as u64)?;
                            }
                            Spot::Stack(at) if late => {
                                let from = self.m.incoming(at)?;
                                self.m.load(M::A.ints[0], from, 8, false)?;
                                self.store_low(to, M::A.ints[0], size - piece.offset as u64)?;
                            }
                            _ => {}
                        }
                    }
                    return Ok(());
                }
                for piece in pieces {
                    let to = home.plus(piece.offset.into())?;
                    match piece.spot {
                        Spot::Int(n) if !late => self.m.store(to, M::ARGS[usize::from(n)], piece.prim.bytes)?,
                        Spot::Float(n) if !late => {
                            self.m.store_float(to, M::FLOAT_ARGS[usize::from(n)], piece.prim.bytes)?;
                        }
                        Spot::Stack(at) if late => {
                            let from = self.m.incoming(at)?;
                            if piece.prim.bytes == 16 {
                                self.m.load_float(M::A.floats[0], from, 16)?;
                                self.m.store_float(to, M::A.floats[0], 16)?;
                                continue;
                            }
                            self.m.load(M::A.ints[0], from, piece.prim.bytes, false)?;
                            self.m.store(to, M::A.ints[0], piece.prim.bytes)?;
                        }
                        _ => {}
                    }
                }
                Ok(())
            }
            Way::Pointer(spot) => {
                match spot {
                    Spot::Int(n) if !late && whole => {
                        // The rest comes when the registers are free.
                        let slot = self.m.slot(8, 8)?;
                        self.m.store(slot, M::ARGS[usize::from(n)], 8)?;
                        self.buffers.homes.push(Home::Behind(slot));
                    }
                    Spot::Int(n) if !late => self.m.store(home, M::ARGS[usize::from(n)], 8)?,
                    Spot::Stack(at) if late => {
                        let from = self.m.incoming(at)?;
                        self.m.load(M::A.ints[0], from, 8, false)?;
                        if !whole {
                            return self.m.store(home, M::A.ints[0], 8);
                        }
                        return Err(Skip("a spread argument by address on the stack"));
                    }
                    Spot::Int(_) if whole => {
                        let kept = self.body.locals.len();
                        let Home::Behind(slot) = self.buffers.homes.remove(kept) else {
                            return Err(Skip("a lost argument"));
                        };
                        self.m.load(M::FROM[0], slot, 8, false)?;
                        let size = self.class(ty)?.size;
                        self.m.copy_memory(home, Mem { base: M::FROM[0], offset: 0 }, size)?;
                    }
                    _ => {}
                }
                Ok(())
            }
            Way::Block { at, size } => {
                if late {
                    let from = self.m.incoming(at)?;
                    self.m.copy_memory(home, from, size.into())?;
                }
                Ok(())
            }
        }
    }

    /// Stores the low `bytes` of a register, which is lost.
    fn store_low(&mut self, mut to: Mem<M::Reg>, from: M::Reg, mut bytes: u64) -> Result {
        if bytes >= 8 {
            return self.m.store(to, from, 8);
        }
        for step in [4u8, 2, 1] {
            if bytes >= step.into() {
                self.m.store(to, from, step)?;
                to = to.plus(step.into())?;
                bytes -= u64::from(step);
                if bytes > 0 {
                    self.m.binary_constant(Op::Shr, from, 8 * u64::from(step), 8, false)?;
                }
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------- blocks

    /// The value of an operand that decides a branch, if the compiler knows it.
    fn known(&self, operand: &Operand) -> Option<u128> {
        match operand {
            Operand::Const { value } => match self.p.consts[self.filled.consts.get(value.index())?.index()].value {
                ConstValue::Bits { bits, .. } => Some(bits),
                _ => None,
            },
            Operand::Check { which } => Some(self.check(*which).into()),
            _ => None,
        }
    }

    pub fn check(&self, which: RuntimeCheck) -> bool {
        match which {
            RuntimeCheck::UndefinedBehaviour => self.p.meta.debug_assertions,
            RuntimeCheck::Overflow => self.p.meta.overflow_checks,
            RuntimeCheck::Contracts => false,
        }
    }

    /// Finds the blocks that can run.
    fn mark(&mut self) {
        let body = self.body;
        let mut work = std::mem::take(&mut self.buffers.work);
        self.buffers.live.clear();
        self.buffers.live.resize(body.blocks.len(), false);
        work.push(0);
        while let Some(at) = work.pop() {
            if std::mem::replace(&mut self.buffers.live[at as usize], true) {
                continue;
            }
            let end = &body.blocks[at as usize].end.kind;
            if let Some(Unwind::Cleanup { to }) = self.unwind(end) {
                work.push(to.0);
            }
            match end {
                TerminatorKind::Switch { on, values, targets } => match self.known(on) {
                    Some(value) => {
                        let chosen = values.iter().position(|one| *one == value).unwrap_or(values.len());
                        work.push(targets[chosen].0);
                    }
                    None => work.extend(targets.iter().filter(|to| !self.filled.dead.contains(to)).map(|to| to.0)),
                },
                TerminatorKind::Goto { to, .. }
                | TerminatorKind::Drop { to, .. }
                | TerminatorKind::Call { to: Some(to), .. }
                | TerminatorKind::Assert { to, .. }
                | TerminatorKind::FalseEdge { real: to, .. }
                | TerminatorKind::FalseUnwind { real: to, .. } => work.push(to.0),
                TerminatorKind::Asm { targets, .. } => work.extend(targets.iter().map(|to| to.0)),
                _ => {}
            }
        }
        self.buffers.work = work;
    }

    /// What a panic does that comes out of the end of a block.
    fn unwind(&self, end: &TerminatorKind) -> Option<Unwind> {
        let (unwind, link) = match end {
            TerminatorKind::Drop { unwind, link, .. }
            | TerminatorKind::Call { unwind, link, .. }
            | TerminatorKind::Assert { unwind, link, .. } => (*unwind, link),
            _ => return None,
        };
        (self.p.unwinds() && self.filled.links[link.index()] != Link::NoDrop).then_some(unwind)
    }

    /// Notes what a panic finds in the code from `start` to here.
    fn guard(&mut self, start: u32, unwind: Option<Unwind>) -> Result {
        let pad = match unwind {
            // A function that no panic leaves ends the program itself, but only after the search for a handler has passed here.
            Some(Unwind::Continue | Unwind::Unreachable) => None,
            Some(Unwind::Cleanup { to }) => {
                let pad = match self.buffers.cleanup[to.index()] {
                    Some(pad) => pad,
                    None => self.pad(Landing::Cleanup(to)),
                };
                self.buffers.cleanup[to.index()] = Some(pad);
                Some(pad)
            }
            Some(Unwind::Terminate { link, .. }) => {
                let Link::Code { inst } = self.filled.links[link.index()] else {
                    return Err(Skip("a panic that ends nowhere"));
                };
                Some(self.pad(Landing::Stop(inst)))
            }
            None => return Ok(()),
        };
        self.site(start, pad);
        Ok(())
    }

    /// Notes where the code from here on comes from.
    fn comes_from(&mut self, span: SpanId, scope: Scope) {
        if self.p.meta.debug.is_none() {
            return;
        }
        let row = Row { at: self.here(), span, scope };
        match self.buffers.rows.last_mut() {
            Some(last) if (last.span, last.scope) == (span, scope) => {}
            // The last one had no code.
            Some(last) if last.at == row.at => *last = row,
            _ => self.buffers.rows.push(row),
        }
    }

    pub fn here(&self) -> u32 {
        self.m.code().len() as u32
    }

    pub fn site(&mut self, start: u32, pad: Option<u32>) {
        self.site_until(start, self.here(), pad);
    }

    pub fn site_until(&mut self, start: u32, end: u32, pad: Option<u32>) {
        match self.buffers.sites.last_mut() {
            _ if start == end => {}
            Some(last) if last.end == start && last.pad == pad => last.end = end,
            _ => self.buffers.sites.push(Site { start, end, pad }),
        }
    }

    /// A landing pad whose code is still to come.
    fn pad(&mut self, landing: Landing) -> u32 {
        let pads = &mut self.buffers.pads;
        // There are at most two functions that end the program, and they are needed again and again.
        if matches!(landing, Landing::Stop(_))
            && let Some(at) = pads.iter().position(|pad| pad.landing == landing)
        {
            return at as u32;
        }
        pads.push(Pad { landing, at: 0 });
        pads.len() as u32 - 1
    }

    /// A landing pad here, for a panic that ends.
    pub fn catch(&mut self) -> u32 {
        let at = self.here();
        self.buffers.pads.push(Pad { landing: Landing::Catch, at });
        self.buffers.pads.len() as u32 - 1
    }

    fn exception(&mut self) -> Result<Mem<M::Reg>> {
        match self.exception {
            Some(slot) => Ok(slot),
            None => Ok(*self.exception.insert(self.m.slot(8, 8)?)),
        }
    }

    /// Writes the landing pads.
    fn landings(&mut self) -> Result {
        for index in 0..self.buffers.pads.len() {
            let landing = self.buffers.pads[index].landing;
            if landing != Landing::Catch {
                self.buffers.pads[index].at = self.here();
            }
            match landing {
                Landing::Cleanup(block) => {
                    let slot = self.exception()?;
                    self.m.store(slot, M::RESULTS[0], 8)?;
                    self.m.jump(Label(block.0))?;
                }
                Landing::Stop(inst) => self.stop(inst)?,
                Landing::Catch => {}
            }
        }
        Ok(())
    }

    /// Ends the program because a panic came where none may pass.
    fn stop(&mut self, inst: InstId) -> Result {
        if self.p.instances[inst.index()].track_caller {
            return Err(Skip("a panic that ends with a place"));
        }
        self.call_function(Target::Instance(inst), &[], None, None)?;
        self.m.trap()
    }

    fn blocks(&mut self) -> Result {
        self.mark();
        let body = self.body;
        self.buffers.cold.clear();
        for (at, block) in (0u32..).zip(&body.blocks) {
            if !self.buffers.live[at as usize] {
                continue;
            }
            self.m.bind(Label(at));
            self.tested = self.tested_by(block);
            self.condition = None;
            for statement in &block.statements {
                self.comes_from(statement.span, statement.scope);
                self.statement(&statement.kind)?;
            }
            self.comes_from(block.end.span, block.end.scope);
            let next = (at + 1..body.blocks.len() as u32).find(|next| self.buffers.live[*next as usize]);
            self.end(at, &block.end, next.map(Block))?;
        }
        Ok(())
    }

    /// The local that the block's end tests, if only its last statement writes it and the test is its only use.
    fn tested_by(&self, block: &'p BlockData) -> Option<Local> {
        let place = match &block.end.kind {
            TerminatorKind::Switch { on: Operand::Move { place }, .. } if place.projection.is_empty() => place,
            TerminatorKind::Assert { cond: Operand::Move { place }, .. }
                if matches!(place.projection[..], [Projection::Field { index: 1, .. }] | []) =>
            {
                place
            }
            _ => return None,
        };
        let last = block.statements.iter().rev().find_map(|statement| match &statement.kind {
            StatementKind::StorageDead { .. } | StatementKind::StorageLive { .. } | StatementKind::Nop => None,
            other => Some(other),
        })?;
        let StatementKind::Assign { to, value: Rvalue::Binary { op, .. } } = last else { return None };
        let checked = matches!(op, Binary::AddWithOverflow | Binary::SubWithOverflow | Binary::MulWithOverflow);
        let compared = matches!(op, Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge);
        let fits = if place.projection.is_empty() { compared } else { checked };
        (fits && to.local == place.local && to.projection.is_empty()).then_some(to.local)
    }

    fn go(&mut self, to: Block, next: Option<Block>) -> Result {
        if Some(to) == next { Ok(()) } else { self.m.jump(Label(to.0)) }
    }

    fn end(&mut self, at: u32, end: &'p Terminator, next: Option<Block>) -> Result {
        match &end.kind {
            TerminatorKind::Goto { to, .. }
            | TerminatorKind::FalseEdge { real: to, .. }
            | TerminatorKind::FalseUnwind { real: to, .. } => self.go(*to, next),
            TerminatorKind::Switch { on, values, targets } => self.switch(on, values, targets, next),
            TerminatorKind::Return => self.give_back(),
            TerminatorKind::Unreachable => self.m.trap(),
            TerminatorKind::UnwindResume => {
                let slot = self.exception()?;
                self.m.load(M::ARGS[0], slot, 8, false)?;
                let start = self.here();
                self.m.call(Symbol::Runtime("_Unwind_Resume"), None)?;
                self.guard(start, self.p.unwinds().then_some(Unwind::Continue))?;
                self.m.trap()
            }
            TerminatorKind::UnwindTerminate { link, .. } => match self.filled.links[link.index()] {
                Link::Code { inst } => self.stop(inst),
                _ => Err(Skip("a panic that ends nowhere")),
            },
            TerminatorKind::Drop { place, to, link, .. } => {
                let start = self.here();
                self.drop(place, &self.filled.links[link.index()], Label(to.0))?;
                self.guard(start, self.unwind(&end.kind))?;
                self.go(*to, next)
            }
            TerminatorKind::Call { func, args, result, to, fn_span, link, .. } => {
                let link = &self.filled.links[link.index()];
                // In a chain of methods on several lines, each call belongs to the line with its name.
                self.comes_from(*fn_span, end.scope);
                let span = self.body.caller(self.instance.track_caller, *fn_span, end.scope);
                let (start, sites) = (self.here(), self.buffers.sites.len());
                self.call(func, link, args, result, span)?;
                // `catch_unwind` has noted its own.
                if self.buffers.sites.len() == sites {
                    self.guard(start, self.unwind(&end.kind))?;
                }
                match to {
                    Some(to) => self.go(*to, next),
                    None => self.m.trap(),
                }
            }
            // rustc decides at this point whether arithmetic is checked, because the code may come from another crate.
            TerminatorKind::Assert { why, to, .. } if !self.p.meta.overflow_checks && is_optional(why) => {
                self.condition = None;
                self.go(*to, next)
            }
            TerminatorKind::Assert { cond, expected, to, .. } => {
                let label = self.m.label();
                if let Some(value) = self.known(cond) {
                    if (value != 0) != *expected {
                        self.m.jump(label)?;
                    }
                } else if let Some(condition) = self.condition.take() {
                    self.m.jump_if(if *expected { negated(condition)? } else { condition }, label)?;
                } else {
                    let (source, _) = self.source(cond, M::FROM)?;
                    let Source::At(mem) = source else { return Err(Skip("an assertion about a constant")) };
                    self.m.compare_memory(mem, 0, 1)?;
                    self.m.jump_if(if *expected { Cond::Eq } else { Cond::Ne }, label)?;
                }
                self.buffers.cold.push(Cold { label, block: at });
                self.go(*to, next)
            }
            TerminatorKind::TailCall { .. } => Err(Skip("a tail call")),
            TerminatorKind::Asm { template, operands, targets, .. } => {
                // Without instructions it only hides values from the optimizer.
                let texts = template.iter().map(|piece| match piece {
                    AsmPiece::Text { text } => self.p.str(*text),
                    AsmPiece::Operand { .. } => "operand",
                });
                let ([to], true) = (&targets[..], only_comments(&texts.collect::<String>())) else {
                    return Err(Skip("inline assembly"));
                };
                for operand in operands {
                    match operand {
                        AsmOperand::In { .. } | AsmOperand::Out { place: None, .. } => {}
                        AsmOperand::InOut { place: None, .. } => {}
                        AsmOperand::InOut { value, place: Some(place), .. } => {
                            let to = self.place(place, M::TO)?;
                            self.put(to, value)?;
                        }
                        _ => return Err(Skip("inline assembly")),
                    }
                }
                self.go(*to, next)
            }
            TerminatorKind::Yield { .. } | TerminatorKind::CoroutineDrop => Err(Skip("a coroutine in early form")),
        }
    }

    fn switch(&mut self, on: &'p Operand, values: &[u128], targets: &[Block], next: Option<Block>) -> Result {
        if let Some(value) = self.known(on) {
            let chosen = values.iter().position(|one| *one == value).unwrap_or(values.len());
            return self.go(targets[chosen], next);
        }
        if let Some(condition) = self.condition.take() {
            let ([0], [no, yes]) = (values, targets) else { return Err(Skip("a condition with other values")) };
            return if Some(*no) == next {
                self.m.jump_if(condition, Label(yes.0))
            } else {
                self.m.jump_if(negated(condition)?, Label(no.0))?;
                self.go(*yes, next)
            };
        }
        let (source, ty) = self.source(on, M::FROM)?;
        let Value::One(prim) = self.class(ty)?.value else { return Err(Skip("a switch on something else")) };
        let live = |walk: &Self, to: &Block| walk.buffers.live[to.index()];
        let last = targets.len() - 1;
        // If every value is listed, the last test decides nothing.
        let nothing_else = !live(self, &targets[last]) || {
            let block = &self.body.blocks[targets[last].index()];
            block.statements.is_empty() && block.end.kind == TerminatorKind::Unreachable
        };
        let arms = values.iter().zip(targets).filter(|(_, to)| live(self, to)).count();
        let mut left = arms;
        let mut loaded = false;
        for (value, to) in values.iter().zip(targets) {
            if !live(self, to) {
                continue;
            }
            left -= 1;
            if left == 0 && nothing_else {
                return self.go(*to, next);
            }
            match source {
                _ if prim.bytes == 16 => {
                    self.load_value(&source, Value::One(prim), M::A)?;
                    self.m.constant(M::B.ints[0], *value as u64)?;
                    self.m.constant(M::B.ints[1], (value >> 64) as u64)?;
                    self.m.wide_compare(Cond::Eq, M::A.ints, M::B.ints)?;
                }
                Source::At(mem) if arms == 1 => self.m.compare_memory(mem, *value as u64, prim.bytes)?,
                _ => {
                    if !loaded {
                        self.load_part(&source, 0, prim, M::A.ints[0], M::A.floats[0])?;
                        loaded = true;
                    }
                    self.m.compare_constant(M::A.ints[0], extended(*value as u64, prim), prim.bytes)?;
                }
            }
            if left == 0 && Some(*to) == next && live(self, &targets[last]) {
                return self.m.jump_if(Cond::Ne, Label(targets[last].0));
            }
            self.m.jump_if(Cond::Eq, Label(to.0))?;
        }
        if nothing_else { self.m.trap() } else { self.go(targets[last], next) }
    }

    fn give_back(&mut self) -> Result {
        let abi = self.instance.abi.ok_or(Skip("no calling convention"))?;
        let convention = &self.conventions[abi.index()];
        let home = self.buffers.homes[0];
        match (convention.result, home) {
            (Way::Ignore, _) => {}
            (Way::Pieces { first, count, loose }, Home::At(home)) => {
                let mut from = home;
                if loose {
                    from = self.m.slot(24, 8)?;
                    let size = self.class(self.buffers.tys[0])?.size;
                    self.m.copy_memory(from, home, size)?;
                }
                for piece in &convention.pieces[first as usize..][..count as usize] {
                    let at = from.plus(piece.offset.into())?;
                    let prim = if loose { Prim::WORD } else { piece.prim };
                    match piece.spot {
                        Spot::Int(n) => {
                            let to = *M::RESULTS.get(usize::from(n)).ok_or(Skip("a result of many registers"))?;
                            self.m.load(to, at, prim.bytes, prim.signed())?;
                        }
                        Spot::Float(n) => {
                            let to = *M::FLOAT_RESULTS.get(usize::from(n)).ok_or(Skip("a result of many registers"))?;
                            self.m.load_float(to, at, prim.bytes)?;
                        }
                        Spot::Stack(_) => return Err(Skip("a result on the stack")),
                    }
                }
            }
            (Way::Pointer(_), Home::Behind(slot)) => {
                if M::RESULT_ADDRESS.is_none() {
                    self.m.load(M::RESULTS[0], slot, 8, false)?;
                }
            }
            (Way::Unsupported(why), _) => return Err(Skip(why)),
            _ => return Err(Skip("a result of an unknown form")),
        }
        self.m.epilogue()
    }

    fn cold(&mut self) -> Result {
        let cold = std::mem::take(&mut self.buffers.cold);
        for Cold { label, block } in &cold {
            self.m.bind(*label);
            let end = &self.body.blocks[*block as usize].end;
            let TerminatorKind::Assert { why, link, .. } = &end.kind else { continue };
            self.comes_from(end.span, end.scope);
            let Link::Code { inst } = self.filled.links[link.index()] else { return Err(Skip("a panic to nowhere")) };
            let args: [Option<&Operand>; 2] = match why {
                Assertion::Bounds { len, index } => [Some(index), Some(len)],
                Assertion::Misaligned { required, found } => [Some(required), Some(found)],
                Assertion::InvalidEnum { value } => [Some(value), None],
                _ => [None, None],
            };
            let mut all: Vec<Arg<'p>> = args.into_iter().flatten().map(Arg::Operand).collect();
            if self.p.instances[inst.index()].track_caller {
                all.push(Arg::Location);
            }
            let span = self.body.caller(self.instance.track_caller, end.span, end.scope);
            let start = self.here();
            self.call_function(Target::Instance(inst), &all, None, span)?;
            self.guard(start, self.unwind(&end.kind))?;
            self.m.trap()?;
        }
        self.buffers.cold = cold;
        Ok(())
    }

    // ---------------------------------------------------------------- places and operands

    pub fn place(&mut self, place: &Place, registers: [M::Reg; 2]) -> Result<At<M::Reg>> {
        let [first, second] = registers;
        let mut ty = self.buffers.tys[place.local.index()];
        let mut mem = self.at_home(self.buffers.homes[place.local.index()], first)?;
        let mut metadata = Metadata::None;
        let mut variant = None;
        for step in &place.projection {
            let within = variant.take();
            match step {
                Projection::Deref => {
                    ty = self.pointee(ty)?;
                    metadata = Metadata::None;
                    if !self.class(ty)?.sized {
                        self.m.load(second, mem.plus(8)?, 8, false)?;
                        metadata = Metadata::Register;
                    }
                    self.m.load(first, mem, 8, false)?;
                    mem = Mem { base: first, offset: 0 };
                }
                Projection::Field { index, ty: slot } => {
                    let offset = self.field_offset(ty, within, *index)?;
                    let pack = self.p.pack(ty).unwrap_or(ANY);
                    ty = self.slot_ty(*slot);
                    if self.class(ty)?.sized {
                        metadata = Metadata::None;
                    } else if offset != 0 && self.ends_in_object(ty) {
                        let (least, most) = self.alignments(ty)?;
                        mem = self.align_field(registers, mem, offset, (least.min(pack), most.min(pack)))?;
                        continue;
                    }
                    mem = mem.plus(offset as i64)?;
                }
                Projection::Index { local } => {
                    let (of, stride, _) = self.element(ty)?;
                    let Home::At(index) = self.buffers.homes[local.index()] else {
                        return Err(Skip("an index of an unusual type"));
                    };
                    let through = if mem.base == first { second } else { first };
                    self.m.load(through, index, 8, false)?;
                    self.m.scaled(first, mem.base, through, stride, mem.offset.into())?;
                    mem = Mem { base: first, offset: 0 };
                    (ty, metadata) = (of, Metadata::None);
                }
                Projection::ConstantIndex { offset, from_end, .. } => {
                    let (of, stride, count) = self.element(ty)?;
                    match (from_end, metadata) {
                        (false, _) => mem = mem.plus((offset * stride) as i64)?,
                        (true, Metadata::None) => mem = mem.plus(((count - offset) * stride) as i64)?,
                        (true, Metadata::Register) => {
                            let offset = i64::from(mem.offset) - (offset * stride) as i64;
                            self.m.scaled(first, mem.base, second, stride, offset)?;
                            mem = Mem { base: first, offset: 0 };
                        }
                    }
                    (ty, metadata) = (of, Metadata::None);
                }
                Projection::Subslice { from, to, from_end, ty: part } => {
                    let (_, stride, _) = self.element(ty)?;
                    ty = self.slot_ty(*part);
                    mem = mem.plus((from * stride) as i64)?;
                    if metadata == Metadata::Register {
                        if !from_end {
                            return Err(Skip("a slice of a slice from its start"));
                        }
                        self.m.binary_constant(Op::Sub, second, from + to, 8, false)?;
                    }
                }
                Projection::Downcast { variant: to } => variant = Some(*to),
                Projection::OpaqueCast { ty: to } | Projection::UnwrapBinder { ty: to } => ty = self.slot_ty(*to),
                _ => return Err(Skip("a projection that no final body has")),
            }
        }
        Ok(At { mem, ty, metadata })
    }

    /// Where a field that ends in a trait object begins. Its offset moves up to the alignment that the vtable in the
    /// second register tells, within the limits. The address does not say enough: a packed struct can lie anywhere.
    fn align_field(
        &mut self,
        [first, table]: [M::Reg; 2],
        start: Mem<M::Reg>,
        offset: u64,
        (least, most): (u64, u64),
    ) -> Result<Mem<M::Reg>> {
        if least == most {
            return start.plus(offset.next_multiple_of(least) as i64);
        }
        let (kept, from) = (self.m.slot(8, 8)?, self.m.slot(8, 8)?);
        self.m.store(kept, table, 8)?;
        self.m.address(first, start)?;
        self.m.store(from, first, 8)?;
        self.m.load(table, Mem { base: table, offset: 16 }, 8, false)?;
        // Powers of two less one: `or` gives the larger one, `and` the smaller one.
        self.m.address(table, Mem { base: table, offset: -1 })?;
        if least > 1 {
            self.m.binary_constant(Op::Or, table, least - 1, 8, false)?;
        }
        if most < ANY {
            self.m.binary_constant(Op::And, table, most - 1, 8, false)?;
        }
        self.m.address(first, Mem { base: table, offset: 0 }.plus(offset as i64)?)?;
        self.m.invert(table, 8)?;
        self.m.binary(Op::And, first, table, 8, false)?;
        self.m.load(table, from, 8, false)?;
        self.m.binary(Op::Add, first, table, 8, false)?;
        self.m.load(table, kept, 8, false)?;
        Ok(Mem { base: first, offset: 0 })
    }

    /// The least and the largest alignment of a type that ends in a trait object. In between, it is that of the value
    /// behind the object.
    fn alignments(&self, ty: TyId) -> Result<(u64, u64)> {
        if let Type::Dyn { .. } = self.p.types[ty.index()] {
            return Ok((1, ANY));
        }
        let layout = self.layout(ty)?;
        let Shape::Struct { fields } = &layout.shape else { return Err(Skip("the alignment of an unusual type")) };
        let (least, most) = self.alignments(fields.last().ok_or(Skip("no such field"))?.ty)?;
        let pack = self.p.pack(ty).unwrap_or(ANY);
        Ok((least.min(pack).max(layout.align), most.min(pack).max(layout.align)))
    }

    /// Whether the last field of the last field, and so on, is a trait object.
    pub fn ends_in_object(&self, mut ty: TyId) -> bool {
        loop {
            if let Type::Dyn { .. } = self.p.types[ty.index()] {
                return true;
            }
            let Some(Layout { sized: false, shape: Shape::Struct { fields }, .. }) = self.p.layout(ty) else {
                return false;
            };
            let Some(last) = fields.last() else { return false };
            ty = last.ty;
        }
    }

    pub fn source(&mut self, operand: &'p Operand, registers: [M::Reg; 2]) -> Result<(Source<'p, M::Reg>, TyId)> {
        match operand {
            Operand::Copy { place } | Operand::Move { place } => {
                let at = self.place(place, registers)?;
                Ok((Source::At(at.mem), at.ty))
            }
            Operand::Const { value } => {
                let constant = &self.p.consts[self.filled.consts[value.index()].index()];
                let ty = constant.ty.ok_or(Skip("a constant without a type"))?;
                if let ConstValue::Memory { at, offset } = constant.value {
                    self.m.symbol(registers[0], Symbol::Memory(at), offset as i64, Distance::Here)?;
                    return Ok((Source::At(Mem { base: registers[0], offset: 0 }), ty));
                }
                Ok((Source::Const(&constant.value, 0), ty))
            }
            Operand::Check { which } => Ok((Source::Number(self.check(*which).into()), self.bool_ty()?)),
        }
    }

    fn bool_ty(&self) -> Result<TyId> {
        let at = self.p.types.iter().position(|ty| *ty == Type::Bool).ok_or(Skip("no bool"))?;
        Ok(TyId(at as u32))
    }

    /// A constant integer as [`Machine::load`] would load it.
    pub fn number(&self, operand: &Operand) -> Option<(u64, Prim)> {
        let Operand::Const { value } = operand else { return None };
        let constant = &self.p.consts[self.filled.consts[value.index()].index()];
        let (ConstValue::Bits { bits, .. }, Value::One(prim)) = (&constant.value, self.p.class(constant.ty?)?.value)
        else {
            return None;
        };
        (prim.bytes <= 8 && !prim.float()).then(|| (extended(*bits as u64, prim), prim))
    }

    pub fn alloc_address(&mut self, to: M::Reg, alloc: AllocId, offset: u64) -> Result {
        let (symbol, distance) = match self.p.allocs[alloc.index()] {
            Alloc::Memory { .. } => (Symbol::Memory(alloc), Distance::Here),
            Alloc::Vtable { memory, .. } => (Symbol::Memory(memory), Distance::Here),
            Alloc::Function { inst } => (Symbol::Function(inst), self.p.distance(inst)),
            Alloc::Static { def } => (Symbol::Static(def), self.p.static_distance(def)),
            // These are never read. Only their number counts.
            Alloc::TypeId { .. } => return self.m.constant(to, offset),
        };
        self.m.symbol(to, symbol, offset as i64, distance)
    }

    /// Loads one part of an operand. A constant float goes through the integer register.
    pub fn load_part(
        &mut self,
        source: &Source<'p, M::Reg>,
        offset: i32,
        prim: Prim,
        int: M::Reg,
        float: M::Float,
    ) -> Result {
        let number = match source {
            Source::At(mem) => {
                let at = mem.plus(offset.into())?;
                return if prim.float() {
                    self.m.load_float(float, at, prim.bytes)
                } else {
                    self.m.load(int, at, prim.bytes, prim.signed())
                };
            }
            Source::Unsized(mem, metadata) => {
                return if offset == 0 { self.m.address(int, *mem) } else { self.m.copy(int, *metadata) };
            }
            Source::Number(number) => *number,
            Source::Address(symbol) => return self.m.symbol(int, *symbol, 0, Distance::Here),
            Source::Const(value, base) => match (value, offset + base) {
                (ConstValue::Bits { bits, .. }, at) => extended((bits >> (8 * at)) as u64, prim),
                (ConstValue::Pointer { to, offset }, 0) => return self.alloc_address(int, *to, *offset),
                (ConstValue::Slice { to, .. }, 0) => return self.alloc_address(int, *to, 0),
                (ConstValue::Slice { len, .. }, 8) => *len,
                _ => return Err(Skip("a constant without a value")),
            },
        };
        self.m.constant(int, number)?;
        if prim.float() { self.m.float_bits(float, int, prim.bytes) } else { Ok(()) }
    }

    fn load_value(&mut self, source: &Source<'p, M::Reg>, value: Value, to: Set<M::Reg, M::Float>) -> Result {
        match value {
            Value::Nothing => Ok(()),
            Value::One(Prim { bytes: 16, kind }) => {
                if kind == PrimKind::Float {
                    return Err(Skip("a float of 128 bits"));
                }
                self.load_part(source, 0, Prim::WORD, to.ints[0], to.floats[0])?;
                self.load_part(source, 8, Prim::WORD, to.ints[1], to.floats[1])
            }
            Value::One(prim) => self.load_part(source, 0, prim, to.ints[0], to.floats[0]),
            Value::Two(a, b, offset) => {
                self.load_part(source, 0, a, to.ints[0], to.floats[0])?;
                self.load_part(source, offset, b, to.ints[1], to.floats[1])
            }
            Value::Memory => Err(Skip("a value that stays in memory")),
        }
    }

    /// Loads an operand of at most two parts.
    pub fn operand(&mut self, operand: &'p Operand, to: Set<M::Reg, M::Float>) -> Result<(TyId, Class)> {
        let (source, ty) = self.source(operand, M::FROM)?;
        let class = self.class(ty)?;
        self.load_value(&source, class.value, to)?;
        Ok((ty, class))
    }

    fn store_part(&mut self, at: Mem<M::Reg>, prim: Prim, int: M::Reg, float: M::Float) -> Result {
        if prim.float() { self.m.store_float(at, float, prim.bytes) } else { self.m.store(at, int, prim.bytes) }
    }

    fn store_value(&mut self, at: Mem<M::Reg>, value: Value, from: Set<M::Reg, M::Float>) -> Result {
        match value {
            Value::Nothing => Ok(()),
            Value::One(Prim { bytes: 16, .. }) => {
                self.m.store(at, from.ints[0], 8)?;
                self.m.store(at.plus(8)?, from.ints[1], 8)
            }
            Value::One(prim) => self.store_part(at, prim, from.ints[0], from.floats[0]),
            Value::Two(a, b, offset) => {
                self.store_part(at, a, from.ints[0], from.floats[0])?;
                self.store_part(at.plus(offset.into())?, b, from.ints[1], from.floats[1])
            }
            Value::Memory => Err(Skip("a value that stays in memory")),
        }
    }

    /// Stores what is in the registers of [`Machine::A`].
    pub fn store(&mut self, to: &Place, value: Value) -> Result {
        let at = self.place(to, M::TO)?;
        self.store_value(at.mem, value, M::A)
    }

    /// Stores the integer in the first register, in the width of the place.
    pub fn store_int(&mut self, to: &Place) -> Result {
        let at = self.place(to, M::TO)?;
        match self.class(at.ty)?.value {
            Value::One(prim) if prim.bytes <= 8 && !prim.float() => self.m.store(at.mem, M::A.ints[0], prim.bytes),
            _ => Err(Skip("an integer into something else")),
        }
    }

    /// Moves an operand into memory.
    pub fn put(&mut self, to: At<M::Reg>, operand: &'p Operand) -> Result {
        if let Some((number, prim)) = self.number(operand) {
            return self.m.store_constant(to.mem, number, prim.bytes);
        }
        let (source, ty) = self.source(operand, M::FROM)?;
        match self.class(ty)?.value {
            Value::Nothing => Ok(()),
            Value::Memory => {
                let Source::At(from) = source else { return Err(Skip("a constant without memory")) };
                // The type of a part of an array is that of the whole, so the target tells the size.
                self.m.copy_memory(to.mem, from, self.class(to.ty)?.size)
            }
            value => {
                self.load_value(&source, value, M::A)?;
                self.store_value(to.mem, value, M::A)
            }
        }
    }

    // ---------------------------------------------------------------- statements

    fn statement(&mut self, statement: &'p StatementKind) -> Result {
        match statement {
            StatementKind::Assign { to, value } => self.assign(to, value),
            StatementKind::SetDiscriminant { place, variant } => {
                let at = self.place(place, M::TO)?;
                self.set_discriminant(at, *variant)
            }
            StatementKind::CopyNonOverlapping { from, to, count } => {
                let of = self.pointee(self.operand_ty(from)?)?;
                self.copy_between(Symbol::Runtime("memcpy"), to, from, count, self.class(of)?.size)
            }
            _ => Ok(()),
        }
    }

    /// Calls `memcpy` or `memmove` for `count` values of `size` bytes.
    pub fn copy_between(
        &mut self,
        function: Symbol,
        to: &'p Operand,
        from: &'p Operand,
        count: &'p Operand,
        size: u64,
    ) -> Result {
        for (register, operand) in M::ARGS.iter().zip([to, from, count]) {
            let (source, _) = self.source(operand, M::FROM)?;
            self.load_part(&source, 0, Prim::WORD, *register, M::A.floats[0])?;
        }
        if size != 1 {
            self.m.binary_constant(Op::Mul, M::ARGS[2], size, 8, false)?;
        }
        self.m.call(function, None)
    }

    fn assign(&mut self, to: &'p Place, value: &'p Rvalue) -> Result {
        match value {
            Rvalue::Use { value } | Rvalue::UseWithoutRetag { value } | Rvalue::WrapBinder { value, .. } => {
                if self.class(self.place_ty(to)?)?.value == Value::Nothing {
                    return Ok(());
                }
                let at = self.place(to, M::TO)?;
                self.put(at, value)
            }
            Rvalue::CopyForDeref { place } | Rvalue::Reborrow { place, .. } => {
                let from = self.place(place, M::FROM)?;
                let value = self.class(from.ty)?.value;
                self.load_value(&Source::At(from.mem), value, M::A)?;
                self.store(to, value)
            }
            Rvalue::Ref { place, .. } | Rvalue::RawPtr { place, .. } => {
                let of = self.place(place, M::FROM)?;
                self.m.address(M::A.ints[0], of.mem)?;
                let value = if of.metadata == Metadata::Register {
                    self.m.copy(M::A.ints[1], M::FROM[1])?;
                    Value::Two(Prim::WORD, Prim::WORD, 8)
                } else {
                    Value::One(Prim::WORD)
                };
                self.store(to, value)
            }
            Rvalue::ThreadLocal { link, .. } => match &self.filled.links[link.index()] {
                Link::Static { def } => {
                    let is_program = self.p.is_program();
                    let distance = if is_program { self.p.static_distance(*def) } else { Distance::Loaded };
                    self.m.thread_local(M::A.ints[0], Symbol::Static(*def), distance)?;
                    self.store(to, Value::One(Prim::WORD))
                }
                _ => Err(Skip("a thread-local static of an unknown form")),
            },
            Rvalue::Cast { kind, value, to: ty, link } => self.cast(to, *kind, value, *ty, *link),
            Rvalue::Binary { op, a, b } => self.binary(to, *op, a, b),
            Rvalue::Unary { op, a } => self.unary(to, *op, a),
            Rvalue::Discriminant { place } => {
                let at = self.place(place, M::FROM)?;
                self.discriminant(at)?;
                self.store_int(to)
            }
            Rvalue::Repeat { value, .. } => self.repeat(to, value),
            Rvalue::Aggregate { kind, fields } => self.aggregate(to, *kind, fields),
        }
    }

    fn repeat(&mut self, to: &'p Place, value: &'p Operand) -> Result {
        let at = self.place(to, M::TO)?;
        let (of, stride, count) = self.element(at.ty)?;
        let size = self.class(at.ty)?.size;
        if size == 0 {
            return Ok(());
        }
        if let Some((number, prim)) = self.number(value)
            && size.is_multiple_of(8)
        {
            // The same bytes over and over, eight at a time.
            let copies = 8 / u32::from(prim.bytes);
            let bits = 8 * u32::from(prim.bytes);
            let low = if bits == 64 { number } else { number & ((1 << bits) - 1) };
            let word = (0..copies).fold(0, |word, at| word | low << (at * bits % 64));
            self.m.store_constant(at.mem, word, 8)?;
            return self.m.repeat(at.mem, 8, size);
        }
        self.put(At { mem: at.mem, ty: of, metadata: Metadata::None }, value)?;
        if count > 1 { self.m.repeat(at.mem, stride, size) } else { Ok(()) }
    }

    fn aggregate(&mut self, to: &'p Place, kind: Aggregate, fields: &'p [Operand]) -> Result {
        let at = self.place(to, M::TO)?;
        let variant = match kind {
            Aggregate::Array { of } => {
                let of = self.slot_ty(of);
                let stride = self.class(of)?.size;
                for (index, field) in (0..).zip(fields) {
                    self.put(At { mem: at.mem.plus((index * stride) as i64)?, ty: of, ..at }, field)?;
                }
                return Ok(());
            }
            Aggregate::RawPtr { .. } => {
                let [pointer, metadata] = fields else { return Err(Skip("a pointer of other parts")) };
                self.operand(pointer, M::A)?;
                self.m.store(at.mem, M::A.ints[0], 8)?;
                if self.class(self.operand_ty(metadata)?)?.value != Value::Nothing {
                    self.operand(metadata, M::A)?;
                    self.m.store(at.mem.plus(8)?, M::A.ints[0], 8)?;
                }
                return Ok(());
            }
            Aggregate::Adt { variant, field: Some(field), .. } => {
                let offset = self.field_offset(at.ty, Some(variant), field)?;
                let [value] = fields else { return Err(Skip("a union of several fields")) };
                let ty = self.operand_ty(value)?;
                return self.put(At { mem: at.mem.plus(offset as i64)?, ty, ..at }, value);
            }
            Aggregate::Adt { variant, .. } => Some(variant),
            Aggregate::Tuple | Aggregate::Closure { .. } | Aggregate::CoroutineClosure { .. } => None,
            Aggregate::Coroutine { .. } => None,
        };
        for (index, field) in (0..).zip(fields) {
            let ty = self.operand_ty_or_bool(field)?;
            if self.class(ty)?.value != Value::Nothing {
                let offset = self.field_offset(at.ty, variant, index)?;
                self.put(At { mem: at.mem.plus(offset as i64)?, ty, ..at }, field)?;
            }
        }
        match (kind, variant) {
            (_, Some(variant)) => self.set_discriminant(at, variant),
            // A coroutine starts in its first state.
            (Aggregate::Coroutine { .. }, None) => self.set_discriminant(at, 0),
            _ => Ok(()),
        }
    }

    fn operand_ty_or_bool(&self, operand: &Operand) -> Result<TyId> {
        if let Operand::Check { .. } = operand { self.bool_ty() } else { self.operand_ty(operand) }
    }

    fn set_discriminant(&mut self, at: At<M::Reg>, variant: u32) -> Result {
        let Variants::Many { tag, tag_offset, encoding, all } = &self.layout(at.ty)?.variants else { return Ok(()) };
        let prim = tag_prim(tag);
        let to = at.mem.plus(*tag_offset as i64)?;
        let value = match encoding {
            TagEncoding::Direct => all.get(variant as usize).and_then(|one| one.discriminant).unwrap_or(variant.into()),
            TagEncoding::Niche { untagged, .. } if *untagged == variant => return Ok(()),
            TagEncoding::Niche { first, start, .. } => start.wrapping_add(u128::from(variant.wrapping_sub(*first))),
        };
        if prim.bytes > 8 {
            self.m.store_constant(to, value as u64, 8)?;
            return self.m.store_constant(to.plus(8)?, (value >> 64) as u64, 8);
        }
        self.m.store_constant(to, extended(value as u64, prim), prim.bytes)
    }

    /// Leaves the discriminant of the enum at this place in the first register.
    pub fn discriminant(&mut self, at: At<M::Reg>) -> Result {
        let result = M::A.ints[0];
        match &self.layout(at.ty)?.variants {
            Variants::None => self.m.constant(result, 0),
            Variants::One { index } => self.m.constant(result, self.p.declared(at.ty, *index).unwrap_or(0) as u64),
            Variants::Many { tag, tag_offset, encoding, .. } => {
                let prim = tag_prim(tag);
                let from = at.mem.plus(*tag_offset as i64)?;
                let TagEncoding::Niche { untagged, first, last, start } = encoding else {
                    // No discriminant needs more than the low half, except in enums of an unstable kind.
                    return self.m.load(result, from, prim.bytes.min(8), prim.signed());
                };
                let (untagged, first, count) = (u64::from(*untagged), u64::from(*first), u64::from(last - first));
                let other = M::B.ints[0];
                if prim.bytes > 8 {
                    self.load_value(&Source::At(from), Value::One(prim), M::A)?;
                    self.m.constant(other, *start as u64)?;
                    self.m.constant(M::B.ints[1], (start >> 64) as u64)?;
                    self.m.wide(Op::Sub, M::A.ints, M::B.ints, false)?;
                    // Beyond 64 bits it is certainly no number of a variant.
                    self.m.constant(other, u64::MAX)?;
                    self.m.compare_constant(M::A.ints[1], 0, 8)?;
                    self.m.select(result, Cond::Eq, result, other)?;
                    self.m.compare_constant(result, count, 8)?;
                    self.m.constant(other, untagged)?;
                    self.m.address(result, Mem { base: result, offset: first as i32 })?;
                    return self.m.select(result, Cond::BelowEq, result, other);
                }
                let start = *start as u64;
                if count == 0 && first <= 1 && untagged <= 1 {
                    // Such as `Option<&T>`.
                    self.m.compare_memory(from, extended(start, prim), prim.bytes)?;
                    return self.m.set(result, if first == 1 { Cond::Eq } else { Cond::Ne });
                }
                self.m.load(result, from, prim.bytes, false)?;
                if start != 0 {
                    self.m.binary_constant(Op::Sub, result, start, prim.bytes, false)?;
                }
                if start != 0 && prim.bytes < 8 {
                    self.m.extend(result, prim.bytes, false)?;
                }
                self.m.compare_constant(result, count, prim.bytes)?;
                self.m.constant(other, untagged)?;
                if first != 0 {
                    self.m.address(result, Mem { base: result, offset: first as i32 })?;
                }
                self.m.select(result, Cond::BelowEq, result, other)
            }
        }
    }

    pub fn float_cast(&mut self, to: &'p Place, kind: Cast, value: &'p Operand, target: Value) -> Result {
        let (_, class) = self.operand(value, M::A)?;
        let (Value::One(from), Value::One(into)) = (class.value, target) else {
            return Err(Skip("a float cast of something else"));
        };
        let (int, float) = (M::A.ints[0], M::A.floats[0]);
        match kind {
            _ if from.float() && !matches!(from.bytes, 4 | 8) || into.float() && !matches!(into.bytes, 4 | 8) => {
                return Err(Skip("a float of 16 or 128 bits"));
            }
            Cast::FloatToInt if into.bytes == 16 => {
                // The value is in the first float register already. These functions stop at the limits as well.
                let name = match (from.bytes, into.signed()) {
                    (4, true) => "__fixsfti",
                    (4, false) => "__fixunssfti",
                    (_, true) => "__fixdfti",
                    (_, false) => "__fixunsdfti",
                };
                self.m.call(Symbol::Runtime(name), None)?;
            }
            Cast::IntToFloat if from.bytes == 16 => {
                let (source, _) = self.source(value, M::FROM)?;
                self.load_part(&source, 0, Prim::WORD, M::ARGS[0], float)?;
                self.load_part(&source, 8, Prim::WORD, M::ARGS[1], float)?;
                let name = match (into.bytes, from.signed()) {
                    (4, true) => "__floattisf",
                    (4, false) => "__floatuntisf",
                    (_, true) => "__floattidf",
                    (_, false) => "__floatuntidf",
                };
                self.m.call(Symbol::Runtime(name), None)?;
            }
            Cast::FloatToInt => self.m.float_to_int(int, float, from.bytes, into.bytes, into.signed())?,
            Cast::IntToFloat => self.m.int_to_float(float, int, into.bytes, from.bytes, from.signed())?,
            _ if from.bytes != into.bytes => self.m.float_resize(float, float, into.bytes)?,
            _ => {}
        }
        self.store(to, target)
    }

    fn cast(&mut self, to: &'p Place, kind: Cast, value: &'p Operand, ty: TySlot, link: Option<LinkSlot>) -> Result {
        let target = self.class(self.slot_ty(ty))?;
        let link = link.map(|link| &self.filled.links[link.index()]);
        match kind {
            Cast::ReifyFnPointer | Cast::ClosureFnPointer => {
                let Some(Link::Code { inst }) = link else { return Err(Skip("a pointer to an unknown function")) };
                self.m.symbol(M::A.ints[0], Symbol::Function(*inst), 0, self.p.distance(*inst))?;
                self.store(to, target.value)
            }
            Cast::Unsize => {
                let (_, class) = self.operand(value, M::A)?;
                let second = M::A.ints[1];
                match (link, class.value) {
                    (Some(Link::Length { len }), Value::One(_)) => self.m.constant(second, *len)?,
                    (Some(Link::Vtable { memory }), Value::One(_)) => self.alloc_address(second, *memory, 0)?,
                    (Some(Link::SameVtable), Value::Two(..)) => {}
                    (Some(Link::SuperVtable { entry }), Value::Two(..)) => {
                        self.m.load(second, Mem { base: second, offset: 8 * *entry as i32 }, 8, false)?;
                    }
                    _ => return Err(Skip("an unsizing cast of a larger struct")),
                }
                match target.value {
                    Value::Two(..) => self.store(to, target.value),
                    _ => Err(Skip("an unsizing cast of a larger struct")),
                }
            }
            Cast::Transmute | Cast::BoxDerefTransmute | Cast::Subtype => {
                let at = self.place(to, M::TO)?;
                self.put(at, value)
            }
            Cast::IntToInt => {
                if let (Some((number, _)), Value::One(prim @ Prim { bytes: ..=8, .. })) =
                    (self.number(value), target.value)
                {
                    let at = self.place(to, M::TO)?;
                    return self.m.store_constant(at.mem, extended(number, prim), prim.bytes);
                }
                let (_, class) = self.operand(value, M::A)?;
                let (Value::One(from), Value::One(into)) = (class.value, target.value) else {
                    return Err(Skip("an integer cast of something else"));
                };
                if into.bytes == 16 && from.bytes < 16 {
                    if from.signed() {
                        self.m.copy(M::A.ints[1], M::A.ints[0])?;
                        self.m.binary_constant(Op::Shr, M::A.ints[1], 63, 8, true)?;
                    } else {
                        self.m.constant(M::A.ints[1], 0)?;
                    }
                }
                self.store(to, target.value)
            }
            Cast::FloatToInt | Cast::IntToFloat | Cast::FloatToFloat => self.float_cast(to, kind, value, target.value),
            // Pointers of all kinds. A wide one may lose its metadata.
            _ => {
                self.operand(value, M::A)?;
                self.store(to, target.value)
            }
        }
    }

    fn unary(&mut self, to: &'p Place, op: Unary, a: &'p Operand) -> Result {
        let [low, high] = M::A.ints;
        if op == Unary::PtrMetadata {
            let (source, ty) = self.source(a, M::FROM)?;
            let Value::Two(..) = self.class(ty)?.value else { return Ok(()) };
            self.load_part(&source, 8, Prim::WORD, low, M::A.floats[0])?;
            return self.store(to, Value::One(Prim::WORD));
        }
        let (source, ty) = self.source(a, M::FROM)?;
        let Value::One(prim) = self.class(ty)?.value else { return Err(Skip("arithmetic on something else")) };
        if prim.float() {
            if prim.bytes > 8 {
                return Err(Skip("a float of 128 bits"));
            }
            // Only the sign changes, also that of NaN.
            let bits = Prim { bytes: prim.bytes, kind: PrimKind::Unsigned };
            self.load_part(&source, 0, bits, low, M::A.floats[0])?;
            self.m.binary_constant(Op::Xor, low, 1 << (8 * u32::from(prim.bytes) - 1), prim.bytes, false)?;
            return self.store(to, Value::One(bits));
        }
        self.load_value(&source, Value::One(prim), M::A)?;
        match (op, prim.bytes) {
            (Unary::Not, 16) => {
                self.m.invert(low, 8)?;
                self.m.invert(high, 8)?;
            }
            (Unary::Not, _) if self.p.types[ty.index()] == Type::Bool => {
                self.m.binary_constant(Op::Xor, low, 1, 1, false)?;
            }
            (Unary::Not, bytes) => self.m.invert(low, bytes)?,
            (_, 16) => {
                self.m.copy(M::B.ints[0], low)?;
                self.m.copy(M::B.ints[1], high)?;
                self.m.constant(low, 0)?;
                self.m.constant(high, 0)?;
                self.m.wide(Op::Sub, M::A.ints, M::B.ints, false)?;
            }
            (_, bytes) => self.m.negate(low, bytes)?,
        }
        self.store(to, Value::One(prim))
    }

    fn binary(&mut self, to: &'p Place, op: Binary, a: &'p Operand, b: &'p Operand) -> Result {
        let ty = self.operand_ty_or_bool(a)?;
        match self.class(ty)?.value {
            Value::One(prim) if prim.float() => self.float_binary(to, op, a, b, prim),
            Value::One(prim) if prim.bytes == 16 => self.wide_binary(to, op, a, b, prim),
            Value::One(prim) => self.int_binary(to, op, a, b, prim, ty),
            Value::Two(..) if matches!(op, Binary::Eq | Binary::Ne) => {
                self.operand(a, M::A)?;
                self.operand(b, M::B)?;
                let ([low, high], [other_low, other_high]) = (M::A.ints, M::B.ints);
                self.m.binary(Op::Xor, low, other_low, 8, false)?;
                self.m.binary(Op::Xor, high, other_high, 8, false)?;
                self.m.binary(Op::Or, low, high, 8, false)?;
                self.m.compare_constant(low, 0, 8)?;
                self.decide(to, if op == Binary::Eq { Cond::Eq } else { Cond::Ne })
            }
            Value::Two(..) if op == Binary::Offset => self.int_binary(to, op, a, b, Prim::WORD, ty),
            _ => Err(Skip("arithmetic on something else")),
        }
    }

    /// Keeps a condition for the end of the block, or stores it.
    fn decide(&mut self, to: &'p Place, cond: Cond) -> Result {
        if self.tested == Some(to.local) && to.projection.is_empty() {
            self.condition = Some(cond);
            return Ok(());
        }
        self.m.set(M::A.ints[0], cond)?;
        self.store(to, Value::One(Prim::BOOL))
    }

    fn int_binary(
        &mut self,
        to: &'p Place,
        op: Binary,
        a: &'p Operand,
        b: &'p Operand,
        prim: Prim,
        ty: TyId,
    ) -> Result {
        let (left, right) = (M::A.ints[0], M::B.ints[0]);
        let (bytes, signed) = (prim.bytes, prim.signed());
        let (source, _) = self.source(a, M::FROM)?;
        self.load_part(&source, 0, prim, left, M::A.floats[0])?;
        let constant = self.number(b).map(|(number, _)| number);
        if constant.is_none() {
            let (source, ty) = self.source(b, M::FROM)?;
            let Value::One(prim) = self.class(ty)?.value else { return Err(Skip("arithmetic on something else")) };
            // Of a 128-bit distance only the low bits matter.
            let prim = if prim.bytes == 16 { Prim::WORD } else { prim };
            self.load_part(&source, 0, prim, right, M::B.floats[0])?;
        }
        let plain = match op {
            Binary::Add | Binary::AddUnchecked => Op::Add,
            Binary::Sub | Binary::SubUnchecked => Op::Sub,
            Binary::Mul | Binary::MulUnchecked => Op::Mul,
            Binary::BitXor => Op::Xor,
            Binary::BitAnd => Op::And,
            Binary::BitOr => Op::Or,
            Binary::Div | Binary::Rem => {
                if let Some(number) = constant {
                    self.m.constant(right, number)?;
                }
                self.m.binary(if op == Binary::Div { Op::Div } else { Op::Rem }, left, right, bytes, signed)?;
                return self.store(to, Value::One(prim));
            }
            Binary::Shl | Binary::ShlUnchecked | Binary::Shr | Binary::ShrUnchecked => {
                let op = if matches!(op, Binary::Shl | Binary::ShlUnchecked) { Op::Shl } else { Op::Shr };
                let mask = 8 * u64::from(bytes) - 1;
                match constant {
                    Some(number) => self.m.binary_constant(op, left, number & mask, bytes, signed)?,
                    None => {
                        if bytes < 4 {
                            self.m.binary_constant(Op::And, right, mask, 4, false)?;
                        }
                        self.m.binary(op, left, right, bytes, signed)?;
                    }
                }
                return self.store(to, Value::One(prim));
            }
            Binary::AddWithOverflow | Binary::SubWithOverflow | Binary::MulWithOverflow => {
                if let Some(number) = constant {
                    self.m.constant(right, number)?;
                }
                let op = match op {
                    Binary::AddWithOverflow => Op::Add,
                    Binary::SubWithOverflow => Op::Sub,
                    _ => Op::Mul,
                };
                let cond = self.m.checked(op, left, right, bytes, signed)?;
                if self.tested == Some(to.local) && to.projection.is_empty() {
                    // Stores leave the flags alone.
                    self.condition = Some(cond);
                } else {
                    self.m.set(M::A.ints[1], cond)?;
                }
                // Either of the two can come first in memory.
                let at = self.place(to, M::TO)?;
                let offset = self.field_offset(at.ty, None, 0)?;
                self.m.store(at.mem.plus(offset as i64)?, left, bytes)?;
                if self.condition.is_none() {
                    let offset = self.field_offset(at.ty, None, 1)?;
                    self.m.store(at.mem.plus(offset as i64)?, M::A.ints[1], 1)?;
                }
                return Ok(());
            }
            Binary::Offset => {
                let size = self.class(self.pointee(ty)?)?.size;
                match constant {
                    Some(number) => {
                        let distance = (number as i64).wrapping_mul(size as i64);
                        let distance = i32::try_from(distance).map_err(|_| Skip("an offset beyond 2 GiB"))?;
                        self.m.address(left, Mem { base: left, offset: distance })?;
                    }
                    None => self.m.scaled(left, left, right, size, 0)?,
                }
                return self.store(to, Value::One(Prim::WORD));
            }
            Binary::Cmp => {
                self.compare(left, right, constant, bytes)?;
                let (less, more) = if signed { (Cond::Lt, Cond::Gt) } else { (Cond::Below, Cond::Above) };
                self.m.set(right, less)?;
                self.m.set(left, more)?;
                self.m.binary(Op::Sub, left, right, 4, false)?;
                return self.store_int(to);
            }
            Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge => {
                self.compare(left, right, constant, bytes)?;
                return self.decide(to, condition(op, signed));
            }
        };
        match constant {
            Some(number) => self.m.binary_constant(plain, left, number, bytes, signed)?,
            None => self.m.binary(plain, left, right, bytes, signed)?,
        }
        self.store(to, Value::One(prim))
    }

    fn compare(&mut self, left: M::Reg, right: M::Reg, constant: Option<u64>, bytes: u8) -> Result {
        match constant {
            Some(number) => self.m.compare_constant(left, number, bytes),
            None => self.m.compare(left, right, bytes),
        }
    }

    fn wide_binary(&mut self, to: &'p Place, op: Binary, a: &'p Operand, b: &'p Operand, prim: Prim) -> Result {
        let signed = prim.signed();
        let plain = match op {
            Binary::Add | Binary::AddUnchecked => Op::Add,
            Binary::Sub | Binary::SubUnchecked => Op::Sub,
            Binary::Mul | Binary::MulUnchecked => Op::Mul,
            Binary::BitXor => Op::Xor,
            Binary::BitAnd => Op::And,
            Binary::BitOr => Op::Or,
            Binary::Shl | Binary::ShlUnchecked | Binary::Shr | Binary::ShrUnchecked => {
                self.operand(a, M::A)?;
                let (source, ty) = self.source(b, M::FROM)?;
                let Value::One(distance) = self.class(ty)?.value else { return Err(Skip("a distance")) };
                let distance = if distance.bytes == 16 { Prim::WORD } else { distance };
                self.load_part(&source, 0, distance, M::B.ints[0], M::B.floats[0])?;
                let op = if matches!(op, Binary::Shl | Binary::ShlUnchecked) { Op::Shl } else { Op::Shr };
                self.m.wide(op, M::A.ints, M::B.ints, signed)?;
                return self.store(to, Value::One(prim));
            }
            Binary::Div | Binary::Rem => {
                self.wide_arguments(a, b)?;
                let name = match (op, signed) {
                    (Binary::Div, false) => "__udivti3",
                    (Binary::Div, true) => "__divti3",
                    (_, false) => "__umodti3",
                    (_, true) => "__modti3",
                };
                self.m.call(Symbol::Runtime(name), None)?;
                return self.store(to, Value::One(prim));
            }
            Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge => {
                self.operand(a, M::A)?;
                self.operand(b, M::B)?;
                let cond = self.m.wide_compare(condition(op, signed), M::A.ints, M::B.ints)?;
                return self.decide(to, cond);
            }
            Binary::AddWithOverflow | Binary::SubWithOverflow => {
                self.operand(a, M::A)?;
                self.operand(b, M::B)?;
                let op = if op == Binary::AddWithOverflow { Op::Add } else { Op::Sub };
                let cond = self.m.wide_checked(op, M::A.ints, M::B.ints, signed)?;
                self.m.set(M::B.ints[0], cond)?;
                return self.store_checked(to, prim);
            }
            Binary::MulWithOverflow => {
                let overflow = self.m.slot(4, 4)?;
                self.wide_arguments(a, b)?;
                self.m.address(M::ARGS[4], overflow)?;
                let name = if signed { "__muloti4" } else { "__rust_u128_mulo" };
                self.m.call(Symbol::Runtime(name), None)?;
                self.m.load(M::B.ints[0], overflow, 1, false)?;
                return self.store_checked(to, prim);
            }
            Binary::Cmp => {
                let less = self.m.slot(1, 1)?;
                for (cond, last) in [(Cond::Lt, false), (Cond::Gt, true)] {
                    self.operand(a, M::A)?;
                    self.operand(b, M::B)?;
                    let cond = match (cond, signed) {
                        (Cond::Lt, false) => Cond::Below,
                        (Cond::Gt, false) => Cond::Above,
                        _ => cond,
                    };
                    let cond = self.m.wide_compare(cond, M::A.ints, M::B.ints)?;
                    self.m.set(M::A.ints[0], cond)?;
                    if !last {
                        self.m.store(less, M::A.ints[0], 1)?;
                    }
                }
                self.m.load(M::B.ints[0], less, 1, false)?;
                self.m.binary(Op::Sub, M::A.ints[0], M::B.ints[0], 4, false)?;
                return self.store_int(to);
            }
            _ => return Err(Skip("a rare operation on 128 bits")),
        };
        self.operand(a, M::A)?;
        self.operand(b, M::B)?;
        self.m.wide(plain, M::A.ints, M::B.ints, signed)?;
        self.store(to, Value::One(prim))
    }

    /// Loads two operands of 128 bits into the first four argument registers.
    fn wide_arguments(&mut self, a: &'p Operand, b: &'p Operand) -> Result {
        for (operand, [low, high]) in [(a, [0, 1]), (b, [2, 3])] {
            let (source, _) = self.source(operand, M::FROM)?;
            self.load_part(&source, 0, Prim::WORD, M::ARGS[low], M::A.floats[0])?;
            self.load_part(&source, 8, Prim::WORD, M::ARGS[high], M::A.floats[0])?;
        }
        Ok(())
    }

    /// Stores 128 bits and the flag in the first register of the second operand.
    fn store_checked(&mut self, to: &'p Place, prim: Prim) -> Result {
        let at = self.place(to, M::TO)?;
        let (value, flag) = (self.field_offset(at.ty, None, 0)?, self.field_offset(at.ty, None, 1)?);
        self.m.store(at.mem.plus(flag as i64)?, M::B.ints[0], 1)?;
        self.store_value(at.mem.plus(value as i64)?, Value::One(prim), M::A)
    }

    fn float_binary(&mut self, to: &'p Place, op: Binary, a: &'p Operand, b: &'p Operand, prim: Prim) -> Result {
        if !matches!(prim.bytes, 4 | 8) {
            return Err(Skip("a float of 16 or 128 bits"));
        }
        self.operand(a, M::A)?;
        self.operand(b, M::B)?;
        let (left, right) = (M::A.floats[0], M::B.floats[0]);
        let plain = match op {
            Binary::Add => FloatOp::Add,
            Binary::Sub => FloatOp::Sub,
            Binary::Mul => FloatOp::Mul,
            Binary::Div => FloatOp::Div,
            Binary::Rem => {
                // The operands are in the first two float registers already, and so is the result.
                if [left, right] != [M::FLOAT_ARGS[0], M::FLOAT_ARGS[1]] {
                    return Err(Skip("a float remainder"));
                }
                self.m.call(Symbol::Runtime(if prim.bytes == 4 { "fmodf" } else { "fmod" }), None)?;
                return self.store(to, Value::One(prim));
            }
            _ => {
                let cond = condition(op, true);
                self.m.float_compare(cond, M::A.ints[0], left, right, prim.bytes)?;
                return self.store(to, Value::One(Prim::BOOL)).map(|()| self.tested_in_memory(to));
            }
        };
        self.m.float(plain, left, right, prim.bytes)?;
        self.store(to, Value::One(prim))
    }

    /// The end of the block finds the result in memory, as usual.
    fn tested_in_memory(&mut self, _: &Place) {
        self.condition = None;
    }

    // ---------------------------------------------------------------- calls

    fn drop(&mut self, place: &'p Place, link: &'p Link, done: Label) -> Result {
        let inst = match link {
            Link::NoDrop => return Ok(()),
            Link::Code { inst } => *inst,
            _ => return Err(Skip("a drop of an unknown form")),
        };
        let at = self.place(place, M::FROM)?;
        if let Callee::Virtual(entry) = self.p.callees[inst.index()] {
            // A vtable says 0 if there is nothing to drop.
            let [_, table] = M::FROM;
            self.m.load(table, Mem { base: table, offset: 8 * entry as i32 }, 8, false)?;
            self.m.compare_constant(table, 0, 8)?;
            self.m.jump_if(Cond::Eq, done)?;
            self.m.address(M::ARGS[0], at.mem)?;
            return self.m.call_register(table);
        }
        self.m.address(M::ARGS[0], at.mem)?;
        if at.metadata == Metadata::Register {
            self.m.copy(M::ARGS[1], M::FROM[1])?;
        }
        self.m.call(Symbol::Function(inst), None)
    }

    fn call(
        &mut self,
        func: &'p Operand,
        link: &'p Link,
        args: &'p [Operand],
        result: &'p Place,
        span: Option<SpanId>,
    ) -> Result {
        let target = match link {
            Link::NoDrop => return Ok(()),
            Link::Code { inst } => match self.p.callees[inst.index()] {
                Callee::Intrinsic(known) => return self.intrinsic(known, *inst, args, result, span),
                Callee::Unknown => return self.behind(*inst, args, result, span),
                _ => Target::Instance(*inst),
            },
            Link::Variadic { inst, abi } => Target::Variadic(*inst, *abi),
            Link::Indirect { abi } => Target::Pointer(func, *abi),
            _ => return Err(Skip("a call of an unknown form")),
        };
        let all = self.arguments(target, args)?;
        self.call_function(target, &all, Some(result), span)
    }

    /// Calls the Rust function that stands behind an intrinsic.
    pub fn behind(&mut self, inst: InstId, args: &'p [Operand], result: &'p Place, span: Option<SpanId>) -> Result {
        let behind = self.p.instances[inst.index()].behind.ok_or(Skip("an intrinsic without code here"))?;
        let all = self.arguments(Target::Instance(behind), args)?;
        self.call_function(Target::Instance(behind), &all, Some(result), span)
    }

    fn abi(&self, target: Target<'p>) -> Result<AbiId> {
        match target {
            Target::Instance(inst) => {
                self.p.instances[inst.index()].abi.ok_or(Skip("a callee without a calling convention"))
            }
            Target::Variadic(_, abi) | Target::Pointer(_, abi) => Ok(abi),
        }
    }

    /// The arguments as they travel: a closure's come out of their tuple, and the location is added.
    pub fn arguments(&self, target: Target<'p>, args: &'p [Operand]) -> Result<Vec<Arg<'p>>> {
        let abi = &self.p.abis[self.abi(target)?.index()];
        let location = match target {
            Target::Instance(inst) => self.p.instances[inst.index()].track_caller,
            _ => false,
        };
        let passed = abi.args.len() - usize::from(location);
        let mut all: Vec<Arg<'p>> = args.iter().map(Arg::Operand).collect();
        if let Some(last @ (Operand::Copy { .. } | Operand::Move { .. } | Operand::Const { .. })) = args.last() {
            let ty = self.operand_ty(last)?;
            if matches!(self.p.types[ty.index()], Type::Tuple { .. })
                && (passed != args.len() || abi.args[passed - 1].ty != ty)
            {
                all.pop();
                if let Shape::Struct { fields } = &self.layout(ty)?.shape {
                    all.extend(fields.iter().map(|field| Arg::Field {
                        of: last,
                        offset: field.offset as i32,
                        ty: field.ty,
                    }));
                }
            }
        }
        if location {
            all.push(Arg::Location);
        }
        if all.len() != abi.args.len() {
            return Err(Skip("a call with another number of arguments"));
        }
        Ok(all)
    }

    fn argument(
        &mut self,
        arg: Arg<'p>,
        span: Option<SpanId>,
        registers: [M::Reg; 2],
    ) -> Result<(Source<'p, M::Reg>, Option<TyId>)> {
        match arg {
            Arg::Operand(Operand::Copy { place } | Operand::Move { place }) => {
                let at = self.place(place, registers)?;
                let source = match at.metadata {
                    Metadata::None => Source::At(at.mem),
                    Metadata::Register => Source::Unsized(at.mem, registers[1]),
                };
                Ok((source, Some(at.ty)))
            }
            Arg::Operand(operand) => self.source(operand, registers).map(|(source, ty)| (source, Some(ty))),
            Arg::Field { of, offset, ty } => {
                let source = match self.source(of, registers)?.0 {
                    Source::At(mem) => Source::At(mem.plus(offset.into())?),
                    Source::Const(value, base) => Source::Const(value, base + offset),
                    other => other,
                };
                Ok((source, Some(ty)))
            }
            Arg::Location => match (span, self.location) {
                (Some(span), _) => Ok((Source::Address(Symbol::Caller(span)), None)),
                (None, Some(own)) => Ok((Source::At(own), None)),
                (None, None) => Err(Skip("a call from nowhere")),
            },
        }
    }

    pub fn call_function(
        &mut self,
        target: Target<'p>,
        args: &[Arg<'p>],
        result: Option<&'p Place>,
        span: Option<SpanId>,
    ) -> Result {
        let abi = self.abi(target)?;
        let convention = &self.conventions[abi.index()];
        let [address, table] = M::FROM;
        // What needs registers to work with comes first: values on the stack and copies.
        let mut copies: [Option<Home<M::Reg>>; 16] = [None; 16];
        for (index, (way, arg)) in convention.args.iter().zip(args).enumerate() {
            match *way {
                Way::Ignore => {}
                Way::Unsupported(why) => return Err(Skip(why)),
                Way::Pointer(spot) => {
                    let moved = match arg {
                        Arg::Operand(operand) | Arg::Field { of: operand, .. } => {
                            matches!(operand, Operand::Move { .. })
                        }
                        Arg::Location => false,
                    };
                    let mut value = None;
                    if !moved {
                        // The callee may change its argument, so it gets a copy.
                        let ty = match arg {
                            Arg::Operand(operand) => self.operand_ty(operand)?,
                            Arg::Field { ty, .. } => *ty,
                            Arg::Location => return Err(Skip("a location by address")),
                        };
                        let class = self.class(ty)?;
                        let copy = self.room(class)?;
                        let to = self.at_home(copy, M::TO[0])?;
                        let Source::At(from) = self.argument(*arg, span, M::FROM)?.0 else {
                            return Err(Skip("a constant by address"));
                        };
                        self.m.copy_memory(to, from, class.size)?;
                        value = Some(copy);
                        *copies.get_mut(index).ok_or(Skip("more than 16 arguments"))? = value;
                    }
                    if let Spot::Stack(at) = spot {
                        let from = match value {
                            Some(copy) => self.at_home(copy, M::FROM[0])?,
                            None => match self.argument(*arg, span, M::FROM)?.0 {
                                Source::At(from) => from,
                                _ => return Err(Skip("a constant by address")),
                            },
                        };
                        self.m.address(M::A.ints[0], from)?;
                        let to = self.m.outgoing(at, 8);
                        self.m.store(to, M::A.ints[0], 8)?;
                    }
                }
                Way::Block { at, size } => {
                    let Source::At(from) = self.argument(*arg, span, M::FROM)?.0 else {
                        return Err(Skip("a constant by value on the stack"));
                    };
                    let to = self.m.outgoing(at, size);
                    self.m.copy_memory(to, from, size.into())?;
                }
                Way::Pieces { first, count, loose } => {
                    let pieces = &convention.pieces[first as usize..][..count as usize];
                    if loose {
                        let (source, ty) = self.argument(*arg, span, M::FROM)?;
                        let Source::At(from) = source else { return Err(Skip("a small struct as a constant")) };
                        let copy = self.m.slot(24, 8)?;
                        self.m.copy_memory(copy, from, self.class(ty.ok_or(Skip("a location"))?)?.size)?;
                        *copies.get_mut(index).ok_or(Skip("more than 16 arguments"))? = Some(Home::At(copy));
                    }
                    for piece in pieces {
                        let Spot::Stack(at) = piece.spot else { continue };
                        let source = match copies.get(index) {
                            Some(Some(copy)) => Source::At(self.at_home(*copy, M::FROM[0])?),
                            _ => self.argument(*arg, span, M::FROM)?.0,
                        };
                        if piece.prim.bytes == 16 {
                            self.load_part(&source, piece.offset, piece.prim, M::A.ints[0], M::A.floats[0])?;
                            let to = self.m.outgoing(at, 16);
                            self.m.store_float(to, M::A.floats[0], 16)?;
                            continue;
                        }
                        // Eight bytes of a float are as good as eight bytes of an integer.
                        let kind = if piece.prim.signed() { PrimKind::Signed } else { PrimKind::Unsigned };
                        let prim = Prim { bytes: if loose { 8 } else { piece.prim.bytes }, kind };
                        self.load_part(&source, piece.offset, prim, M::A.ints[0], M::A.floats[0])?;
                        let to = self.m.outgoing(at, 8);
                        self.m.store(to, M::A.ints[0], 8)?;
                    }
                }
            }
        }
        // From here on, only the two registers of a place are free.
        for (index, (way, arg)) in convention.args.iter().zip(args).enumerate() {
            let copy = copies.get(index).copied().flatten();
            match *way {
                Way::Pointer(Spot::Int(n)) => {
                    let from = match copy {
                        Some(copy) => self.at_home(copy, M::FROM[0])?,
                        None => match self.argument(*arg, span, M::FROM)?.0 {
                            Source::At(from) => from,
                            _ => return Err(Skip("a constant by address")),
                        },
                    };
                    self.m.address(M::ARGS[usize::from(n)], from)?;
                }
                Way::Pieces { first, count, loose } => {
                    let pieces = &convention.pieces[first as usize..][..count as usize];
                    if pieces.iter().all(|piece| matches!(piece.spot, Spot::Stack(_))) {
                        continue;
                    }
                    let source = match copy {
                        Some(copy) => Source::At(self.at_home(copy, M::FROM[0])?),
                        None => self.argument(*arg, span, M::FROM)?.0,
                    };
                    for piece in pieces {
                        let prim = if loose { Prim::WORD } else { piece.prim };
                        match piece.spot {
                            Spot::Int(n) => {
                                let to = M::ARGS[usize::from(n)];
                                self.load_part(&source, piece.offset, prim, to, M::A.floats[0])?;
                            }
                            Spot::Float(n) => {
                                let to = M::FLOAT_ARGS[usize::from(n)];
                                self.load_part(&source, piece.offset, prim, table, to)?;
                            }
                            Spot::Stack(_) => {}
                        }
                    }
                }
                _ => {}
            }
        }
        if let Way::Pointer(_) = convention.result {
            let result = result.ok_or(Skip("a panic that returns"))?;
            let at = self.place(result, M::FROM)?;
            self.m.address(M::RESULT_ADDRESS.unwrap_or(M::ARGS[0]), at.mem)?;
        }
        match target {
            Target::Instance(inst) | Target::Variadic(inst, _) => match self.p.callees[inst.index()] {
                Callee::Virtual(entry) => {
                    let first = args.first().ok_or(Skip("a method without a receiver"))?;
                    let (source, _) = self.argument(*first, span, M::FROM)?;
                    self.load_part(&source, 8, Prim::WORD, table, M::A.floats[0])?;
                    self.m.call_memory(Mem { base: table, offset: 8 * entry as i32 })?;
                }
                _ => self.m.call(Symbol::Function(inst), convention.floats)?,
            },
            Target::Pointer(func, _) => {
                let (source, _) = self.source(func, M::FROM)?;
                self.load_part(&source, 0, Prim::WORD, address, M::A.floats[0])?;
                self.m.call_register(address)?;
            }
        }
        match result {
            Some(result) => self.take_result(convention, result),
            None => Ok(()),
        }
    }

    fn take_result(&mut self, convention: &'p Convention, result: &'p Place) -> Result {
        match convention.result {
            Way::Ignore | Way::Pointer(_) => Ok(()),
            Way::Pieces { first, count, loose } => {
                let at = self.place(result, M::TO)?;
                let size = self.class(at.ty)?.size;
                for piece in &convention.pieces[first as usize..][..count as usize] {
                    let to = at.mem.plus(piece.offset.into())?;
                    match piece.spot {
                        Spot::Int(n) => {
                            let from = *M::RESULTS.get(usize::from(n)).ok_or(Skip("a result of many registers"))?;
                            if loose {
                                self.store_low(to, from, size - piece.offset as u64)?;
                            } else {
                                self.m.store(to, from, piece.prim.bytes)?;
                            }
                        }
                        Spot::Float(n) => {
                            let from =
                                *M::FLOAT_RESULTS.get(usize::from(n)).ok_or(Skip("a result of many registers"))?;
                            self.m.store_float(to, from, piece.prim.bytes)?;
                        }
                        Spot::Stack(_) => return Err(Skip("a result on the stack")),
                    }
                }
                Ok(())
            }
            Way::Unsupported(why) => Err(Skip(why)),
            Way::Block { .. } => Err(Skip("a result on the stack")),
        }
    }
}

/// What a call goes to.
#[derive(Clone, Copy)]
pub enum Target<'p> {
    Instance(InstId),
    Variadic(InstId, AbiId),
    Pointer(&'p Operand, AbiId),
}

fn tag_prim(tag: &Scalar) -> Prim {
    match tag.kind {
        ScalarKind::Int { bytes, signed } => {
            Prim { bytes: bytes as u8, kind: if signed { PrimKind::Signed } else { PrimKind::Unsigned } }
        }
        ScalarKind::Bool => Prim::BOOL,
        ScalarKind::Pointer { .. } => Prim::WORD,
        ScalarKind::Float { bytes } => Prim { bytes: bytes as u8, kind: PrimKind::Unsigned },
    }
}

/// Whether a piece of assembly has no instructions, only space and comments such as `/* {0} */`.
fn only_comments(mut text: &str) -> bool {
    loop {
        text = text.trim_start();
        let Some(comment) = text.strip_prefix("/*") else { return text.is_empty() };
        let Some((_, rest)) = comment.split_once("*/") else { return false };
        text = rest;
    }
}

#[test]
fn comments_are_no_instructions() {
    for text in ["", " \n", "/* operand */", "/* a */ /* b\n */\n"] {
        assert!(only_comments(text), "{text}");
    }
    for text in ["nop", "/* a */ nop", "/* a", "/ * a */", "/* a */ operand"] {
        assert!(!only_comments(text), "{text}");
    }
}

fn condition(op: Binary, signed: bool) -> Cond {
    match (op, signed) {
        (Binary::Eq, _) => Cond::Eq,
        (Binary::Lt, true) => Cond::Lt,
        (Binary::Le, true) => Cond::Le,
        (Binary::Gt, true) => Cond::Gt,
        (Binary::Ge, true) => Cond::Ge,
        (Binary::Lt, false) => Cond::Below,
        (Binary::Le, false) => Cond::BelowEq,
        (Binary::Gt, false) => Cond::Above,
        (Binary::Ge, false) => Cond::AboveEq,
        _ => Cond::Ne,
    }
}

pub fn negated(cond: Cond) -> Result<Cond> {
    Ok(match cond {
        Cond::Eq => Cond::Ne,
        Cond::Ne => Cond::Eq,
        Cond::Lt => Cond::Ge,
        Cond::Ge => Cond::Lt,
        Cond::Le => Cond::Gt,
        Cond::Gt => Cond::Le,
        Cond::Below => Cond::AboveEq,
        Cond::AboveEq => Cond::Below,
        Cond::BelowEq => Cond::Above,
        Cond::Above => Cond::BelowEq,
        Cond::Overflow => return Err(Skip("an expected overflow")),
    })
}

/// The low bytes of a number, extended as [`Machine::load`] extends them.
pub fn extended(number: u64, prim: Prim) -> u64 {
    let unused = 64 - 8 * u32::from(prim.bytes.min(8));
    if prim.signed() { ((number << unused) as i64 >> unused) as u64 } else { number << unused >> unused }
}
