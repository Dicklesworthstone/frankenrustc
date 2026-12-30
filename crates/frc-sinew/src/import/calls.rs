//! The ends of blocks: jumps, calls, checks and drops, and how arguments and results travel.
//!
//! The decisions follow `compiler/rustc_codegen_ssa/src/mir/block.rs` and `compiler/rustc_codegen_ssa/src/mir/mod.rs` of
//! `rustc` at 6f5af70d5 (MIT or Apache-2.0).

use frc_export as x;
use frc_export::{AbiId, InstId, Operand, PassMode, SpanId, TerminatorKind, TyId};

use super::function::{Function, Held, Home, Into, Spot};
use super::locals::{self, Kind};
use super::program::{Shape, float};
use super::{Result, Target, missing};
use crate::body::{Block, Convention, NONE, PanicData, Pass, Signature, SignatureData, Value, mask};
use crate::ops::{Flags, Op};
use crate::types::{PARTS, Scalar, Type};

/// An argument of a call.
#[derive(Clone, Copy, Debug)]
pub(super) struct Argument {
    pub held: Held,
    pub ty: TyId,
    /// The caller has no use for it any more, so the callee may have the memory itself.
    pub moved: bool,
}

/// What a call goes to.
#[derive(Clone, Copy, Debug)]
pub(super) enum Callee {
    Instance(InstId),
    /// A function that takes any number of arguments, with the convention for those of this call.
    Variadic(InstId, AbiId),
    Address(Value, AbiId),
}

/// The registers of a value that travels as something else than what it is.
struct Pieces {
    all: [(u64, Type); 8],
    count: usize,
    /// All of them or none get registers.
    together: bool,
}

impl Pieces {
    fn of(mode: &PassMode) -> Result<Option<Pieces>> {
        let PassMode::Cast { pad, prefix, rest_offset, rest, total, consecutive } = mode else { return Ok(None) };
        if *pad != 0 {
            return Err(missing("an argument with padding before it"));
        }
        let mut pieces = Pieces { all: [(0, Type::NOTHING); 8], count: 0, together: *consecutive };
        let mut offset = 0;
        for reg in prefix {
            pieces.push(offset, *reg)?;
            offset += reg.bytes;
        }
        offset = rest_offset.unwrap_or(offset);
        if *total != 0 {
            for _ in 0..total.div_ceil(rest.bytes.max(1)) {
                pieces.push(offset, *rest)?;
                offset += rest.bytes;
            }
        }
        Ok(Some(pieces))
    }

    fn push(&mut self, offset: u64, reg: x::Reg) -> Result {
        let ty = match reg.kind {
            // Nobody looks at the bits beyond a number of an odd size.
            x::RegKind::Integer => Scalar::int(reg.bytes.next_power_of_two()).map(Type::scalar),
            x::RegKind::Float => float(reg.bytes).map(Type::scalar),
            x::RegKind::Vector => u32::try_from(reg.bytes).ok().map(|bytes| Type::vector(Scalar::I8, bytes)),
        };
        let place = self.all.get_mut(self.count).ok_or(missing("a struct in more than eight registers"))?;
        *place = (offset, ty.ok_or(missing("a register of an unusual size"))?);
        self.count += 1;
        Ok(())
    }

    fn all(&self) -> &[(u64, Type)] {
        &self.all[..self.count]
    }

    /// Where the last register ends.
    fn size(&self) -> u64 {
        self.all().iter().map(|(offset, ty)| offset + ty.bytes().unwrap_or(0)).max().unwrap_or(0)
    }

    /// How the first and all other registers go, if there are `count`.
    fn pass(&self, n: usize) -> Pass {
        if self.together && n + 1 < self.count { Pass::WithNext } else { Pass::Plain }
    }
}

fn extension(attributes: &x::PassAttributes, ty: Type) -> Pass {
    let small = ty.as_scalar().is_some_and(|of| of == Scalar::Bool || of.is_int() && of.bytes() < 8);
    match attributes.extend {
        Some(x::Extend::Zero) if small => Pass::Zeros,
        Some(x::Extend::Sign) if small => Pass::Sign,
        _ => Pass::Plain,
    }
}

impl<'f> Function<'_, 'f, '_> {
    // ---------------------------------------------------------------- signatures

    /// Says what travels between the caller and the callee.
    fn describe(&self, abi: &x::Abi, to: &mut SignatureData) -> Result {
        to.convention = match self.p.str(abi.convention) {
            "Rust" => Convention::Rust,
            "rust-cold" => Convention::RustCold,
            "C" | "sysv64" => Convention::C,
            _ => return Err(missing("an unusual calling convention")),
        };
        to.variadic = None;
        to.params.clear();
        to.result = (Type::NOTHING, Pass::Plain);
        match (&abi.ret.mode, self.p.shape(abi.ret.ty)?) {
            (PassMode::Ignore, _) => {}
            (PassMode::Direct { a }, Shape::One(part)) => to.result = (part.ty, extension(a, part.ty)),
            (PassMode::Pair { .. }, Shape::Two(a, b, _)) => {
                let (Some(a), Some(b)) = (a.ty.as_scalar(), b.ty.as_scalar()) else {
                    return Err(missing("a result of several vectors"));
                };
                to.result.0 = Type::tuple(&[a, b]);
            }
            (PassMode::Indirect { .. }, _) => to.params.push((Type::ADDRESS, Pass::Result)),
            (mode @ PassMode::Cast { .. }, _) => {
                let pieces = Pieces::of(mode)?.expect("this is a cast");
                to.result.0 = match pieces.all() {
                    [(_, ty)] => *ty,
                    several => several_registers(several)?,
                };
            }
            _ => return Err(missing("a result of an unusual form")),
        }
        for (n, pass) in (0..).zip(&abi.args) {
            if abi.variadic && n == abi.fixed {
                to.variadic = Some(to.params.len() as u32);
            }
            match (&pass.mode, self.p.shape(pass.ty)?) {
                (PassMode::Ignore, _) => {}
                // The receiver of a call through a vtable is only the first half of its pointer.
                (PassMode::Direct { a }, Shape::One(part) | Shape::Two(part, ..)) => {
                    to.params.push((part.ty, extension(a, part.ty)));
                }
                (PassMode::Pair { a, b }, Shape::Two(first, second, _)) => {
                    to.params.push((first.ty, extension(a, first.ty)));
                    to.params.push((second.ty, extension(b, second.ty)));
                }
                (mode @ PassMode::Cast { .. }, _) => {
                    let pieces = Pieces::of(mode)?.expect("this is a cast");
                    for (n, (_, ty)) in pieces.all().iter().enumerate() {
                        let pass = pieces.pass(n);
                        if pass == Pass::WithNext && ty.as_scalar().is_none() {
                            return Err(missing("several vectors that travel together"));
                        }
                        to.params.push((*ty, pass));
                    }
                }
                (PassMode::Indirect { on_stack: None, .. }, _) => to.params.push((Type::ADDRESS, Pass::Plain)),
                (PassMode::Indirect { a, on_stack: Some(size) }, _) => {
                    let align = a.pointee_align.unwrap_or(self.p.layout(pass.ty)?.align);
                    let (Ok(size), Ok(align)) = (u32::try_from(*size), u32::try_from(align)) else {
                        return Err(missing("an argument of more than 4 GiB"));
                    };
                    to.params.push((Type::ADDRESS, Pass::Stack { size, align }));
                }
                (PassMode::IndirectUnsized { .. }, _) => {
                    let meta = if self.p.ends_in_object(pass.ty) { Type::ADDRESS } else { Type::I64 };
                    to.params.extend([(Type::ADDRESS, Pass::Plain), (meta, Pass::Plain)]);
                }
                _ => return Err(missing("an argument of an unusual form")),
            }
        }
        if abi.variadic && to.variadic.is_none() {
            to.variadic = Some(to.params.len() as u32);
        }
        Ok(())
    }

    /// The signature of a call, and the type of its result.
    fn signature(&mut self, id: AbiId) -> Result<(Signature, Type)> {
        let known = self.w.signatures.iter().find(|(known, ..)| *known == id); // ubs:ignore - types, no secrets
        if let Some((_, signature, result)) = known {
            return Ok((*signature, *result));
        }
        let mut data = self.w.described.take().unwrap_or_else(empty);
        let described = self.describe(self.p.abi(id), &mut data);
        let signature = self.b.signature(&data);
        let result = data.result.0;
        self.w.described = Some(data);
        described?;
        self.w.signatures.push((id, signature, result));
        Ok((signature, result))
    }

    // ---------------------------------------------------------------- the function's own arguments

    /// Takes the arguments of the function.
    pub fn receive(&mut self) -> Result {
        let (abi, body) = (self.s.abi()?, self.s.body);
        if abi.variadic {
            return Err(missing("the definition of a function with any number of arguments"));
        }
        let located = self.s.instance.track_caller;
        let mut data = empty();
        self.describe(abi, &mut data)?;
        self.b.called_as(&data, located);
        let mut params = std::mem::take(&mut self.w.values);
        params.clear();
        for (ty, _) in &data.params {
            params.push(self.b.param(*ty));
        }
        if located {
            self.location = params.last().copied();
        }

        let mut rest = params.iter().copied();
        let result = self.s.local_ty(x::Local(0));
        match &abi.ret.mode {
            PassMode::Indirect { .. } => {
                let address = rest.next().ok_or(missing("a result without an address"))?;
                let spot = self.found(address, result)?;
                self.w.homes[0] = Home::Memory(spot);
            }
            mode @ PassMode::Cast { .. } => {
                let (layout, pieces) = (self.p.layout(result)?, Pieces::of(mode)?.expect("this is a cast"));
                let spot = self.larger_room(result, layout.size.max(pieces.size()), layout.align);
                self.w.homes[0] = Home::Memory(spot);
            }
            _ => {}
        }
        let passes = abi.args.len().checked_sub(located.into()).ok_or(missing("a function without a location"))?;
        let mut passes = abi.args[..passes].iter();
        const OTHER: super::Missing = missing("a function with another number of arguments");
        for local in (1..=body.args).map(x::Local) {
            let ty = self.s.local_ty(local);
            if body.spread != Some(local) {
                let held = self.take(passes.next().ok_or(OTHER)?, &mut rest)?;
                self.settle_argument(local, held, ty)?;
                continue;
            }
            let spot = self.room(ty)?;
            for field in self.p.fields(ty, None)?.unwrap_or(&[]) {
                let held = self.take(passes.next().ok_or(OTHER)?, &mut rest)?;
                self.store(spot.plus(field.offset, field.ty), held, field.ty)?;
            }
            self.w.homes[local.index()] = Home::Memory(spot);
        }
        if passes.next().is_some() {
            return Err(OTHER);
        }
        self.w.values = params;
        Ok(())
    }

    /// Memory that somebody else gave the function the address of.
    pub fn found(&mut self, address: Value, ty: TyId) -> Result<Spot> {
        let align = self.p.layout(ty)?.align;
        Ok(Spot { base: super::function::Base::Address(address), offset: 0, meta: None, align, fixed: false, ty })
    }

    /// Takes an argument out of its registers.
    fn take(&mut self, pass: &x::Pass, params: &mut impl Iterator<Item = Value>) -> Result<Held> {
        let mut next = || params.next().ok_or(missing("an argument without a register"));
        Ok(match &pass.mode {
            PassMode::Ignore => Held::Nothing,
            PassMode::Direct { .. } => Held::One(next()?),
            PassMode::Pair { .. } => Held::Two(next()?, next()?),
            PassMode::Indirect { a, .. } => {
                let mut spot = self.found(next()?, pass.ty)?;
                spot.align = a.pointee_align.unwrap_or(spot.align);
                Held::At(spot)
            }
            PassMode::IndirectUnsized { .. } => {
                let spot = self.found(next()?, pass.ty)?;
                Held::At(Spot { meta: Some(next()?), ..spot })
            }
            mode @ PassMode::Cast { .. } => {
                let (layout, pieces) = (self.p.layout(pass.ty)?, Pieces::of(mode)?.expect("this is a cast"));
                let spot = self.larger_room(pass.ty, layout.size.max(pieces.size()), layout.align);
                for (offset, _) in pieces.all() {
                    self.store_as(spot, *offset, next()?, Flags::NONE);
                }
                Held::At(spot)
            }
        })
    }

    fn settle_argument(&mut self, local: x::Local, held: Held, ty: TyId) -> Result {
        let home = match (self.w.kinds[local.index()], held) {
            (Kind::Empty | Kind::Unused, _) => return Ok(()),
            (Kind::Value(_), Held::At(spot)) => Home::Value(self.load(Spot { ty, ..spot })?),
            (Kind::Value(_), _) => Home::Value(held),
            // The memory that it came in is as good as any other, if it is aligned.
            (Kind::Memory, Held::At(spot)) if spot.align >= self.p.layout(ty)?.align => {
                Home::Memory(Spot { ty, ..spot })
            }
            (Kind::Memory, _) => {
                let spot = self.room(ty)?;
                self.store(spot, held, ty)?;
                Home::Memory(spot)
            }
        };
        self.w.homes[local.index()] = home;
        Ok(())
    }

    // ---------------------------------------------------------------- calls

    /// What happens if something unwinds, as flags and as a cold edge.
    fn unwinding(&mut self, unwind: x::Unwind, can: bool) -> Result<(Flags, u32)> {
        if !can || !self.p.unwinds() {
            return Ok((Flags::NEVER, NONE));
        }
        let to = match unwind {
            x::Unwind::Unreachable => return Ok((Flags::NEVER, NONE)),
            x::Unwind::Terminate { link, .. } => {
                let inst = self.code(link)?;
                if self.cleanup {
                    self.abort = Some(inst);
                    return Ok((Flags::ABORTS, NONE));
                }
                match self.stops.iter().find(|(known, _)| *known == inst) {
                    Some((_, block)) => *block,
                    None => {
                        let block = self.b.block(true);
                        self.stops.push((inst, block));
                        block
                    }
                }
            }
            _ if self.cleanup => return Err(missing("unwinding out of a cleanup")),
            x::Unwind::Continue => return Ok((Flags::LEAVES, NONE)),
            x::Unwind::Cleanup { to } if self.w.flow.is_known_idle(to) => return Ok((Flags::LEAVES, NONE)),
            x::Unwind::Cleanup { to } => self.target(to),
        };
        Ok((Flags::CLEANS, self.b.edge(to, &[]).0))
    }

    /// The instance behind a link.
    fn code(&self, link: x::LinkSlot) -> Result<InstId> {
        match self.s.link(link) {
            x::Link::Code { inst } => Ok(*inst),
            _ => Err(missing("a function of an unknown form")),
        }
    }

    /// The place in the source that a call at this span tells its callee. Nothing for the one that the function itself
    /// was told.
    fn called_from(&self, span: SpanId) -> Option<SpanId> {
        self.s.body.caller(self.s.instance.track_caller, span, self.scope())
    }

    /// The same as a value.
    pub fn caller(&mut self, span: SpanId) -> Result<Value> {
        match self.called_from(span) {
            Some(span) => Ok(self.link(Target::Place(span), 0)),
            None => self.location.ok_or(missing("a call from nowhere")),
        }
    }

    /// Calls a function, and returns its result with its type. If the callee wants to know where to put it, that can be
    /// `into`.
    pub fn invoke(
        &mut self,
        callee: Callee,
        args: &[Argument],
        into: Option<Spot>,
        unwind: x::Unwind,
        returns: bool,
        span: SpanId,
    ) -> Result<(Held, TyId)> {
        let (inst, id) = match callee {
            Callee::Instance(inst) => {
                (Some(inst), self.p.instance(inst).abi.ok_or(missing("a callee without a calling convention"))?)
            }
            Callee::Variadic(inst, abi) => (Some(inst), abi),
            Callee::Address(_, abi) => (None, abi),
        };
        let (abi, instance) = (self.p.abi(id), inst.map(|inst| self.p.instance(inst)));
        let (signature, result) = self.signature(id)?;
        let located = instance.is_some_and(|instance| instance.track_caller);
        if args.len() + usize::from(located) != abi.args.len() {
            return Err(missing("a call with another number of arguments"));
        }

        let mut values = std::mem::take(&mut self.w.values);
        values.clear();
        let mut room = None;
        if let PassMode::Indirect { .. } = abi.ret.mode {
            let align = self.p.layout(abi.ret.ty)?.align;
            let spot = match into {
                Some(spot) if spot.align >= align => Spot { ty: abi.ret.ty, ..spot },
                _ => self.room(abi.ret.ty)?,
            };
            values.push(self.address(spot));
            room = Some(spot);
        }
        let mut address = if let Callee::Address(address, _) = callee { Some(address) } else { None };
        let mut args = args.iter().zip(&abi.args);
        if let Some(x::Instance { code: x::Code::Virtual { index, .. }, .. }) = instance {
            let (data, table) = match args.next().map(|(first, _)| first.held) {
                Some(Held::Two(data, table)) => (data, table),
                Some(Held::At(spot @ Spot { meta: Some(table), .. })) => (self.address(spot), table),
                _ => return Err(missing("a method of an object without a vtable")),
            };
            address = Some(self.entry(table, *index));
            values.push(data);
        }
        for (arg, pass) in args {
            self.pass(pass, *arg, &mut values)?;
        }
        if located {
            values.push(self.caller(span)?);
        }

        let never = instance.is_some_and(|instance| instance.attributes.never_unwinds);
        let (mut flags, cold) = self.unwinding(unwind, abi.can_unwind && !never)?;
        if instance.is_some_and(|instance| instance.attributes.cold) {
            flags = flags | Flags::RARE;
        }
        if !returns {
            flags = flags | Flags::NO_RETURN;
        }
        let list = self.b.list(&values);
        self.w.values = values;
        let (op, to) = match (address, inst) {
            (Some(address), _) => (Op::CallAddress, address.0),
            (None, Some(inst)) => (Op::Call, self.b.link(Target::Instance(inst).number()).0),
            (None, None) => unreachable!("only an address has no instance"),
        };
        let value = self.b.push(op, flags, result, [to, list.0, signature.0, cold]);
        if !returns {
            return Ok((Held::Nothing, abi.ret.ty));
        }
        let held = match &abi.ret.mode {
            PassMode::Ignore => self.undefined(abi.ret.ty)?,
            PassMode::Direct { .. } => Held::One(value),
            PassMode::Pair { .. } => {
                let (a, b) = self.parts(value);
                Held::Two(a, b)
            }
            PassMode::Indirect { .. } => Held::At(room.expect("made above")),
            PassMode::IndirectUnsized { .. } => return Err(missing("a result without a size")),
            mode @ PassMode::Cast { .. } => {
                let (layout, pieces) = (self.p.layout(abi.ret.ty)?, Pieces::of(mode)?.expect("this is a cast"));
                let spot = self.larger_room(abi.ret.ty, layout.size.max(pieces.size()), layout.align);
                for (n, (offset, ty)) in (0..).zip(pieces.all()) {
                    let piece = match pieces.count {
                        1 => value,
                        _ => self.b.push(Op::Part, Flags::NONE, *ty, [value.0, n, 0, 0]),
                    };
                    self.store_as(spot, *offset, piece, Flags::NONE);
                }
                Held::At(spot)
            }
        };
        Ok((held, abi.ret.ty))
    }

    /// Calls a function that has no arguments and does not unwind.
    pub fn ask(&mut self, inst: InstId) -> Result<Held> {
        let span = self.s.body.span;
        let (held, _) = self.invoke(Callee::Instance(inst), &[], None, x::Unwind::Unreachable, true, span)?;
        Ok(held)
    }

    fn entry(&mut self, table: Value, n: u32) -> Value {
        self.b.push(Op::Entry, Flags::NONE, Type::ADDRESS, [table.0, n, 0, 0])
    }

    /// Puts an argument into its registers.
    fn pass(&mut self, pass: &x::Pass, arg: Argument, values: &mut Vec<Value>) -> Result {
        let layout = self.p.layout(pass.ty)?;
        match &pass.mode {
            PassMode::Ignore => {}
            PassMode::Direct { .. } => match arg.held {
                Held::Two(first, _) => values.push(first),
                held => match self.fit(held, arg.ty, pass.ty)? {
                    Held::One(value) => values.push(value),
                    _ => return Err(missing("an argument of an unusual form")),
                },
            },
            PassMode::Pair { .. } => match self.fit(arg.held, arg.ty, pass.ty)? {
                Held::Two(a, b) => values.extend([a, b]),
                _ => return Err(missing("an argument of an unusual form")),
            },
            mode @ PassMode::Cast { .. } => {
                let pieces = Pieces::of(mode)?.expect("this is a cast");
                let spot = match arg.held {
                    // Nothing is known about what lies behind the value.
                    Held::At(spot) if pieces.size() <= layout.size => spot,
                    held => {
                        let room = self.larger_room(pass.ty, layout.size.max(pieces.size()), layout.align);
                        self.store(room, held, arg.ty)?;
                        room
                    }
                };
                for (offset, ty) in pieces.all() {
                    values.push(self.load_piece(spot, *offset, *ty));
                }
            }
            PassMode::Indirect { a, on_stack } => {
                let align = a.pointee_align.unwrap_or(layout.align);
                let spot = match arg.held {
                    // What goes to the stack is copied on the way.
                    Held::At(spot) if (arg.moved || on_stack.is_some()) && spot.align >= align => spot,
                    held => {
                        let room = self.larger_room(pass.ty, layout.size, layout.align.max(align));
                        self.store(room, held, arg.ty)?;
                        room
                    }
                };
                values.push(self.address(spot));
            }
            PassMode::IndirectUnsized { .. } => {
                let Held::At(spot @ Spot { meta: Some(meta), .. }) = arg.held else {
                    return Err(missing("an unsized argument without metadata"));
                };
                values.extend([self.address(spot), meta]);
            }
        }
        Ok(())
    }

    /// Loads a register whose bytes need not all have a value.
    fn load_piece(&mut self, spot: Spot, offset: u64, ty: Type) -> Value {
        let part = super::program::Part { ty, signed: false, valid: None, partial: true };
        self.load_as(spot, offset, part, Flags::NONE)
    }

    /// Takes the arguments of a closure out of their tuple, where the callee wants them one by one.
    fn untuple(&mut self, callee: Callee, args: &mut Vec<Argument>) -> Result {
        let (abi, located) = match callee {
            Callee::Instance(inst) => {
                let instance = self.p.instance(inst);
                (instance.abi.ok_or(missing("a callee without a calling convention"))?, instance.track_caller)
            }
            Callee::Variadic(_, abi) | Callee::Address(_, abi) => (abi, false),
        };
        let abi = self.p.abi(abi);
        let Some(last) = args.last().copied() else { return Ok(()) };
        let passed = abi.args.len() - usize::from(located);
        if !matches!(self.p.ty(last.ty), x::Type::Tuple { .. })
            || passed == args.len() && abi.args[passed - 1].ty == last.ty
        {
            return Ok(());
        }
        args.pop();
        for (n, field) in (0..).zip(self.p.fields(last.ty, None)?.unwrap_or(&[])) {
            let held = self.extract(last.held, last.ty, None, n, field.ty)?;
            args.push(Argument { held, ty: field.ty, moved: last.moved });
        }
        Ok(())
    }

    fn call(&mut self, end: &'f x::Terminator) -> Result<Option<x::Block>> {
        let TerminatorKind::Call { func, args, result, to, unwind, fn_span, link, .. } = &end.kind else {
            unreachable!("asked only for calls")
        };
        // In a chain of methods on several lines, each call belongs to the line with its name.
        self.at(*fn_span, end.scope);
        let into = self.destination(result)?;
        let callee = match self.s.link(*link) {
            // Drops a value of a type that has nothing to drop.
            x::Link::NoDrop => return self.after(into, Held::Nothing, None, *to),
            x::Link::Code { inst } => Callee::Instance(*inst),
            x::Link::Variadic { inst, abi } => Callee::Variadic(*inst, *abi),
            x::Link::Indirect { abi } => Callee::Address(self.single(func)?, *abi),
            _ => return Err(missing("a call of an unknown form")),
        };
        let mut all = std::mem::take(&mut self.w.args);
        all.clear();
        for arg in args {
            let (held, ty) = self.operand(arg)?;
            all.push(Argument { held, ty, moved: matches!(arg, Operand::Move { .. }) });
        }
        let next = match callee {
            Callee::Instance(inst)
                if matches!(self.p.instance(inst).code, x::Code::Intrinsic { .. } | x::Code::LlvmIntrinsic { .. }) =>
            {
                self.intrinsic(inst, &all, into, *to, *unwind, *fn_span)
            }
            _ => {
                self.untuple(callee, &mut all)?;
                self.finish_call(callee, &all, into, *to, *unwind, *fn_span)
            }
        };
        self.w.args = all;
        next
    }

    /// Calls a function and goes on behind it.
    pub fn finish_call(
        &mut self,
        callee: Callee,
        args: &[Argument],
        into: Into,
        to: Option<x::Block>,
        unwind: x::Unwind,
        span: SpanId,
    ) -> Result<Option<x::Block>> {
        let room = if let Into::Memory(spot) = into { Some(spot) } else { None };
        let (held, ty) = self.invoke(callee, args, room, unwind, to.is_some(), span)?;
        self.after(into, held, Some(ty), to)
    }

    /// Takes a result and goes on, if anything comes behind the call.
    pub fn after(
        &mut self,
        into: Into,
        held: Held,
        ty: Option<TyId>,
        to: Option<x::Block>,
    ) -> Result<Option<x::Block>> {
        if to.is_some() {
            self.put(into, held, ty.unwrap_or(self.wanted_ty(into)))?;
        } else {
            self.unreachable();
        }
        Ok(to)
    }

    /// Calls a function that ends the program.
    pub fn stop(&mut self, inst: InstId) -> Result {
        let span = self.s.body.span;
        self.invoke(Callee::Instance(inst), &[], None, x::Unwind::Unreachable, false, span)?;
        self.unreachable();
        Ok(())
    }

    // ---------------------------------------------------------------- the ends of blocks

    /// Writes the end of a block. Returns the block that comes next, if there is only one.
    pub fn end(&mut self, end: &'f x::Terminator) -> Result<Option<x::Block>> {
        let nothing = [0; 4];
        match &end.kind {
            TerminatorKind::Goto { to, .. }
            | TerminatorKind::FalseEdge { real: to, .. }
            | TerminatorKind::FalseUnwind { real: to, .. } => return Ok(Some(*to)),
            TerminatorKind::Switch { on, values, targets } => return self.switch(on, values, targets),
            TerminatorKind::UnwindResume => {
                self.b.push(Op::Resume, Flags::NONE, Type::NOTHING, nothing);
            }
            TerminatorKind::UnwindTerminate { link, .. } => self.stop(self.code(*link)?)?,
            TerminatorKind::Return => self.give_back()?,
            TerminatorKind::Unreachable => self.unreachable(),
            TerminatorKind::Drop { place, to, unwind, link, .. } => {
                self.drop_place(place, *unwind, *link, end.span)?;
                return Ok(Some(*to));
            }
            TerminatorKind::Call { .. } => return self.call(end),
            TerminatorKind::Assert { cond, expected, why, to, unwind, link } => {
                if !self.s.passes(cond, *expected, why) {
                    self.check(cond, *expected, why, *unwind, *link, end.span)?;
                }
                return Ok(Some(*to));
            }
            TerminatorKind::TailCall { .. } => return Err(missing("a tail call")),
            TerminatorKind::Yield { .. } | TerminatorKind::CoroutineDrop => {
                return Err(missing("a coroutine in an early form"));
            }
            TerminatorKind::Asm { template, operands, targets, .. } => {
                return self.assembly(template, operands, targets);
            }
        }
        Ok(None)
    }

    pub fn branch(&mut self, on: Value, yes: Block, no: Block, flags: Flags) {
        let (yes, no) = (self.b.edge(yes, &[]), self.b.edge(no, &[]));
        self.b.push(Op::Branch, flags, Type::NOTHING, [on.0, yes.0, no.0, 0]);
    }

    fn switch(&mut self, on: &'f Operand, values: &[u128], targets: &[x::Block]) -> Result<Option<x::Block>> {
        let last = targets[values.len()];
        if values.is_empty() {
            return Ok(Some(last));
        }
        if let Some(to) = self.s.chosen(on, values, targets) {
            return Ok(Some(to));
        }
        let value = self.single(on)?;
        let ty = self.ty(value);
        let bits = mask(ty.as_scalar().ok_or(missing("a switch on something else than a number"))?);
        if let ([one], false) = (values, ty == Type::BOOL) {
            let one = self.b.number(ty, one & bits);
            let is = self.b.two(Op::Eq, Flags::NONE, Type::BOOL, value, one);
            let (yes, no) = (self.target(targets[0]), self.target(last));
            self.branch(is, yes, no, Flags::NONE);
            return Ok(None);
        }
        if ty == Type::BOOL {
            let way = |bit| values.iter().position(|value| *value == bit).map_or(last, |n| targets[n]);
            let (yes, no) = (self.target(way(1)), self.target(way(0)));
            self.branch(value, yes, no, Flags::NONE);
            return Ok(None);
        }
        let mut cases = std::mem::take(&mut self.w.cases);
        cases.clear();
        for (value, to) in values.iter().zip(targets) {
            let to = self.target(*to);
            cases.push((value & bits, self.b.edge(to, &[])));
        }
        let last = self.target(last);
        let (last, list) = (self.b.edge(last, &[]), self.b.cases(&cases));
        self.w.cases = cases;
        self.b.push(Op::Switch, Flags::NONE, Type::NOTHING, [value.0, list.0, last.0, 0]);
        Ok(None)
    }

    fn give_back(&mut self) -> Result {
        let pass = &self.s.abi()?.ret;
        if self.p.layout(pass.ty)?.uninhabited {
            self.b.push(Op::Abort, Flags::NONE, Type::NOTHING, [0; 4]);
            return Ok(());
        }
        let result = self.s.local_ty(x::Local(0));
        let value = match &pass.mode {
            PassMode::Ignore | PassMode::Indirect { .. } => None,
            PassMode::Direct { .. } | PassMode::Pair { .. } => {
                let held = self.read_local(x::Local(0))?;
                match self.fit(held, result, pass.ty)? {
                    Held::One(value) => Some(value),
                    Held::Two(a, b) => Some(self.tuple(&[a, b])?),
                    Held::Nothing | Held::At(_) => return Err(missing("a result of an unusual form")),
                }
            }
            mode @ PassMode::Cast { .. } => {
                let pieces = Pieces::of(mode)?.expect("this is a cast");
                let Home::Memory(spot) = self.w.homes[0] else { return Err(missing("a result without memory")) };
                let mut all = [Value(0); 8];
                for (value, (offset, ty)) in all.iter_mut().zip(pieces.all()) {
                    *value = self.load_piece(spot, *offset, *ty);
                }
                match &all[..pieces.count] {
                    [one] => Some(*one),
                    several => Some(self.tuple(several)?),
                }
            }
            PassMode::IndirectUnsized { .. } => return Err(missing("a result without a size")),
        };
        self.b.give_back(value);
        Ok(())
    }

    pub fn tuple(&mut self, values: &[Value]) -> Result<Value> {
        let mut parts = [Scalar::Bool; PARTS];
        if !(2..=PARTS).contains(&values.len()) {
            return Err(missing("a result in more than four registers"));
        }
        for (part, value) in parts.iter_mut().zip(values) {
            *part = self.ty(*value).as_scalar().ok_or(missing("a result of several vectors"))?;
        }
        let list = self.b.list(values);
        Ok(self.b.push(Op::Tuple, Flags::NONE, Type::tuple(&parts[..values.len()]), [list.0, 0, 0, 0]))
    }

    fn drop_place(&mut self, place: &'f x::Place, unwind: x::Unwind, link: x::LinkSlot, span: SpanId) -> Result {
        if *self.s.link(link) == x::Link::NoDrop {
            return Ok(());
        }
        let inst = self.code(link)?;
        let instance = self.p.instance(inst);
        if let x::Code::DropGlue { ty: None, .. } = instance.code {
            return Ok(());
        }
        let abi = instance.abi.ok_or(missing("a callee without a calling convention"))?;
        let Some(pass) = self.p.abi(abi).args.first() else { return Err(missing("a drop of nothing")) };
        let spot = self.place(place)?;
        let address = self.address(spot);
        let held = spot.meta.map_or(Held::One(address), |meta| Held::Two(address, meta));
        let arg = [Argument { held, ty: pass.ty, moved: true }];
        let x::Code::Virtual { index, .. } = instance.code else {
            return self.invoke(Callee::Instance(inst), &arg, None, unwind, true, span).map(|_| ());
        };
        // The entry of a vtable is empty if there is nothing to drop.
        let table = spot.meta.ok_or(missing("a method of an object without a vtable"))?;
        let function = self.entry(table, index);
        let none = self.b.number(Type::ADDRESS, 0);
        let some = self.b.two(Op::Ne, Flags::NONE, Type::BOOL, function, none);
        let (go, done) = (self.b.block(self.cleanup), self.b.block(self.cleanup));
        self.branch(some, go, done, Flags::NONE);
        self.enter(go);
        self.invoke(Callee::Address(function, abi), &arg, None, unwind, true, span)?;
        self.b.jump(done, &[]);
        self.enter(done);
        Ok(())
    }

    /// Checks something and calls a panic function if it does not hold.
    fn check(
        &mut self,
        cond: &'f Operand,
        expected: bool,
        why: &'f x::Assertion,
        unwind: x::Unwind,
        link: x::LinkSlot,
        span: SpanId,
    ) -> Result {
        let inst = self.code(link)?;
        let instance = self.p.instance(inst);
        let abi = instance.abi.ok_or(missing("a callee without a calling convention"))?;
        let can = self.p.abi(abi).can_unwind && !instance.attributes.never_unwinds;
        let holds = self.single(cond)?;
        let mut args = [Argument { held: Held::Nothing, ty: TyId(0), moved: false }; 2];
        let mut count = 0;
        for operand in locals::operands(why).into_iter().flatten() {
            let (held, ty) = self.operand(operand)?;
            args[count] = Argument { held, ty, moved: false };
            count += 1;
        }
        let compared = match (why, args) {
            (
                x::Assertion::Bounds { .. },
                [Argument { held: Held::One(index), .. }, Argument { held: Held::One(len), .. }],
            ) if expected && self.is_less(holds, index, len) => Some((index, len)),
            _ => None,
        };
        if (count == 0 || compared.is_some()) && instance.track_caller {
            let place = self.called_from(span).map(|span| self.b.link(Target::Place(span).number()));
            let function = self.b.link(Target::Instance(inst).number());
            let panic = self.b.panic(PanicData { function, place, offset: 0 });
            let (flags, cold) = self.unwinding(unwind, can)?;
            if let Some((index, len)) = compared {
                self.b.push(Op::CheckIndex, flags, Type::NOTHING, [index.0, len.0, panic.0, cold]);
            } else {
                let flags = if expected { flags } else { flags | Flags::NOT };
                self.b.push(Op::Check, flags, Type::NOTHING, [holds.0, panic.0, 0, cold]);
            }
            return Ok(());
        }
        let (good, bad) = (self.b.block(self.cleanup), self.b.block(self.cleanup));
        if expected {
            self.branch(holds, good, bad, Flags::LIKELY);
        } else {
            self.branch(holds, bad, good, Flags::UNLIKELY);
        }
        self.enter(bad);
        self.invoke(Callee::Instance(inst), &args[..count], None, unwind, false, span)?;
        self.unreachable();
        self.enter(good);
        Ok(())
    }

    /// Whether a value says that `index` is less than `len`.
    fn is_less(&self, holds: Value, index: Value, len: Value) -> bool {
        let inst = self.b.body().inst(holds);
        let same = |a: Value, b: Value| a == b || self.known(a).is_some() && self.known(a) == self.known(b);
        inst.op == Op::Lt
            && !inst.flags.has(Flags::SIGNED)
            && same(Value(inst.words[0]), index)
            && same(Value(inst.words[1]), len)
            && [index, len].into_iter().all(|value| self.ty(value) == Type::I64)
    }

    /// Assembly without instructions. The compiler may not move accesses to memory across it, and knows nothing about what
    /// comes out of it.
    fn assembly(
        &mut self,
        template: &[x::AsmPiece],
        operands: &'f [x::AsmOperand],
        targets: &[x::Block],
    ) -> Result<Option<x::Block>> {
        const OTHER: super::Missing = missing("inline assembly");
        let text = |piece: &x::AsmPiece| match piece {
            x::AsmPiece::Text { text } => is_comment(self.p.str(*text)),
            x::AsmPiece::Operand { .. } => false,
        };
        let [to] = targets else { return Err(OTHER) };
        if !template.iter().all(text) {
            return Err(OTHER);
        }
        self.b.push(Op::Fence, Flags::SEQUENTIAL | Flags::ONE_THREAD, Type::NOTHING, [0; 4]);
        for operand in operands {
            let (value, place) = match operand {
                x::AsmOperand::In { value, .. } => (value, None),
                x::AsmOperand::InOut { value, place, .. } => (value, place.as_ref()),
                x::AsmOperand::Const { .. } | x::AsmOperand::Fn { .. } | x::AsmOperand::Static { .. } => continue,
                x::AsmOperand::Out { .. } | x::AsmOperand::Label { .. } => return Err(OTHER),
            };
            let (held, ty) = self.operand(value)?;
            let held = self.hide(held)?;
            if let Some(place) = place {
                let into = self.destination(place)?;
                self.put(into, held, ty)?;
            }
        }
        Ok(Some(*to))
    }

    /// The same value, of which nothing is known.
    pub fn hide(&mut self, held: Held) -> Result<Held> {
        let mut hide = |value: Value| {
            let ty = self.b.body().inst(value).ty;
            self.b.one(Op::Opaque, Flags::NONE, ty, value)
        };
        Ok(match held {
            Held::Nothing => Held::Nothing,
            Held::One(value) => Held::One(hide(value)),
            Held::Two(a, b) => Held::Two(hide(a), hide(b)),
            Held::At(spot) => {
                let address = self.address(spot);
                self.b.one(Op::Opaque, Flags::NONE, Type::ADDRESS, address);
                held
            }
        })
    }
}

/// A signature to write another one into.
fn empty() -> SignatureData {
    SignatureData {
        convention: Convention::Rust,
        variadic: None,
        result: (Type::NOTHING, Pass::Plain),
        params: Vec::new(),
    }
}

fn several_registers(pieces: &[(u64, Type)]) -> Result<Type> {
    let mut parts = [Scalar::Bool; PARTS];
    if !(2..=PARTS).contains(&pieces.len()) {
        return Err(missing("a result in more than four registers"));
    }
    for (part, (_, ty)) in parts.iter_mut().zip(pieces) {
        *part = ty.as_scalar().ok_or(missing("a result of several vectors"))?;
    }
    Ok(Type::tuple(&parts[..pieces.len()]))
}

/// Whether a piece of assembly has no instructions, only space and comments such as `/* {0} */`.
fn is_comment(mut text: &str) -> bool {
    loop {
        text = text.trim_start();
        let Some(comment) = text.strip_prefix("/*") else { return text.is_empty() };
        let Some((_, rest)) = comment.split_once("*/") else { return false };
        text = rest;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registers_of_a_struct() {
        let integer = |bytes| x::Reg { kind: x::RegKind::Integer, bytes };
        let cast = |prefix: Vec<x::Reg>, rest, total| PassMode::Cast {
            pad: 0,
            prefix,
            rest_offset: None,
            rest,
            total,
            consecutive: false,
        };
        let pieces = |mode| Pieces::of(&mode).unwrap().unwrap().all().to_vec();
        assert_eq!(pieces(cast(vec![], integer(8), 12)), [(0, Type::I64), (8, Type::I64)]);
        assert_eq!(pieces(cast(vec![], integer(3), 3)), [(0, Type::I32)]);
        assert_eq!(pieces(cast(vec![integer(8)], integer(4), 4)), [(0, Type::I64), (8, Type::I32)]);
        let float = x::Reg { kind: x::RegKind::Float, bytes: 4 };
        assert_eq!(pieces(cast(vec![], float, 12)), [(0, Type::F32), (4, Type::F32), (8, Type::F32)]);
        // A struct of 12 bytes needs 16 bytes of room, so that both registers can be loaded.
        assert_eq!(Pieces::of(&cast(vec![], integer(8), 12)).unwrap().unwrap().size(), 16);
    }

    #[test]
    fn comments_are_no_instructions() {
        for text in ["", " \n", "/* operand */", "/* a */ /* b\n */\n"] {
            assert!(is_comment(text), "{text}");
        }
        for text in ["nop", "/* a */ nop", "/* a", "/ * a */", "/* a */ operand"] {
            assert!(!is_comment(text), "{text}");
        }
    }
}
