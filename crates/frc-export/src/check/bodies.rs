//! What bodies keep to: how their blocks follow each other, where values come from, and what calls hand over.
//!
//! The rules for edges follow `CfgChecker` in `compiler/rustc_mir_transform/src/validate.rs` of `rustc` at 6f5af70d5 (MIT
//! or Apache-2.0). Where `rustc` looks for a cleanup that funclets cannot express, nothing is asked here, because only
//! Windows has them.

use std::cell::Cell;

use super::{At, Beside, Checked, Checker, Flaw, Rule, largest, need};
use crate::places::Here;
use crate::*;

/// A body as it is for all its instances.
pub(super) struct Whole<'c, 't, 'a> {
    c: &'c Checker<'t, 'a>,
    body: &'c Body,
    id: BodyId,
}

/// Where something is called.
#[derive(Clone, Copy)]
struct Site<'s, 'c, 't, 'a> {
    here: &'s Here<'c, 't, 'a>,
    instance: &'s Instance,
    span: SpanId,
    scope: Scope,
}

/// The ways out of a block. The second says whether something unwinds on this one.
fn ways(end: &TerminatorKind, go: &mut dyn FnMut(Block, bool)) {
    match end {
        TerminatorKind::Goto { to, .. } => go(*to, false),
        TerminatorKind::Switch { targets, .. } | TerminatorKind::Asm { targets, .. } => {
            targets.iter().for_each(|to| go(*to, false));
        }
        TerminatorKind::Drop { to, .. } | TerminatorKind::Assert { to, .. } => go(*to, false),
        TerminatorKind::Call { to, .. } => to.iter().for_each(|to| go(*to, false)),
        TerminatorKind::UnwindResume
        | TerminatorKind::UnwindTerminate { .. }
        | TerminatorKind::Return
        | TerminatorKind::Unreachable
        | TerminatorKind::TailCall { .. }
        // No final body has these.
        | TerminatorKind::Yield { .. }
        | TerminatorKind::CoroutineDrop
        | TerminatorKind::FalseEdge { .. }
        | TerminatorKind::FalseUnwind { .. } => {}
    }
    if let Some(Unwind::Cleanup { to }) = unwinding(end) {
        go(to, true);
    }
}

/// Where a switch on this number goes.
fn chosen(values: &[u128], targets: &[Block], number: u128) -> Block {
    targets[values.iter().position(|value| *value == number).unwrap_or(values.len())]
}

/// What happens if the end of a block unwinds.
fn unwinding(end: &TerminatorKind) -> Option<Unwind> {
    match end {
        TerminatorKind::Drop { unwind, .. }
        | TerminatorKind::Call { unwind, .. }
        | TerminatorKind::Assert { unwind, .. }
        | TerminatorKind::Asm { unwind, .. } => Some(*unwind),
        _ => None,
    }
}

impl<'c, 't, 'a> Whole<'c, 't, 'a> {
    /// Checks what does not depend on the types.
    pub fn new(c: &'c Checker<'t, 'a>, body: &'c Body, id: BodyId) -> Result<Self, Flaw> {
        let whole = Whole { c, body, id };
        let mut links = vec![false; body.links.len()];
        whole.at(None, 0, 0, whole.start(&mut links))?;
        for (n, block) in (0..).zip(&body.blocks) {
            for (at, statement) in (0..).zip(&block.statements) {
                whole.at(None, n, at, whole.statement(&statement.kind, &mut links))?;
            }
            whole.at(None, n, block.statements.len() as u32, whole.end(block, &mut links))?;
        }
        Ok(whole)
    }

    /// Notes where a rule is broken.
    fn at<T>(&self, inst: Option<InstId>, block: u32, statement: u32, result: Checked<T>) -> Result<T, Flaw> {
        result.map_err(|(rule, why)| {
            let at = At::Code { body: self.id, inst, block: Block(block), statement };
            Flaw { rule, at, why }
        })
    }

    fn start(&self, links: &mut [bool]) -> Checked {
        let body = self.body;
        need!(Edge, !body.blocks.is_empty(), "a body without a block");
        need!(Edge, !body.blocks[0].cleanup, "the first block is a cleanup");
        let has_all = (body.args as usize) < body.locals.len();
        need!(Instance, has_all, "{} arguments and a result in {} locals", body.args, body.locals.len());
        let last = body.spread.is_none_or(|spread| spread.0 == body.args && spread.0 > 0);
        need!(Instance, last, "{:?} holds the last arguments, but is not the last one", body.spread);
        need!(Instance, body.promoted.is_none(), "a part of a body, and not a whole one");
        for link in body.scopes.iter().filter_map(|scope| scope.inlined?.link) {
            self.link(link, LinkKind::Inlined, links)?;
        }
        Ok(())
    }

    fn link(&self, slot: LinkSlot, kind: LinkKind, links: &mut [bool]) -> Checked {
        let found = self.body.links[slot.index()];
        need!(Link, found == kind, "{slot:?} is a {found:?} and no {kind:?}");
        need!(Link, !std::mem::replace(&mut links[slot.index()], true), "{slot:?} is for two constructs");
        Ok(())
    }

    fn statement(&self, kind: &StatementKind, links: &mut [bool]) -> Checked {
        let StatementKind::Assign { value, .. } = kind else { return Ok(()) };
        match value {
            Rvalue::ThreadLocal { link, .. } => self.link(*link, LinkKind::ThreadLocal, links),
            Rvalue::Cast { kind, link, .. } => {
                let wanted = match kind {
                    Cast::ReifyFnPointer => Some(LinkKind::FnPointer),
                    Cast::ClosureFnPointer => Some(LinkKind::ClosurePointer),
                    Cast::Unsize => Some(LinkKind::Unsize),
                    _ => None,
                };
                match (link, wanted) {
                    (Some(link), Some(wanted)) => self.link(*link, wanted, links),
                    (None, None) => Ok(()),
                    _ => Err((Rule::Link, format!("{kind:?} with {link:?}"))),
                }
            }
            Rvalue::Ref { kind: kind @ (Borrow::FakeShallow | Borrow::FakeDeep), .. } => {
                Err((Rule::Construct, format!("{kind:?} has no meaning in a final body")))
            }
            _ => Ok(()),
        }
    }

    fn end(&self, block: &BlockData, links: &mut [bool]) -> Checked {
        let (end, cleanup) = (&block.end.kind, block.cleanup);
        match end {
            TerminatorKind::Goto { .. } | TerminatorKind::Unreachable => {}
            TerminatorKind::Switch { values, targets, .. } => {
                let fits = targets.len() == values.len() + 1;
                need!(Switch, fits, "{} targets for {} values", targets.len(), values.len());
                let mut sorted = values.clone();
                sorted.sort_unstable();
                sorted.dedup();
                need!(Switch, sorted.len() == values.len(), "two targets for the same value");
            }
            TerminatorKind::UnwindResume => need!(Edge, cleanup, "unwinding goes on, but not in a cleanup"),
            TerminatorKind::UnwindTerminate { link, .. } => {
                need!(Edge, cleanup, "unwinding ends, but not in a cleanup");
                self.link(*link, LinkKind::Abort, links)?;
            }
            TerminatorKind::Return => need!(Edge, !cleanup, "a cleanup returns"),
            TerminatorKind::Drop { coroutine_drop, link, .. } => {
                need!(Construct, coroutine_drop.is_none(), "an early form of a drop that waits");
                self.link(*link, LinkKind::Drop, links)?;
            }
            TerminatorKind::Call { link, .. } => self.link(*link, LinkKind::Call, links)?,
            TerminatorKind::TailCall { link, .. } => {
                need!(Edge, !cleanup, "a cleanup returns");
                self.link(*link, LinkKind::TailCall, links)?;
            }
            TerminatorKind::Assert { link, .. } => self.link(*link, LinkKind::Panic, links)?,
            TerminatorKind::Asm { template, operands, options, targets, .. } => {
                need!(Assembly, *options < 1 << 9, "options {options:#x}");
                for piece in template {
                    let AsmPiece::Operand { index, .. } = piece else { continue };
                    let fits = (*index as usize) < operands.len();
                    need!(Assembly, fits, "operand {index} of {}", operands.len());
                }
                for operand in operands {
                    match operand {
                        AsmOperand::Label { target } => {
                            let fits = (*target as usize) < targets.len();
                            need!(Assembly, fits, "label {target} of {}", targets.len());
                        }
                        AsmOperand::Fn { link, .. } => self.link(*link, LinkKind::AsmSymbol, links)?,
                        _ => {}
                    }
                }
            }
            TerminatorKind::Yield { .. }
            | TerminatorKind::CoroutineDrop
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => {
                return Err((Rule::Construct, format!("{end:?} has no meaning in a final body")));
            }
        }
        match unwinding(end) {
            Some(Unwind::Continue | Unwind::Cleanup { .. }) => {
                need!(Edge, !cleanup, "a cleanup unwinds");
            }
            Some(Unwind::Terminate { reason, link }) => {
                need!(Edge, cleanup || reason == Terminate::Abi, "what ends a cleanup, but not in one");
                self.link(link, LinkKind::Abort, links)?;
            }
            Some(Unwind::Unreachable) | None => {}
        }
        let mut result = Ok(());
        ways(end, &mut |to, unwinds| {
            let wanted = cleanup || unwinds;
            if to.0 == 0 {
                result = Err((Rule::Edge, "the first block comes after another one".to_string()));
            } else if self.body.blocks[to.index()].cleanup != wanted {
                let why = format!("{to:?} {} a cleanup", if wanted { "is not" } else { "is" });
                result = Err((Rule::Edge, why));
            }
        });
        result
    }

    /// Checks an instance of this body, and returns how many places it has.
    pub fn instance(&self, inst: InstId, instance: &'c Instance, filled: &'c Filled) -> Result<usize, Flaw> {
        let body = self.body;
        let here = Here { c: self.c, body, filled, runs: Cell::new(true), found: Cell::new(0) };
        let whole =
            |result: Checked| result.map_err(|(rule, why)| Flaw { rule, at: At::Record("Instance", inst.0), why });
        whole(self.slots(instance, filled))?;
        whole(self.received(&here, instance))?;
        whole(body.variables.iter().try_for_each(|variable| match &variable.value {
            VariableValue::Place { place } => here.place(place).map(|_| ()),
            // Nobody computes it, so it may be a failed one.
            VariableValue::Const { .. } => Ok(()),
        }))?;
        let reached = self.reached(&here);
        for block in &filled.dead {
            let why = || (Rule::Dead, "this block runs, but is marked as one that does not".to_string());
            self.at(Some(inst), block.0, 0, if reached[block.index()] { Err(why()) } else { Ok(()) })?;
        }
        let mut live = vec![true; body.blocks.len()];
        filled.dead.iter().for_each(|block| live[block.index()] = false);
        let flow = Flow::new(&here, &live);
        for (n, block) in (0..).zip(&body.blocks).filter(|(n, _)| live[*n as usize]) {
            here.runs.set(flow.runs(n));
            for (at, statement) in (0..).zip(&block.statements) {
                self.at(Some(inst), n, at, here.statement(&statement.kind))?;
            }
            self.at(Some(inst), n, block.statements.len() as u32, self.ending(&here, instance, block))?;
        }
        for (n, _) in (0..).zip(&body.blocks).filter(|(n, _)| live[*n as usize]) {
            if let Err((at, why)) = flow.check(n) {
                self.at(Some(inst), n, at, Err((Rule::Defined, why)))?;
            }
        }
        Ok(here.found.get())
    }

    /// Whether the lists of an instance are those of the body with the parameters replaced.
    fn slots(&self, instance: &Instance, filled: &Filled) -> Checked {
        let (c, body) = (self.c, self.body);
        let same = c.same_code(&body.code, &instance.code);
        need!(Instance, same, "the body belongs to {:?} and not to {:?}", body.code, instance.code);
        for (open, ty) in body.types.iter().zip(&filled.types) {
            let fits = c.fits(*open, *ty, &instance.args);
            need!(Instance, fits, "{} is not what becomes of {}", c.name(*ty), c.name(*open));
        }
        for (open, id) in body.consts.iter().zip(&filled.consts) {
            let (one, other) = (&c.t.consts[open.index()], &c.t.consts[id.index()]);
            let fits = match (one.ty, other.ty) {
                (Some(open), Some(ty)) => c.fits(open, ty, &instance.args),
                _ => true,
            };
            let fits = fits && c.const_fits(*open, *id, &instance.args);
            need!(Instance, fits, "{id:?} {other:?} is not what becomes of {open:?} {one:?}");
        }
        for link in body.scopes.iter().filter_map(|scope| scope.inlined?.link) {
            let link = &filled.links[link.index()];
            need!(Link, matches!(link, Link::Name { .. }), "{link:?} is no name");
        }
        Ok(())
    }

    /// Whether the function takes what its convention hands over, and returns what it promises.
    fn received(&self, here: &Here, instance: &Instance) -> Checked {
        let (c, body) = (self.c, self.body);
        let Some(abi) = instance.abi.map(|abi| &c.t.abis[abi.index()]) else { return Ok(()) };
        for local in (0..body.locals.len() as u32).map(Local) {
            let layout = c.layout(here.local(local)).map_err(|why| (Rule::Instance, why))?;
            need!(Instance, local.0 > 0 || layout.sized, "the result has no size");
        }
        let fits = |local: TyId, pass: Option<&Pass>| {
            let Some(pass) = pass else { return Err((Rule::Instance, "more arguments than the convention".into())) };
            let same = c.same(local, pass.ty);
            need!(Instance, same, "{} travels as {}", c.name(local), c.name(pass.ty));
            Ok(())
        };
        need!(Instance, !c.is_for_objects(abi), "a convention for methods of objects");
        fits(here.local(Local(0)), Some(&abi.ret))?;
        let mut passes = abi.args.iter();
        if instance.track_caller {
            let pass = passes.next_back();
            self.is_location(pass)?;
        }
        // The last argument of a function that takes any number of them leads to the others.
        for local in (1..=body.args - u32::from(abi.variadic && body.args > 0)).map(Local) {
            let ty = here.local(local);
            match c.ty(ty) {
                _ if body.spread != Some(local) => fits(ty, passes.next())?,
                Type::Tuple { of } => of.iter().try_for_each(|ty| fits(*ty, passes.next()))?,
                _ => return Err((Rule::Instance, format!("{} holds several arguments", c.name(ty)))),
            }
        }
        // To drop a future that holds nothing takes no context, and `rustc` leaves the argument out.
        let takes_all = passes.next().is_none() || matches!(instance.code, Code::FutureDropPollShim { .. });
        need!(Instance, takes_all, "fewer arguments than the convention");
        Ok(())
    }

    fn is_location(&self, pass: Option<&Pass>) -> Checked {
        let (c, location) = (self.c, self.c.t.meta.location);
        let to = pass.and_then(|pass| c.t.pointee(pass.ty));
        let fits = to.is_some_and(|to| location.is_none_or(|location| c.same(to, location)));
        need!(Call, fits, "the last argument is not the place of the call");
        Ok(())
    }

    /// Which blocks can run, if nothing but constants is known.
    fn reached(&self, here: &Here) -> Vec<bool> {
        let blocks = &self.body.blocks;
        let (mut reached, mut open) = (vec![false; blocks.len()], vec![Block(0)]);
        reached[0] = true;
        while let Some(at) = open.pop() {
            let block = &blocks[at.index()];
            let mut go = |to: Block| {
                if !std::mem::replace(&mut reached[to.index()], true) {
                    open.push(to);
                }
            };
            if let TerminatorKind::Switch { on, values, targets } = &block.end.kind
                && let Some(known) = self.known(here, block, on)
            {
                go(chosen(values, targets, known));
            } else {
                ways(&block.end.kind, &mut |to, _| go(to));
            }
        }
        reached
    }

    /// The number that a switch is on, if it is a constant, or a local that gets one right before. See
    /// `try_const_mono_switchint` in `compiler/rustc_middle/src/mir/mod.rs`, which decides what `rustc` marks as dead.
    fn known(&self, here: &Here, block: &BlockData, on: &Operand) -> Option<u128> {
        let (Operand::Copy { place } | Operand::Move { place }) = on else { return here.known(on) };
        let counts = |one: &&Statement| {
            !matches!(one.kind, StatementKind::StorageLive { .. } | StatementKind::StorageDead { .. })
        };
        match &block.statements.iter().rev().find(counts)?.kind {
            StatementKind::Assign { to, value: Rvalue::Use { value } | Rvalue::UseWithoutRetag { value } }
                if to == place && matches!(value, Operand::Const { .. }) =>
            {
                here.known(value)
            }
            _ => None,
        }
    }

    fn ending(&self, here: &Here, instance: &Instance, block: &BlockData) -> Checked {
        let (c, end) = (self.c, &block.end);
        let site = Site { here, instance, span: end.span, scope: end.scope };
        match &end.kind {
            TerminatorKind::Goto { .. } | TerminatorKind::Unreachable => {}
            TerminatorKind::Return => {}
            TerminatorKind::UnwindResume => self.may_unwind(instance)?,
            TerminatorKind::Switch { on, values, .. } => {
                let ty = here.operand(on)?;
                let is_number = here.is_integer(ty) || matches!(c.ty(ty), Type::Bool | Type::Char);
                need!(Switch, is_number, "a switch on {}", c.name(ty));
                let most = largest(here.layout(ty)?.size);
                let fits = values.iter().all(|value| *value <= most);
                need!(Switch, fits, "a value that {} cannot have", c.name(ty));
            }
            TerminatorKind::UnwindTerminate { link, .. } => self.stops(site, *link)?,
            TerminatorKind::Drop { place, link, .. } => self.drops(site, here.place(place)?, *link)?,
            TerminatorKind::Call { func, args, result, to, fn_span, link, .. } => {
                let to_ty = here.place(result)?;
                let result = if to.is_some() { Some(to_ty) } else { None };
                self.call(Site { span: *fn_span, ..site }, func, args, result, *link)?;
            }
            TerminatorKind::TailCall { func, args, fn_span, link } => {
                let result = Some(here.local(Local(0)));
                self.call(Site { span: *fn_span, ..site }, func, args, result, *link)?;
            }
            TerminatorKind::Assert { cond, why, link, .. } => {
                let ty = here.operand(cond)?;
                need!(Operation, *c.ty(ty) == Type::Bool, "{} is asserted", c.name(ty));
                let args = match why {
                    Assertion::Bounds { len, index } => vec![here.operand(index)?, here.operand(len)?],
                    Assertion::Misaligned { required, found } => vec![here.operand(required)?, here.operand(found)?],
                    Assertion::InvalidEnum { value } => vec![here.operand(value)?],
                    // The others only matter to messages of the compiler.
                    Assertion::Overflow { a, b, .. } => {
                        here.operand(a)?;
                        here.operand(b)?;
                        Vec::new()
                    }
                    Assertion::NegOverflow { a }
                    | Assertion::DivisionByZero { a }
                    | Assertion::RemainderByZero { a } => {
                        here.operand(a)?;
                        Vec::new()
                    }
                    Assertion::ResumedAfterReturn { .. }
                    | Assertion::ResumedAfterPanic { .. }
                    | Assertion::ResumedAfterDrop { .. }
                    | Assertion::NullDereference
                    | Assertion::NullReference => Vec::new(),
                };
                let (inst, abi) = self.callee(here, *link)?;
                self.hands_over(site, Some(inst), abi, &args, None)?;
            }
            TerminatorKind::Asm { operands, .. } => {
                operands.iter().try_for_each(|operand| self.assembly(here, operand))?;
            }
            // `Whole::new` has refused these for the body, whatever its instances are.
            TerminatorKind::Yield { .. }
            | TerminatorKind::CoroutineDrop
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => {}
        }
        match unwinding(&end.kind) {
            Some(Unwind::Terminate { link, .. }) => self.stops(site, link),
            Some(Unwind::Continue) => self.may_unwind(instance),
            _ => Ok(()),
        }
    }

    /// Callers of a function that does not unwind are not prepared for it.
    fn may_unwind(&self, instance: &Instance) -> Checked {
        // If a panic ends the program, no function unwinds, and no body says so.
        let ends = self.c.t.str(self.c.t.meta.panic) != "unwind";
        let can = instance.abi.is_none_or(|abi| self.c.t.abis[abi.index()].can_unwind);
        need!(Edge, can || ends, "something unwinds out of a function that does not");
        Ok(())
    }

    /// The function behind a link, which has to be one that can be called directly.
    fn callee(&self, here: &Here, link: LinkSlot) -> Checked<(&'t Instance, &'t Abi)> {
        let t = self.c.t;
        let Link::Code { inst } = here.link(link) else {
            return Err((Rule::Link, format!("{:?} is no function", here.link(link))));
        };
        let callee = &t.instances[inst.index()];
        match callee.abi {
            Some(abi) => Ok((callee, &t.abis[abi.index()])),
            None => Err((Rule::Link, format!("{inst:?} cannot be called"))),
        }
    }

    /// A call of a function that ends the program.
    fn stops(&self, site: Site, link: LinkSlot) -> Checked {
        let (callee, abi) = self.callee(site.here, link)?;
        self.hands_over(site, Some(callee), abi, &[], None)
    }

    fn drops(&self, site: Site, ty: TyId, link: LinkSlot) -> Checked {
        let (c, here) = (self.c, site.here);
        if let Link::NoDrop = here.link(link) {
            let drops =
                matches!(c.ty(ty), Type::Adt { def, .. } if c.t.adt(*def).is_some_and(|adt| adt.flags.has_drop));
            need!(Link, !drops && !matches!(c.ty(ty), Type::Dyn { .. }), "nothing drops {}", c.name(ty));
            return Ok(());
        }
        let (callee, abi) = self.callee(here, link)?;
        let fits = match &callee.code {
            Code::DropGlue { ty: Some(of), .. } | Code::AsyncDropGlue { ty: of, .. } => c.same(*of, ty),
            Code::DropGlue { ty: None, .. } => true,
            Code::Virtual { index: 0, .. } => matches!(c.ty(ty), Type::Dyn { .. }),
            _ => false,
        };
        need!(Link, fits, "{:?} does not drop {}", callee.code, c.name(ty));
        let [pass, location @ ..] = &abi.args[..] else {
            return Err((Rule::Call, "a function that drops nothing".to_string()));
        };
        let fits = c.t.pointee(pass.ty).is_some_and(|to| c.same(to, ty)) || matches!(callee.code, Code::Virtual { .. });
        need!(Call, fits, "{} for a function that drops {}", c.name(pass.ty), c.name(ty));
        need!(Call, location.len() == usize::from(callee.track_caller), "a function that drops several values");
        if callee.track_caller {
            self.comes_from(site)?;
        }
        Ok(())
    }

    fn call(&self, site: Site, func: &Operand, args: &[Operand], result: Option<TyId>, link: LinkSlot) -> Checked {
        let (c, t, here) = (self.c, self.c.t, site.here);
        let func = here.operand(func)?;
        let args = args.iter().map(|arg| here.operand(arg)).collect::<Checked<Vec<_>>>()?;
        match (here.link(link), c.ty(func)) {
            // Drops a value of a type that has nothing to drop.
            (Link::NoDrop, Type::FnDef { .. }) => Ok(()),
            (Link::Code { inst }, Type::FnDef { .. }) => {
                let callee = &t.instances[inst.index()];
                match callee.abi {
                    Some(abi) => self.hands_over(site, Some(callee), &t.abis[abi.index()], &args, result),
                    None => {
                        let Some(sig) = &callee.sig else {
                            return Err((Rule::Link, format!("{inst:?} cannot be called")));
                        };
                        self.asks_for(site, callee, sig, &args, result)
                    }
                }
            }
            (Link::Variadic { inst, abi }, Type::FnDef { .. }) => {
                let (callee, abi) = (&t.instances[inst.index()], &t.abis[abi.index()]);
                let Some(own) = callee.abi.map(|abi| &t.abis[abi.index()]) else {
                    return Err((Rule::Link, format!("{inst:?} cannot be called")));
                };
                let fixed = |abi: &'t Abi| abi.args.iter().take(abi.fixed as usize).chain([&abi.ret]);
                let fits = abi.variadic && own.variadic && abi.fixed == own.fixed;
                let fits = fits && fixed(abi).zip(fixed(own)).all(|(one, other)| one == other);
                need!(Call, fits, "a convention that is not the one of the function");
                self.hands_over(site, Some(callee), abi, &args, result)
            }
            (Link::Indirect { abi }, Type::FnPtr { sig }) => {
                let abi = &t.abis[abi.index()];
                here.travels(&abi.args, abi, sig)?;
                self.hands_over(site, None, abi, &args, result)
            }
            (link, _) => Err((Rule::Link, format!("a call of {} leads to {link:?}", c.name(func)))),
        }
    }

    /// Whether a call hands over what the convention asks for. Without a result it never returns.
    fn hands_over(
        &self,
        site: Site,
        callee: Option<&Instance>,
        abi: &Abi,
        args: &[TyId],
        result: Option<TyId>,
    ) -> Checked {
        let c = self.c;
        let mut passes = &abi.args[..];
        if callee.is_some_and(|callee| callee.track_caller) {
            self.is_location(passes.last())?;
            passes = &passes[..passes.len() - 1];
            self.comes_from(site)?;
        }
        // What a closure gets comes as a tuple, and it takes the values one by one.
        let mut args = args.to_vec();
        if let Some(Type::Tuple { of }) = args.last().map(|last| c.ty(*last))
            && !(args.len() == passes.len() && passes.last().zip(args.last()).is_some_and(|(p, a)| c.same(p.ty, *a)))
        {
            args.pop();
            args.extend(of);
        }
        need!(Call, args.len() == passes.len(), "{} arguments, where {} travel", args.len(), passes.len());
        let mut both = args.iter().zip(passes);
        let is_virtual = callee.is_some_and(|callee| matches!(callee.code, Code::Virtual { .. }));
        need!(Call, is_virtual || !c.is_for_objects(abi), "a convention for methods of objects");
        if is_virtual {
            // Only the address of the object travels. The rest of the pointer says what to call.
            let is_object = both.next().is_some_and(|(arg, _)| {
                // That is a pointer, or a struct such as `Rc`, or the object itself.
                let halves = c.t.layout(*arg).and_then(|layout| c.halves(layout));
                [halves, c.beside(*arg)].contains(&Some(Beside::Functions))
            });
            need!(Call, is_object, "a method of an object without a list of functions");
        }
        for (arg, pass) in both {
            need!(Call, self.stands_for(*arg, pass.ty), "{} where {} travels", c.name(*arg), c.name(pass.ty));
        }
        self.comes_back(abi.ret.ty, result)
    }

    /// The same for an intrinsic, which has no convention.
    fn asks_for(&self, site: Site, callee: &Instance, sig: &Signature, args: &[TyId], result: Option<TyId>) -> Checked {
        let (c, takes) = (self.c, sig.inputs.len());
        if callee.track_caller {
            self.comes_from(site)?;
        }
        need!(Call, args.len() == takes, "{} arguments for an intrinsic that takes {takes}", args.len());
        for (arg, wanted) in args.iter().zip(&sig.inputs) {
            need!(
                Call,
                self.stands_for(*arg, *wanted),
                "{} where an intrinsic takes {}",
                c.name(*arg),
                c.name(*wanted)
            );
        }
        // `rustc` knows that an assertion ends the program if it does not hold.
        if callee.objection.is_some() && result.is_none() { Ok(()) } else { self.comes_back(sig.output, result) }
    }

    /// Whether what a function gives fits the place for it. Without a place the function never returns.
    fn comes_back(&self, given: TyId, result: Option<TyId>) -> Checked {
        let c = self.c;
        match result {
            Some(result) => {
                need!(Call, c.same(given, result), "the result {} goes to {}", c.name(given), c.name(result));
            }
            None => {
                let has_none = c.t.layout(given).is_some_and(|layout| layout.uninhabited);
                let never = has_none || matches!(c.ty(given), Type::Never);
                need!(Call, never, "nothing comes after a call that can return {}", c.name(given));
            }
        }
        Ok(())
    }

    /// Whether something of one type can go where another one is asked for. That is the same type, but the shim that calls
    /// closures once gives `&mut` also to those that only ask for `&`.
    fn stands_for(&self, arg: TyId, wanted: TyId) -> bool {
        match (self.c.ty(arg), self.c.ty(wanted)) {
            (Type::Ref { to, mutable: true, .. }, Type::Ref { to: wanted, mutable: false, .. }) => {
                self.c.same(*to, *wanted)
            }
            _ => self.c.same(arg, wanted),
        }
    }

    /// Whether the place of a call is known that the callee asks for.
    fn comes_from(&self, site: Site) -> Checked {
        let Some(span) = self.body.caller(site.instance.track_caller, site.span, site.scope) else { return Ok(()) };
        let known = self.c.callers.contains(&span);
        need!(Call, known, "the callee asks where it is called, but nobody says it of {span:?}");
        Ok(())
    }

    fn assembly(&self, here: &Here, operand: &AsmOperand) -> Checked {
        let c = self.c;
        let fits = |ty: TyId| {
            let layout = here.layout(ty)?;
            // Without a value of the type, nothing gets here.
            let fits = layout.repr != AbiRepr::Memory || layout.uninhabited;
            need!(Assembly, fits, "{} in one register", c.name(ty));
            Ok(())
        };
        match operand {
            AsmOperand::In { value, .. } => fits(here.operand(value)?),
            AsmOperand::Out { place, .. } => place.as_ref().map_or(Ok(()), |place| fits(here.place(place)?)),
            AsmOperand::InOut { value, place, .. } => {
                fits(here.operand(value)?)?;
                place.as_ref().map_or(Ok(()), |place| fits(here.place(place)?))
            }
            AsmOperand::Const { value } => here.constant(*value).map(|_| ()),
            AsmOperand::Fn { link, .. } => match here.link(*link) {
                Link::Code { inst } if c.t.instances[inst.index()].symbol.is_some() => Ok(()),
                link => Err((Rule::Link, format!("{link:?} has no symbol"))),
            },
            AsmOperand::Static { def } => {
                need!(Assembly, c.statics.contains_key(def), "{def:?} is no static");
                Ok(())
            }
            AsmOperand::Label { .. } => Ok(()),
        }
    }
}

// -------------------------------------------------------------------- where values come from

/// What a statement does with a local, in the order that it happens.
#[derive(Clone, Copy, Debug)]
enum Use {
    Read(Local),
    /// Something that looks at a flag first to see whether there is a value.
    Drop(Local),
    Write(Local),
    /// The storage begins. There is no value in it.
    Begin(Local),
    /// There is no value any more.
    Lose(Local),
    /// The storage ends, and the value with it.
    End(Local),
}

fn index(place: &Place, see: &mut dyn FnMut(Use)) {
    for step in &place.projection {
        if let Projection::Index { local } = step {
            see(Use::Read(*local));
        }
    }
}

/// Whether the place is somewhere else than in the local.
fn follows(place: &Place) -> bool {
    place.projection.contains(&Projection::Deref)
}

fn read(place: &Place, see: &mut dyn FnMut(Use)) {
    index(place, see);
    see(Use::Read(place.local));
}

fn write(place: &Place, see: &mut dyn FnMut(Use)) {
    index(place, see);
    see(if follows(place) { Use::Read(place.local) } else { Use::Write(place.local) });
}

fn operand(operand: &Operand, see: &mut dyn FnMut(Use)) {
    if let Operand::Copy { place } | Operand::Move { place } = operand {
        read(place, see);
    }
}

fn statement(kind: &StatementKind, see: &mut dyn FnMut(Use)) {
    match kind {
        StatementKind::Assign { to, value } => {
            rvalue(value, see);
            write(to, see);
        }
        StatementKind::SetDiscriminant { place, .. } => write(place, see),
        StatementKind::StorageLive { local } => see(Use::Begin(*local)),
        StatementKind::StorageDead { local } => see(Use::End(*local)),
        StatementKind::Assume { value } => operand(value, see),
        StatementKind::CopyNonOverlapping { from, to, count } => {
            [from, to, count].into_iter().for_each(|one| operand(one, see));
        }
        // Nobody makes code from these. The storage of a local begins with `StorageLive`, unless an option asks for more.
        StatementKind::StorageAlloc { .. }
        | StatementKind::FakeRead { .. }
        | StatementKind::Mention { .. }
        | StatementKind::Ascribe { .. }
        | StatementKind::DropHint { .. }
        | StatementKind::Coverage
        | StatementKind::ConstEvalCounter
        | StatementKind::Nop => {}
    }
}

fn rvalue(value: &Rvalue, see: &mut dyn FnMut(Use)) {
    match value {
        Rvalue::Use { value }
        | Rvalue::UseWithoutRetag { value }
        | Rvalue::Repeat { value, .. }
        | Rvalue::Cast { value, .. }
        | Rvalue::Unary { a: value, .. }
        | Rvalue::WrapBinder { value, .. } => operand(value, see),
        Rvalue::Binary { a, b, .. } => [a, b].into_iter().for_each(|one| operand(one, see)),
        Rvalue::Aggregate { fields, .. } => fields.iter().for_each(|one| operand(one, see)),
        Rvalue::Ref { place, .. } | Rvalue::CopyForDeref { place } | Rvalue::Reborrow { place, .. } => read(place, see),
        // To drop an enum, a body looks at a flag, and then at the variant.
        Rvalue::Discriminant { place } => {
            index(place, see);
            see(if follows(place) { Use::Read(place.local) } else { Use::Drop(place.local) });
        }
        // Whoever has the address can write there.
        Rvalue::RawPtr { place, .. } => write(place, see),
        Rvalue::ThreadLocal { .. } => {}
    }
}

/// What the end of a block does before it goes anywhere.
fn ending(end: &TerminatorKind, see: &mut dyn FnMut(Use)) {
    match end {
        TerminatorKind::Switch { on, .. } => operand(on, see),
        TerminatorKind::Return => see(Use::Read(Local(0))),
        TerminatorKind::Drop { place, .. } => {
            index(place, see);
            let whole = place.projection.is_empty();
            see(if follows(place) { Use::Read(place.local) } else { Use::Drop(place.local) });
            if whole {
                see(Use::Lose(place.local));
            }
        }
        TerminatorKind::Call { func, args, result, .. } => {
            operand(func, see);
            args.iter().for_each(|arg| operand(arg, see));
            // The result goes there only if the function returns.
            index(result, see);
            if follows(result) {
                see(Use::Read(result.local));
            }
        }
        TerminatorKind::TailCall { func, args, .. } => {
            operand(func, see);
            args.iter().for_each(|arg| operand(arg, see));
        }
        TerminatorKind::Assert { cond, why, .. } => {
            operand(cond, see);
            match why {
                Assertion::Bounds { len: a, index: b } | Assertion::Misaligned { required: a, found: b } => {
                    [a, b].into_iter().for_each(|one| operand(one, see));
                }
                Assertion::InvalidEnum { value } => operand(value, see),
                _ => {}
            }
        }
        TerminatorKind::Asm { operands, .. } => {
            for one in operands {
                match one {
                    AsmOperand::In { value, .. } | AsmOperand::InOut { value, .. } => operand(value, see),
                    _ => {}
                }
            }
        }
        TerminatorKind::Goto { .. }
        | TerminatorKind::UnwindResume
        | TerminatorKind::UnwindTerminate { .. }
        | TerminatorKind::Unreachable
        | TerminatorKind::Yield { .. }
        | TerminatorKind::CoroutineDrop
        | TerminatorKind::FalseEdge { .. }
        | TerminatorKind::FalseUnwind { .. } => {}
    }
}

/// What the end of a block writes before the next block begins, unless something unwinds.
fn results(end: &TerminatorKind, see: &mut dyn FnMut(Use)) {
    match end {
        TerminatorKind::Call { result, .. } => write(result, see),
        TerminatorKind::Asm { operands, .. } => {
            for one in operands {
                if let AsmOperand::Out { place: Some(place), .. } | AsmOperand::InOut { place: Some(place), .. } = one {
                    write(place, see);
                }
            }
        }
        _ => {}
    }
}

/// What is known of the locals at some place: [`SETS`], one behind the other.
#[derive(Clone, PartialEq, Eq)]
struct Known {
    /// How many words a set has.
    words: usize,
    bits: Vec<u64>,
}

/// Every way to here has given the local a value.
const VALUE: usize = 0;
/// The storage of the local has begun on every way to here.
const STORAGE: usize = 1;
/// Some way to here has given the local a value.
const PERHAPS: usize = 2;
/// On some way to here the last number in the local was 0, or nobody knows it.
const ZERO: usize = 3;
/// On some way to here the last number in the local was 1, or nobody knows it.
const ONE: usize = 4;
const SETS: usize = 5;

impl Known {
    fn has(&self, set: usize, local: Local) -> bool {
        self.bits[set * self.words + local.index() / 64] >> (local.0 % 64) & 1 == 1
    }

    fn put(&mut self, set: usize, local: Local, to: bool) {
        let (word, bit) = (&mut self.bits[set * self.words + local.index() / 64], 1 << (local.0 % 64));
        if to { *word |= bit } else { *word &= !bit }
    }

    fn apply(&mut self, one: Use) {
        match one {
            Use::Read(_) | Use::Drop(_) => {}
            Use::Write(local) => [VALUE, PERHAPS, ZERO, ONE].into_iter().for_each(|set| self.put(set, local, true)),
            Use::Begin(local) => {
                self.put(STORAGE, local, true);
                self.put(VALUE, local, false);
                self.put(PERHAPS, local, false);
            }
            Use::Lose(local) => {
                self.put(VALUE, local, false);
                self.put(PERHAPS, local, false);
            }
            Use::End(local) => {
                self.put(STORAGE, local, false);
                self.put(VALUE, local, false);
                self.put(PERHAPS, local, false);
            }
        }
    }

    /// Takes in what is known on another way to the same place. Returns whether that changes anything.
    fn join(&mut self, other: &Known) -> bool {
        let perhaps = PERHAPS * self.words;
        let mut changed = false;
        for (n, (word, other)) in self.bits.iter_mut().zip(&other.bits).enumerate() {
            let joined = if n < perhaps { *word & other } else { *word | other };
            changed |= joined != *word;
            *word = joined;
        }
        changed
    }
}

/// The locals that nobody has the address of, so that only what names them can change them.
fn unborrowed(body: &Body) -> Vec<bool> {
    let mut all = vec![true; body.locals.len()];
    for one in body.blocks.iter().flat_map(|block| &block.statements) {
        if let StatementKind::Assign { value, .. } = &one.kind
            && let Rvalue::Ref { place, .. } | Rvalue::RawPtr { place, .. } | Rvalue::Reborrow { place, .. } = value
        {
            all[place.local.index()] = false;
        }
    }
    all
}

/// What is known at the start of each block.
///
/// If the code that makes a value never runs, `rustc` leaves it out, but not the drop of the value. It is behind a flag,
/// which is never set then. So this follows flags: locals that get the numbers 0 and 1.
struct Flow<'h, 'c, 't, 'a> {
    here: &'h Here<'c, 't, 'a>,
    /// See [`unborrowed`].
    flags: Vec<bool>,
    /// Nothing for blocks that no way leads to.
    starts: Vec<Option<Known>>,
}

impl<'h, 'c, 't, 'a> Flow<'h, 'c, 't, 'a> {
    fn new(here: &'h Here<'c, 't, 'a>, live: &[bool]) -> Self {
        let body = here.body;
        let words = body.locals.len().div_ceil(64);
        let mut first = Known { words, bits: vec![0; SETS * words] };
        // Without a statement that begins it, the storage is always there.
        (0..body.locals.len() as u32).for_each(|local| first.put(STORAGE, Local(local), true));
        for statement in body.blocks.iter().flat_map(|block| &block.statements) {
            if let StatementKind::StorageLive { local } = statement.kind {
                first.put(STORAGE, local, false);
            }
        }
        for local in (1..=body.args).map(Local) {
            for set in 0..SETS {
                first.put(set, local, true);
            }
        }
        let mut flow = Flow { here, flags: unborrowed(body), starts: vec![None; body.blocks.len()] };
        flow.starts[0] = Some(first);
        let mut open = vec![false; body.blocks.len()];
        open[0] = true;
        while open.contains(&true) {
            for n in 0..body.blocks.len() {
                if !std::mem::replace(&mut open[n], false) {
                    continue;
                }
                let Some(mut known) = flow.starts[n].clone() else { continue };
                let block = &body.blocks[n];
                block.statements.iter().for_each(|one| flow.pass(&one.kind, &mut known));
                let end = &block.end.kind;
                let only = flow.only(&known, end);
                ending(end, &mut |one| known.apply(one));
                let mut after = known.clone();
                results(end, &mut |one| after.apply(one));
                ways(end, &mut |to, unwinds| {
                    if !live[to.index()] || !unwinds && only.is_some_and(|only| only != Some(to)) {
                        return;
                    }
                    let to = to.index();
                    let known = if unwinds { &known } else { &after };
                    open[to] |= match &mut flow.starts[to] {
                        Some(start) => start.join(known),
                        start => {
                            *start = Some(known.clone());
                            true
                        }
                    };
                });
            }
        }
        flow
    }

    /// What is known after a statement.
    fn pass(&self, kind: &StatementKind, known: &mut Known) {
        statement(kind, &mut |one| known.apply(one));
        if let StatementKind::Assign { to, value: Rvalue::Use { value } | Rvalue::UseWithoutRetag { value } } = kind
            && to.projection.is_empty()
            && let Some(number @ (0 | 1)) = self.here.known(value)
        {
            known.put(ZERO, to.local, number == 0);
            known.put(ONE, to.local, number == 1);
        }
    }

    /// Where a block goes if nothing unwinds, if that is certain: to one block, or to none.
    fn only(&self, known: &Known, end: &TerminatorKind) -> Option<Option<Block>> {
        let number = |of: &Operand| match of {
            Operand::Copy { place } | Operand::Move { place }
                if place.projection.is_empty() && self.flags[place.local.index()] =>
            {
                match [ZERO, ONE].map(|set| known.has(set, place.local)) {
                    [true, false] => Some(0),
                    [false, true] => Some(1),
                    _ => None,
                }
            }
            _ => self.here.known(of),
        };
        match end {
            TerminatorKind::Switch { on, values, targets } => Some(Some(chosen(values, targets, number(on)?))),
            TerminatorKind::Assert { cond, expected, .. } => (number(cond)? != u128::from(*expected)).then_some(None),
            _ => None,
        }
    }

    /// Whether anything leads to a block.
    fn runs(&self, block: u32) -> bool {
        self.starts[block as usize].is_some()
    }

    /// Looks for a use without a value in one block. Returns the number of the statement, and why.
    fn check(&self, block: u32) -> Result<(), (u32, String)> {
        let Some(mut known) = self.starts[block as usize].clone() else { return Ok(()) };
        let block = &self.here.body.blocks[block as usize];
        let mut uses = Vec::new();
        for at in 0..=block.statements.len() {
            uses.clear();
            let mut see = |one| uses.push(one);
            match block.statements.get(at) {
                Some(one) => statement(&one.kind, &mut see),
                None => {
                    ending(&block.end.kind, &mut see);
                    results(&block.end.kind, &mut see);
                }
            }
            for one in &uses {
                self.fits(&known, *one).map_err(|why| (at as u32, why))?;
                known.apply(*one);
            }
        }
        Ok(())
    }

    fn fits(&self, known: &Known, one: Use) -> Result<(), String> {
        let (set, local) = match one {
            Use::Read(local) => (VALUE, local),
            Use::Drop(local) => (PERHAPS, local),
            Use::Write(local) => (STORAGE, local),
            Use::Begin(_) | Use::Lose(_) | Use::End(_) => return Ok(()),
        };
        // Without bytes there is nothing to miss.
        let empty = |layout: &Layout| layout.sized && layout.size == 0;
        if known.has(set, local) || self.here.c.t.layout(self.here.local(local)).is_some_and(empty) {
            return Ok(());
        }
        Err(match set {
            VALUE => format!("local {} is used, but not every way here gives it a value", local.0),
            PERHAPS => format!("local {} is used, but no way here gives it a value", local.0),
            _ => format!("local {} gets a value, but not every way here begins its storage", local.0),
        })
    }
}
