//! Faults in bodies, and in what their instances fill in.

use frc_export::*;

use crate::Fault;
use crate::records::{Records, Seen, Site, assign, copy, direct};

// What to look for.

fn link_of(end: &TerminatorKind) -> Option<LinkSlot> {
    match end {
        TerminatorKind::Drop { link, .. }
        | TerminatorKind::Call { link, .. }
        | TerminatorKind::TailCall { link, .. }
        | TerminatorKind::Assert { link, .. }
        | TerminatorKind::UnwindTerminate { link, .. } => Some(*link),
        _ => None,
    }
}

fn link_mut(end: &mut TerminatorKind) -> &mut LinkSlot {
    match end {
        TerminatorKind::Drop { link, .. }
        | TerminatorKind::Call { link, .. }
        | TerminatorKind::TailCall { link, .. }
        | TerminatorKind::Assert { link, .. }
        | TerminatorKind::UnwindTerminate { link, .. } => link,
        other => panic!("no link: {other:?}"), // ubs:ignore - only tests use this
    }
}

/// The function that a call leads to, if nothing has to be looked up first.
fn callee(s: Seen, end: &TerminatorKind) -> Option<usize> {
    let TerminatorKind::Call { link, .. } = end else { return None };
    match s.link(*link) {
        Link::Code { inst } => Some(inst.index()).filter(|at| s.file.instances[*at].abi.is_some()),
        _ => None,
    }
}

/// The intrinsic that a call leads to.
fn intrinsic(s: Seen, end: &TerminatorKind) -> Option<usize> {
    let TerminatorKind::Call { link, .. } = end else { return None };
    match s.link(*link) {
        Link::Code { inst } => Some(inst.index()).filter(|at| s.file.instances[*at].sig.is_some()),
        _ => None,
    }
}

/// A call of a function whose code is somewhere else, so that only the call is wrong if its convention is.
fn is_outside(s: Seen, end: &TerminatorKind) -> bool {
    callee(s, end).is_some_and(|at| !s.file.instances[at].here && !is_virtual(s, end))
}

fn is_virtual(s: Seen, end: &TerminatorKind) -> bool {
    callee(s, end).is_some_and(|at| matches!(s.file.instances[at].code, Code::Virtual { .. }))
}

fn call(f: &mut Records, site: Site) -> (&mut Vec<Operand>, &mut Place, &mut Option<Block>) {
    match f.end_mut(site) {
        TerminatorKind::Call { args, result, to, .. } => (args, result, to),
        other => panic!("no call: {other:?}"), // ubs:ignore - only tests use this
    }
}

/// Whether nothing decides on the way to the block with this end, so that it certainly runs.
fn is_certain(s: Seen, end: &TerminatorKind) -> bool {
    let ends = || s.body.blocks.iter().map(|block| &block.end.kind);
    let mut at = ends().next();
    for _ in ends() {
        if at.is_some_and(|at| std::ptr::eq(at, end)) {
            return true;
        }
        at = match at {
            Some(
                TerminatorKind::Goto { to, .. }
                | TerminatorKind::Drop { to, .. }
                | TerminatorKind::Assert { to, .. }
                | TerminatorKind::Call { to: Some(to), .. },
            ) => ends().nth(to.index()),
            _ => None,
        };
    }
    false
}

fn is_drop(end: &TerminatorKind) -> bool {
    matches!(end, TerminatorKind::Drop { .. })
}

/// Any place in a block that runs, to put a statement there.
fn anywhere(f: &Records, n: usize) -> Option<Site> {
    f.end(n, |_, _, _| true).map(|site| Site { statement: 0, ..site })
}

/// The start of a body, which always runs.
fn start(f: &Records, n: usize) -> Option<Site> {
    f.body(n, |_| true)
}

/// Assigns something to a new local of this type.
fn set(f: &mut Records, site: Site, ty: TyId, value: Rvalue) -> Option<At> {
    let to = f.local(site.body, ty);
    f.insert(site, assign(&to, value));
    Some(site.one())
}

/// Reads a place that is some steps away from a new local of the first type, as something of the second.
fn follow(f: &mut Records, site: Site, from: TyId, steps: Vec<Projection>, to: TyId) -> Option<At> {
    let mut place = f.local(site.body, from);
    place.projection = steps;
    set(f, site, to, Rvalue::Use { value: copy(&place) })
}

/// Something of this type, without a value.
fn some(f: &mut Records, site: Site, ty: TyId) -> Operand {
    let place = f.local(site.body, ty);
    copy(&place)
}

/// Converts something of one type to another one.
fn cast(f: &mut Records, site: Site, kind: Cast, from: TyId, to: TyId, link: Option<LinkSlot>) -> Option<At> {
    let (value, slot) = (some(f, site, from), f.slot(site.body, to));
    set(f, site, to, Rvalue::Cast { kind, value, to: slot, link })
}

/// An enum with more than one variant that there can be values of.
fn enum_(f: &Records) -> Option<TyId> {
    let has_fields = |ty: TyId| f.adt_of(ty).is_some_and(|adt| !adt.variants[0].fields.is_empty());
    f.laid(|_, one| matches!(one.variants, Variants::Many { .. }) && one.size > 0 && has_fields(one.ty))
}

fn function_pointer(f: &mut Records) -> TyId {
    let (output, abi) = (f.u32_(), StrId(0));
    let sig = Signature { inputs: Vec::new(), output, abi, unsafe_: false, variadic: false };
    f.simple(Type::FnPtr { sig })
}

/// A pointer to an object whose functions are known.
fn object(f: &Records) -> Option<TyId> {
    f.laid(|ty, one| {
        matches!(ty, Type::Ref { .. })
            && matches!(one.repr, AbiRepr::Pair { b: Scalar { kind: ScalarKind::Pointer { .. }, .. }, .. })
    })
}

fn string(f: &Records) -> Option<TyId> {
    f.laid(|ty, _| matches!(ty, Type::Ref { to, .. } if f.types[to.index()] == Type::Str))
}

fn is_unsize(value: &Rvalue, s: Seen, wanted: impl Fn(&Link) -> bool) -> bool {
    matches!(value, Rvalue::Cast { kind: Cast::Unsize, link: Some(link), .. } if wanted(s.link(*link)))
}

/// Lets the link of a conversion or a static for each thread lead to something else.
fn relink(f: &mut Records, site: Site, to: Link) -> Option<At> {
    let slot = match f.assignment(site).1 {
        Rvalue::Cast { link: Some(link), .. } | Rvalue::ThreadLocal { link, .. } => *link,
        _ => return None,
    };
    f.relink(site, slot, to);
    Some(site.one())
}

fn relink_end(f: &mut Records, site: Site, to: Link) -> Option<At> {
    let slot = *link_mut(f.end_mut(site));
    f.relink(site, slot, to);
    Some(site.one())
}

fn is_reify(value: &Rvalue) -> bool {
    matches!(value, Rvalue::Cast { kind: Cast::ReifyFnPointer, .. })
}

fn is_assembly(end: &TerminatorKind) -> bool {
    matches!(end, TerminatorKind::Asm { .. })
}

fn operands(f: &mut Records, site: Site) -> &mut Vec<AsmOperand> {
    match f.end_mut(site) {
        TerminatorKind::Asm { operands, .. } => operands,
        other => panic!("no assembly: {other:?}"), // ubs:ignore - only tests use this
    }
}

fn switch(f: &mut Records, site: Site) -> (&mut Operand, &mut Vec<u128>, &mut Vec<Block>) {
    match f.end_mut(site) {
        TerminatorKind::Switch { on, values, targets } => (on, values, targets),
        other => panic!("no switch: {other:?}"), // ubs:ignore - only tests use this
    }
}

fn is_switch(end: &TerminatorKind) -> bool {
    matches!(end, TerminatorKind::Switch { values, .. } if !values.is_empty())
}

fn aggregate(f: &mut Records, site: Site) -> (&mut Aggregate, &mut Vec<Operand>) {
    match f.assignment(site).1 {
        Rvalue::Aggregate { kind, fields } => (kind, fields),
        other => panic!("no aggregate: {other:?}"), // ubs:ignore - only tests use this
    }
}

/// One way for each rule's conditions to be broken.
#[rustfmt::skip]
pub const FAULTS: &[Fault] = &[
    // ------------------------------------------------------------ blocks and the ways between them
    Fault(Rule::Edge, "a body without a block", |f, n| {
        let site = f.body(n, |s| s.filled.dead.is_empty())?;
        f.bodies[site.body].blocks.clear();
        Some(site.all())
    }),
    Fault(Rule::Edge, "the first block is a cleanup", |f, n| {
        let site = start(f, n)?;
        f.bodies[site.body].blocks[0].cleanup = true;
        Some(site.all())
    }),
    Fault(Rule::Edge, "unwinding goes on, but not in a cleanup", |f, n| {
        let site = f.end(n, |_, block, _| !block.cleanup)?;
        *f.end_mut(site) = TerminatorKind::UnwindResume;
        Some(site.all())
    }),
    Fault(Rule::Edge, "unwinding ends, but not in a cleanup", |f, n| {
        let site = f.end(n, |_, block, _| !block.cleanup)?;
        let link = f.link_slot(site.body, LinkKind::Abort, &Link::Dead);
        *f.end_mut(site) = TerminatorKind::UnwindTerminate { reason: Terminate::Abi, link };
        Some(site.all())
    }),
    Fault(Rule::Edge, "a cleanup returns", |f, n| {
        let site = f.end(n, |_, block, _| block.cleanup)?;
        *f.end_mut(site) = TerminatorKind::Return;
        Some(site.all())
    }),
    Fault(Rule::Edge, "a cleanup returns", |f, n| {
        let site = f.end(n, |_, block, _| block.cleanup)?;
        let (span, ty) = (SpanId(0), f.u32_());
        let link = f.link_slot(site.body, LinkKind::TailCall, &Link::Dead);
        let func = some(f, site, ty);
        *f.end_mut(site) = TerminatorKind::TailCall { func, args: Vec::new(), fn_span: span, link };
        Some(site.all())
    }),
    Fault(Rule::Edge, "a cleanup unwinds", |f, n| {
        let site = f.end(n, |_, block, end| {
            block.cleanup && matches!(end, TerminatorKind::Drop { .. } | TerminatorKind::Call { .. })
        })?;
        let (TerminatorKind::Drop { unwind, .. } | TerminatorKind::Call { unwind, .. }) = f.end_mut(site) else {
            return None;
        };
        *unwind = if n % 2 == 0 { Unwind::Continue } else { Unwind::Cleanup { to: Block(site.block as u32) } };
        Some(site.all())
    }),
    Fault(Rule::Edge, "what ends a cleanup, but not in one", |f, n| {
        let site = f.end(n, |_, block, end| !block.cleanup && is_drop(end))?;
        let link = f.link_slot(site.body, LinkKind::Abort, &Link::Dead);
        let TerminatorKind::Drop { unwind, .. } = f.end_mut(site) else { return None };
        *unwind = Unwind::Terminate { reason: Terminate::InCleanup, link };
        Some(site.all())
    }),
    Fault(Rule::Edge, "the first block comes after another one", |f, n| {
        let site = f.end(n, |_, block, _| !block.cleanup)?;
        *f.end_mut(site) = TerminatorKind::Goto { to: Block(0), unroll: Vec::new() };
        Some(site.all())
    }),
    Fault(Rule::Edge, "is not a cleanup", |f, n| {
        let site = f.end(n, |s, block, end| {
            !block.cleanup && s.body.blocks.len() > 1 && matches!(end, TerminatorKind::Call { .. }) && !s.body.blocks[1].cleanup
        })?;
        let TerminatorKind::Call { unwind, .. } = f.end_mut(site) else { return None };
        *unwind = Unwind::Cleanup { to: Block(1) };
        Some(site.all())
    }),
    Fault(Rule::Edge, "is a cleanup", |f, n| {
        let first = |s: &Body| s.blocks.iter().position(|block| block.cleanup);
        let site = f.end(n, |s, block, _| !block.cleanup && first(s.body).is_some())?;
        let to = Block(first(&f.bodies[site.body])? as u32);
        *f.end_mut(site) = TerminatorKind::Goto { to, unroll: Vec::new() };
        Some(site.all())
    }),
    Fault(Rule::Edge, "something unwinds out of a function that does not", |f, n| {
        if f.strings[f.metas[0].panic.index()] != "unwind" {
            return None;
        }
        let site = f.end(n, |s, _, end| {
            let goes_on = matches!(end, TerminatorKind::UnwindResume)
                || matches!(end, TerminatorKind::Drop { unwind: Unwind::Continue, .. })
                || matches!(end, TerminatorKind::Call { unwind: Unwind::Continue, .. });
            goes_on && f.abis[s.instance.abi.unwrap().index()].can_unwind
        })?;
        f.own_abi(site.inst).can_unwind = false;
        Some(site.one())
    }),

    // ------------------------------------------------------------ constructs of earlier forms
    Fault(Rule::Construct, "an early form of a drop that waits", |f, n| {
        let site = f.end(n, |_, _, end| is_drop(end))?;
        let TerminatorKind::Drop { to, coroutine_drop, .. } = f.end_mut(site) else { return None };
        *coroutine_drop = Some(*to);
        Some(site.all())
    }),
    Fault(Rule::Construct, "has no meaning in a final body", |f, n| {
        let site = f.end(n, |_, _, _| true)?;
        let (ty, to) = (f.u32_(), Block(site.block as u32));
        let (value, argument) = (some(f, site, ty), f.local(site.body, ty));
        *f.end_mut(site) = match n % 4 {
            0 => TerminatorKind::CoroutineDrop,
            1 => TerminatorKind::FalseEdge { real: to, imaginary: to },
            2 => TerminatorKind::FalseUnwind { real: to, unwind: Unwind::Continue },
            _ => TerminatorKind::Yield { value, resume: to, argument, drop: None },
        };
        Some(site.all())
    }),
    Fault(Rule::Construct, "has no meaning in a final body", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (place, to) = (f.local(site.body, ty), f.reference(ty, false));
        let kind = if n % 2 == 0 { Borrow::FakeShallow } else { Borrow::FakeDeep };
        set(f, site, to, Rvalue::Ref { kind, place })?;
        Some(site.all())
    }),
    Fault(Rule::Construct, "has no meaning in a final body", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let place = f.local(site.body, ty);
        let kind = match n % 2 {
            0 => StatementKind::FakeRead { cause: FakeRead::Let, place },
            _ => StatementKind::Ascribe { place },
        };
        f.insert(site, kind);
        Some(site.one())
    }),
    Fault(Rule::Construct, "has no meaning in a final body", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let place = f.local(site.body, ty);
        set(f, site, ty, Rvalue::CopyForDeref { place })
    }),
    Fault(Rule::Construct, "has no meaning in a final body", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (from, to) = (f.raw(ty, true), f.raw(ty, false));
        cast(f, site, [Cast::MutToConstPointer, Cast::ArrayToPointer][n % 2], from, to, None)
    }),
    Fault(Rule::Construct, "has no meaning in a final body", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let slot = f.slot(site.body, ty);
        let step = match n % 4 {
            0 => Projection::OpaqueCast { ty: slot },
            1 => Projection::PhantomDeref,
            2 => Projection::MaybeDangling,
            _ => Projection::View { fields: Vec::new() },
        };
        follow(f, site, ty, vec![step], ty)
    }),

    // ------------------------------------------------------------ links
    Fault(Rule::Link, "and no", |f, n| {
        let site = f.end(n, |_, _, end| link_of(end).is_some())?;
        let slot = link_of(f.end_mut(site))?;
        let kind = &mut f.bodies[site.body].links[slot.index()];
        *kind = if *kind == LinkKind::Call { LinkKind::Drop } else { LinkKind::Call };
        Some(site.all())
    }),
    Fault(Rule::Link, "is for two constructs", |f, n| {
        // The link of an earlier block for the same kind of construct.
        let earlier = |s: Seen, end: &TerminatorKind| {
            let own = link_of(end)?;
            let same = |link: &LinkSlot| s.body.links[link.index()] == s.body.links[own.index()];
            let before = s.body.blocks.iter().map(|one| link_of(&one.end.kind)).take_while(|link| *link != Some(own));
            before.flatten().find(same)
        };
        let site = f.end(n, |s, _, end| earlier(s, end).is_some())?;
        let first = earlier(f.seen(site.inst), f.end_of(site))?;
        *link_mut(f.end_mut(site)) = first;
        Some(site.all())
    }),
    Fault(Rule::Link, "with Some", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let link = f.link_slot(site.body, LinkKind::FnPointer, &Link::Dead);
        cast(f, site, Cast::IntToInt, ty, ty, Some(link))?;
        Some(site.all())
    }),
    Fault(Rule::Link, "with None", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let kind = [Cast::ReifyFnPointer, Cast::ClosureFnPointer, Cast::Unsize][n % 3];
        cast(f, site, kind, ty, ty, None)?;
        Some(site.all())
    }),
    Fault(Rule::Link, "is no function", |f, n| {
        let site = f.end(n, |_, _, end| {
            matches!(end, TerminatorKind::Drop { .. } | TerminatorKind::Assert { .. } | TerminatorKind::UnwindTerminate { .. })
        })?;
        relink_end(f, site, Link::Length { len: 1 })
    }),
    Fault(Rule::Link, "cannot be called", |f, n| {
        let site = f.end(n, |_, _, end| matches!(end, TerminatorKind::Drop { .. } | TerminatorKind::Assert { .. }))?;
        let inst = f.built_in()?;
        relink_end(f, site, Link::Code { inst })
    }),
    Fault(Rule::Link, "cannot be called", |f, n| {
        let site = f.end(n, |s, _, end| is_outside(s, end))?;
        let at = callee(f.seen(site.inst), f.end_of(site))?;
        f.instances[at].abi = None;
        Some(site.one())
    }),
    Fault(Rule::Link, "cannot be called", |f, n| {
        let variadic = |s: Seen, end: &TerminatorKind| match s.link(link_of(end)?) {
            Link::Variadic { inst, .. } => Some(*inst),
            _ => None,
        };
        let any = f.end(n, |s, _, end| variadic(s, end).is_some())?;
        let callee = variadic(f.seen(any.inst), f.end_of(any))?;
        // Every call of it is wrong now, and the first one counts.
        let all = (0..).map_while(|n| f.end(n, |s, _, end| variadic(s, end) == Some(callee)));
        let first = all.min_by_key(|site| (site.body, site.inst, site.block))?;
        f.instances[callee.index()].abi = None;
        Some(first.one())
    }),
    Fault(Rule::Link, "nothing drops", |f, n| {
        let site = f.end(n, |s, _, end| match end {
            TerminatorKind::Drop { place, .. } => f.adt_of(s.place(place)).is_some_and(|adt| adt.flags.has_drop),
            _ => false,
        })?;
        relink_end(f, site, Link::NoDrop)
    }),
    Fault(Rule::Link, "nothing drops", |f, n| {
        let site = f.end(n, |s, _, end| match end {
            TerminatorKind::Drop { place, .. } => matches!(s.ty(s.place(place)), Type::Dyn { .. }),
            _ => false,
        })?;
        relink_end(f, site, Link::NoDrop)
    }),
    Fault(Rule::Link, "does not drop", |f, n| {
        let site = f.end(n, |_, _, end| is_drop(end))?;
        let at = f.instance(0, |one| one.abi.is_some() && matches!(one.code, Code::Item { .. }))?;
        relink_end(f, site, Link::Code { inst: InstId(at as u32) })
    }),
    Fault(Rule::Link, "leads to", |f, n| {
        let site = f.end(n, |_, _, end| matches!(end, TerminatorKind::Call { .. }))?;
        relink_end(f, site, Link::Length { len: 1 })
    }),
    Fault(Rule::Link, "leads to", |f, n| {
        // Something else than a function is called.
        let (site, ty) = (f.end(n, |s, _, end| callee(s, end).is_some())?, f.u32_());
        let other = some(f, site, ty);
        let TerminatorKind::Call { func, .. } = f.end_mut(site) else { return None };
        *func = other;
        Some(site.one())
    }),
    Fault(Rule::Link, "has no symbol", |f, n| {
        let symbol = |end: &TerminatorKind| {
            let TerminatorKind::Asm { operands, .. } = end else { return None };
            operands.iter().find_map(|one| match one {
                AsmOperand::Fn { link, .. } => Some(*link),
                _ => None,
            })
        };
        let site = f.end(n, |_, _, end| symbol(end).is_some())?;
        let (slot, inst) = (symbol(f.end_mut(site))?, f.built_in()?);
        f.relink(site, slot, Link::Code { inst });
        Some(site.one())
    }),
    Fault(Rule::Link, "is no static for each thread", |f, n| {
        let site = f.value(n, |_, value, _| matches!(value, Rvalue::ThreadLocal { .. }))?;
        relink(f, site, Link::Dead)
    }),
    Fault(Rule::Link, "is no static for each thread", |f, n| {
        let site = f.value(n, |s, value, _| {
            matches!(value, Rvalue::ThreadLocal { link, .. } if matches!(s.link(*link), Link::Static { .. }))
        })?;
        let Rvalue::ThreadLocal { def, .. } = *f.assignment(site).1 else { return None };
        f.statics.iter_mut().find(|one| one.def == def)?.thread_local = false;
        Some(site.one())
    }),
    Fault(Rule::Link, "does not find", |f, n| {
        let site = f.value(n, |_, value, _| matches!(value, Rvalue::ThreadLocal { .. }))?;
        relink(f, site, Link::Code { inst: InstId(0) })
    }),
    Fault(Rule::Link, "is no function", |f, n| {
        let site = f.value(n, |_, value, _| is_reify(value))?;
        relink(f, site, Link::Length { len: 1 })
    }),
    Fault(Rule::Link, "has no address", |f, n| {
        let site = f.value(n, |_, value, _| is_reify(value))?;
        let inst = f.built_in()?;
        relink(f, site, Link::Code { inst })
    }),
    Fault(Rule::Link, "asks for the place of a call through a pointer", |f, n| {
        let site = f.value(n, |_, value, _| is_reify(value))?;
        let at = f.instance(0, |one| one.track_caller && one.symbol.is_some() && one.abi.is_some())?;
        relink(f, site, Link::Code { inst: InstId(at as u32) })
    }),
    Fault(Rule::Link, "a closure with variables has no function of its own", |f, n| {
        let is_closure = |value: &Rvalue| matches!(value, Rvalue::Cast { kind: Cast::ClosureFnPointer, .. });
        let site = f.value(n, |_, value, _| is_closure(value))?;
        let at = f.instance(0, |one| {
            let abi = one.abi.and_then(|abi| f.abis[abi.index()].args.first());
            !one.track_caller && one.symbol.is_some() && abi.is_some_and(|pass| pass.mode != PassMode::Ignore)
        })?;
        relink(f, site, Link::Code { inst: InstId(at as u32) })
    }),
    Fault(Rule::Link, "a length of", |f, n| {
        let site = f.value(n, |s, value, _| is_unsize(value, s, |link| matches!(link, Link::Length { .. })))?;
        relink(f, site, Link::Length { len: 1 << 40 })
    }),
    Fault(Rule::Link, "from", |f, n| {
        let site = f.value(n, |s, value, _| {
            is_unsize(value, s, |link| matches!(link, Link::Length { .. } | Link::Vtable { .. }))
        })?;
        relink(f, site, Link::SameVtable)
    }),
    Fault(Rule::Link, "from", |f, n| {
        let site = f.value(n, |s, value, _| {
            is_unsize(value, s, |link| matches!(link, Link::SameVtable | Link::SuperVtable { .. }))
        })?;
        relink(f, site, Link::Length { len: 1 })
    }),
    Fault(Rule::Link, "from", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let link = f.link_slot(site.body, LinkKind::Unsize, &Link::Length { len: 1 });
        cast(f, site, Cast::Unsize, ty, ty, Some(link))
    }),
    Fault(Rule::Memory, "for size and alignment", |f, n| {
        // The functions of another type.
        let list = |s: Seen, value: &Rvalue| match value {
            Rvalue::Cast { kind: Cast::Unsize, link: Some(link), .. } => match s.link(*link) {
                Link::Vtable { memory } => Some(*memory),
                _ => None,
            },
            _ => None,
        };
        let site = f.value(n, |s, value, _| list(s, value).is_some())?;
        let old = list(f.seen(site.inst), f.assignment_of(site))?;
        // The size and the alignment follow the function that drops.
        let word = f.metas[0].pointer_bytes as usize;
        let about = |memory: AllocId| match &f.allocs[memory.index()] {
            Alloc::Memory { data, .. } => f.bytes.get(data.start as usize..).and_then(|one| one.get(word..3 * word)),
            _ => None,
        };
        let other = f.allocs.iter().find_map(|one| match one {
            Alloc::Vtable { memory, .. } if about(*memory).is_some_and(|one| Some(one) != about(old)) => Some(*memory),
            _ => None,
        })?;
        relink(f, site, Link::Vtable { memory: other })
    }),

    // ------------------------------------------------------------ dead blocks
    Fault(Rule::Dead, "this block runs, but is marked", |f, n| {
        let site = start(f, n)?;
        f.filled(site).dead.push(Block(0));
        Some(site.one())
    }),
    Fault(Rule::Dead, "this block runs, but is marked", |f, n| {
        let site = f.end(n, |_, _, end| matches!(end, TerminatorKind::Call { to: Some(_), .. }))?;
        let to = (*call(f, site).2)?;
        f.filled(site).dead.push(to);
        Some(Site { block: to.index(), statement: 0, ..site }.one())
    }),

    // ------------------------------------------------------------ values and storage
    Fault(Rule::Defined, "but not every way here gives it a value", |f, n| {
        let (site, ty) = (start(f, n)?, f.u32_());
        let value = some(f, site, ty);
        set(f, site, ty, Rvalue::Use { value })
    }),
    Fault(Rule::Defined, "but not every way here gives it a value", |f, n| {
        // The result of a function is missing.
        let site = f.end(n, |s, _, end| *end == TerminatorKind::Return && f.size(s.slot(s.body.locals[0].ty)) > 0)?;
        let at = Site { statement: f.bodies[site.body].blocks[site.block].statements.len(), ..site };
        f.insert(at, StatementKind::StorageDead { local: Local(0) });
        Some(Site { statement: at.statement + 1, ..site }.one())
    }),
    Fault(Rule::Defined, "but not every way here gives it a value", |f, n| {
        // The result of a call is used where the call unwinds to.
        let cleanup = |end: &TerminatorKind| match end {
            TerminatorKind::Call { result, unwind: Unwind::Cleanup { to }, .. } if result.projection.is_empty() => {
                Some((result.local, *to))
            }
            _ => None,
        };
        let site = f.end(n, |s, _, end| {
            cleanup(end).is_some_and(|(local, _)| local.0 > s.body.args && s.body.blocks[0].end.kind == *end)
        })?;
        let (local, to) = cleanup(f.end_mut(site))?;
        let ty = f.seen(site.inst).slot(f.bodies[site.body].locals[local.index()].ty);
        if f.size(ty) == 0 {
            return None;
        }
        let there = Site { block: to.index(), statement: 0, ..site };
        let value = Operand::Copy { place: Place { local, projection: Vec::new() } };
        set(f, there, ty, Rvalue::Use { value })
    }),
    Fault(Rule::Defined, "but no way here gives it a value", |f, n| {
        let site = f.end(n, |s, _, end| match end {
            TerminatorKind::Drop { place, .. } => {
                place.projection.is_empty() && f.size(s.place(place)) > 0 && is_certain(s, end)
            }
            _ => false,
        })?;
        let TerminatorKind::Drop { place, .. } = f.end_mut(site).clone() else { return None };
        let ty = f.seen(site.inst).place(&place);
        let new = f.local(site.body, ty);
        let TerminatorKind::Drop { place, .. } = f.end_mut(site) else { return None };
        *place = new;
        Some(site.one())
    }),
    Fault(Rule::Defined, "but not every way here begins its storage", |f, n| {
        let (site, ty) = (start(f, n)?, f.u32_());
        let new = f.local(site.body, ty);
        let id = f.number(ty, 5);
        let value = f.constant_slot(site.body, id);
        f.insert(site, StatementKind::StorageLive { local: new.local });
        f.insert(site, assign(&new, Rvalue::Use { value: Operand::Const { value } }));
        Some(site.one())
    }),
    Fault(Rule::Defined, "but not every way here begins its storage", |f, n| {
        let (site, ty) = (start(f, n)?, f.u32_());
        let new = f.local(site.body, ty);
        let id = f.number(ty, 5);
        let value = f.constant_slot(site.body, id);
        f.insert(site, assign(&new, Rvalue::Use { value: Operand::Const { value } }));
        f.insert(site, StatementKind::StorageDead { local: new.local });
        Some(Site { statement: 1, ..site }.one())
    }),

    // ------------------------------------------------------------ places
    Fault(Rule::Place, "has no layout", |f, n| {
        let (site, unknown) = (anywhere(f, n)?, f.unknown());
        let (from, to) = (f.raw(unknown, false), f.u32_());
        follow(f, site, from, vec![Projection::Deref], to)
    }),
    Fault(Rule::Place, "has no elements", |f, n| {
        let (site, ty, usize_) = (anywhere(f, n)?, f.u32_(), f.usize_());
        let local = f.local(site.body, usize_).local;
        follow(f, site, ty, vec![Projection::Index { local }], ty)
    }),
    Fault(Rule::Place, "has no fields", |f, n| {
        // The layout of a pointer with a length has two parts, but no place leads to one of them.
        let pointer = f.laid(|ty, one| {
            matches!(ty, Type::Ref { .. } | Type::RawPtr { .. }) && matches!(&one.shape, Shape::Struct { fields } if fields.len() == 2)
        })?;
        let Shape::Struct { fields } = &f.layout_of(pointer)?.shape else { return None };
        let (site, ty) = (anywhere(f, n)?, fields[1].ty);
        let slot = f.slot(site.body, ty);
        follow(f, site, pointer, vec![Projection::Field { index: 1, ty: slot }], ty)
    }),
    Fault(Rule::Place, "has no fields", |f, n| {
        // Nobody declares what a closure consists of, so only whoever takes a field of it can notice. The first body does.
        let at = f.layout(n, |_, ty| matches!(ty, Type::Closure { .. }))?;
        let (closure, ty) = (f.layouts[at].ty, f.u32_());
        f.layouts[at].shape = Shape::Primitive;
        let site = (0..).map_while(|n| start(f, n)).min_by_key(|site| (site.body, site.inst))?;
        let slot = f.slot(site.body, ty);
        follow(f, site, closure, vec![Projection::Field { index: 0, ty: slot }], ty)
    }),
    Fault(Rule::Place, "has no variant", |f, n| {
        let (site, of, ty) = (anywhere(f, n)?, enum_(f)?, f.u32_());
        let slot = f.slot(site.body, ty);
        let steps = vec![Projection::Downcast { variant: 9_999 }, Projection::Field { index: 0, ty: slot }];
        follow(f, site, of, steps, ty)
    }),
    Fault(Rule::Place, "but of no variant", |f, n| {
        let (site, of, ty) = (anywhere(f, n)?, enum_(f)?, f.u32_());
        let slot = f.slot(site.body, ty);
        follow(f, site, of, vec![Projection::Field { index: 0, ty: slot }], ty)
    }),
    Fault(Rule::Place, "is no pointer", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        follow(f, site, ty, vec![Projection::Deref], ty)
    }),
    Fault(Rule::Place, ", not TyId", |f, n| {
        let (site, step) = f.steps(n, |_, step, _| matches!(step, Projection::Field { .. }))?;
        let Projection::Field { ty, .. } = f.steps_mut(site)[step] else { return None };
        let old = f.seen(site.inst).slot(ty);
        let other = f.other(old);
        let slot = f.slot(site.body, other);
        let Projection::Field { ty, .. } = &mut f.steps_mut(site)[step] else { return None };
        *ty = slot;
        Some(site.one())
    }),
    Fault(Rule::Place, "fields, but no number", |f, n| {
        let (site, step) = f.steps(n, |_, step, _| matches!(step, Projection::Field { .. }))?;
        let Projection::Field { index, .. } = &mut f.steps_mut(site)[step] else { return None };
        *index = 1_000;
        Some(site.one())
    }),
    Fault(Rule::Place, "is the number of an element", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (array, local) = (f.array(ty, 3), f.local(site.body, ty).local);
        follow(f, site, array, vec![Projection::Index { local }], ty)
    }),
    Fault(Rule::Place, "ConstantIndex", |f, n| {
        // Behind the end, or before the beginning.
        let (site, ty) = (start(f, n)?, f.u32_());
        let array = f.array(ty, 3);
        let (offset, min_length, from_end) = [(3, 3, false), (3, 4, false), (0, 3, true), (4, 3, true)][n % 4];
        follow(f, site, array, vec![Projection::ConstantIndex { offset, min_length, from_end }], ty)
    }),
    Fault(Rule::Place, "Subslice", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (array, part) = (f.array(ty, 3), f.array(ty, 2));
        let slot = f.slot(site.body, part);
        let (from, to, from_end) = [(2, 4, false), (0, 3, false), (1, 0, true), (3, 1, false)][n % 4];
        follow(f, site, array, vec![Projection::Subslice { from, to, from_end, ty: slot }], part)
    }),
    Fault(Rule::Place, "has no variants", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        follow(f, site, ty, vec![Projection::Downcast { variant: 0 }], ty)
    }),
    Fault(Rule::Place, "holds no", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let slot = f.slot(site.body, ty);
        follow(f, site, ty, vec![Projection::UnwrapBinder { ty: slot }], ty)
    }),
    Fault(Rule::Place, "but no field of it", |f, n| {
        let (site, of) = (anywhere(f, n)?, enum_(f)?);
        follow(f, site, of, vec![Projection::Downcast { variant: 0 }], of)
    }),
    Fault(Rule::Place, "nobody knows what", |f, n| {
        // A pointer with a number beside the address that nobody can use.
        let (site, unknown, float) = (anywhere(f, n)?, f.unknown(), f.f64_());
        let pointer = f.raw(unknown, false);
        let layout = f.layouts.iter_mut().find(|one| one.ty == pointer)?;
        let (a, kind) = (Scalar { kind: ScalarKind::Pointer { space: 0 }, valid: None }, ScalarKind::Float { bytes: 8 });
        layout.repr = AbiRepr::Pair { a, b: Scalar { kind, valid: None }, b_offset: 8 };
        layout.size = 16;
        let a = some(f, site, pointer);
        set(f, site, float, Rvalue::Unary { op: Unary::PtrMetadata, a })
    }),

    // ------------------------------------------------------------ constants in code
    Fault(Rule::Constant, "has no type", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let id = f.push_const(None, ConstValue::Bits { bytes: 4, bits: 1 });
        let value = f.constant_slot(site.body, id);
        set(f, site, ty, Rvalue::Use { value: Operand::Const { value } })
    }),
    Fault(Rule::Constant, "is no value of", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let id = f.push_const(Some(ty), ConstValue::Failed);
        let value = f.constant_slot(site.body, id);
        set(f, site, ty, Rvalue::Use { value: Operand::Const { value } })
    }),

    // ------------------------------------------------------------ types
    Fault(Rule::Type, "instead of", |f, n| {
        let (site, one, other) = (anywhere(f, n)?, f.u32_(), f.bool_());
        let value = some(f, site, one);
        set(f, site, other, Rvalue::Use { value })
    }),
    Fault(Rule::Type, "instead of", |f, n| {
        // A value goes to a place of another type, and everything else stays as it was.
        let site = f.value(n, |_, value, _| !matches!(value, Rvalue::Aggregate { .. } | Rvalue::Discriminant { .. }))?;
        let place = f.assignment(site).0.clone();
        let ty = f.seen(site.inst).place(&place);
        let other = f.other(ty);
        let new = f.local(site.body, other);
        let (to, value) = f.assignment(site);
        *to = new;
        *value = Rvalue::Use { value: copy(&place) };
        Some(site.one())
    }),
    Fault(Rule::Type, "has no size", |f, n| {
        let (site, pointer, ty) = (anywhere(f, n)?, string(f)?, f.u32_());
        let mut to = f.local(site.body, pointer);
        to.projection.push(Projection::Deref);
        let value = some(f, site, ty);
        f.insert(site, assign(&to, Rvalue::Use { value }));
        Some(site.one())
    }),
    Fault(Rule::Type, "an array for", |f, n| {
        let (site, ty, usize_) = (anywhere(f, n)?, f.u32_(), f.usize_());
        let value = some(f, site, ty);
        let id = f.number(usize_, 3);
        let count = f.constant_slot(site.body, id);
        set(f, site, ty, Rvalue::Repeat { value, count })
    }),
    Fault(Rule::Type, "elements for", |f, n| {
        // Another number of them, or a number that counts something else.
        let (site, ty, usize_) = (anywhere(f, n)?, f.u32_(), f.usize_());
        let (array, value) = (f.array(ty, 3), some(f, site, ty));
        let id = if n % 2 == 0 { f.number(usize_, 4) } else { f.number(ty, 3) };
        let count = f.constant_slot(site.body, id);
        set(f, site, array, Rvalue::Repeat { value, count })
    }),
    Fault(Rule::Type, "an array for", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let of = f.slot(site.body, ty);
        set(f, site, ty, Rvalue::Aggregate { kind: Aggregate::Array { of }, fields: Vec::new() })
    }),
    Fault(Rule::Type, "elements for", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (of, array, value) = (f.slot(site.body, ty), f.array(ty, 3), some(f, site, ty));
        set(f, site, array, Rvalue::Aggregate { kind: Aggregate::Array { of }, fields: vec![value.clone(), value] })
    }),
    Fault(Rule::Type, "a reference for", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let place = f.local(site.body, ty);
        set(f, site, ty, Rvalue::Ref { kind: Borrow::Shared, place })
    }),
    Fault(Rule::Type, "a reference of another kind", |f, n| {
        let (site, ty, mutable) = (anywhere(f, n)?, f.u32_(), n % 2 == 0);
        let (place, to) = (f.local(site.body, ty), f.reference(ty, mutable));
        set(f, site, to, Rvalue::Ref { kind: if mutable { Borrow::Shared } else { Borrow::Mut }, place })
    }),
    Fault(Rule::Type, "a raw pointer for", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let place = f.local(site.body, ty);
        set(f, site, ty, Rvalue::RawPtr { mutable: true, for_metadata: false, place })
    }),
    Fault(Rule::Type, "a pointer of another kind", |f, n| {
        let (site, ty, mutable) = (anywhere(f, n)?, f.u32_(), n % 2 == 0);
        let (place, to) = (f.local(site.body, ty), f.raw(ty, mutable));
        set(f, site, to, Rvalue::RawPtr { mutable: !mutable, for_metadata: false, place })
    }),
    Fault(Rule::Type, "an address for", |f, n| {
        let site = f.value(n, |_, value, _| matches!(value, Rvalue::ThreadLocal { .. }))?;
        let ty = f.u32_();
        let to = f.local(site.body, ty);
        *f.assignment(site).0 = to;
        Some(site.one())
    }),
    Fault(Rule::Type, "for TyId", |f, n| {
        // What a pointer carries beside the address, as something else.
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let pointer = match n % 3 {
            0 => f.raw(ty, false),
            1 => string(f)?,
            _ => object(f)?,
        };
        let a = some(f, site, pointer);
        set(f, site, ty, Rvalue::Unary { op: Unary::PtrMetadata, a })
    }),
    Fault(Rule::Type, "the number of a variant of", |f, n| {
        let site = f.value(n, |s, value, ty| {
            matches!(value, Rvalue::Discriminant { place } if f.adt_of(s.place(place)).is_some()) && f.size(ty) < 16
        })?;
        let Rvalue::Discriminant { place } = f.assignment(site).1.clone() else { return None };
        let Type::Adt { def, .. } = f.types[f.seen(site.inst).place(&place).index()] else { return None };
        f.adts.iter_mut().find(|one| one.def == def)?.variants[0].discriminant = 1 << 100;
        Some(site.one())
    }),
    Fault(Rule::Type, "is made like a struct", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let kind = Aggregate::Adt { ty: f.slot(site.body, ty), variant: 0, field: None };
        set(f, site, ty, Rvalue::Aggregate { kind, fields: Vec::new() })
    }),
    Fault(Rule::Type, "which is no union", |f, n| {
        let site = f.value(n, |_, value, _| {
            matches!(value, Rvalue::Aggregate { kind: Aggregate::Adt { field: None, .. }, fields } if !fields.is_empty())
        })?;
        let (Aggregate::Adt { field, variant, .. }, fields) = aggregate(f, site) else { return None };
        (*field, *variant) = (Some(0), 0);
        fields.truncate(1);
        Some(site.one())
    }),
    Fault(Rule::Type, "several fields of", |f, n| {
        let site = f.value(n, |_, value, _| {
            matches!(value, Rvalue::Aggregate { kind: Aggregate::Adt { field: Some(_), .. }, .. })
        })?;
        let (Aggregate::Adt { field, .. }, _) = aggregate(f, site) else { return None };
        *field = None;
        Some(site.one())
    }),
    Fault(Rule::Type, "values for", |f, n| {
        let site = f.value(n, |_, value, _| match value {
            Rvalue::Aggregate { kind, fields } => {
                let is_raw = matches!(kind, Aggregate::RawPtr { .. } | Aggregate::Array { .. });
                !is_raw && !fields.is_empty()
            }
            _ => false,
        })?;
        aggregate(f, site).1.pop();
        Some(site.one())
    }),
    Fault(Rule::Type, "other values than the fields of variant", |f, n| {
        // A variant that no value can have, with a field too many.
        let of = f.laid(|_, one| {
            let Variants::One { index } = one.variants else { return false };
            let adt = f.adt_of(one.ty).filter(|adt| adt.kind == AdtKind::Enum);
            adt.is_some_and(|adt| adt.variants.len() == 2 && index < 2)
        })?;
        let Variants::One { index } = f.layout_of(of)?.variants else { return None };
        let count = f.adt_of(of)?.variants[1 - index as usize].fields.len();
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (value, slot) = (some(f, site, ty), f.slot(site.body, of));
        let kind = Aggregate::Adt { ty: slot, variant: 1 - index, field: None };
        set(f, site, of, Rvalue::Aggregate { kind, fields: vec![value; count + 1] })
    }),
    Fault(Rule::Type, "a tuple for", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        set(f, site, ty, Rvalue::Aggregate { kind: Aggregate::Tuple, fields: Vec::new() })
    }),
    Fault(Rule::Type, "a raw pointer for", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let kind = Aggregate::RawPtr { to: f.slot(site.body, ty), mutable: false };
        set(f, site, ty, Rvalue::Aggregate { kind, fields: Vec::new() })
    }),
    Fault(Rule::Type, "values for", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (pointer, kind) = (f.raw(ty, false), Aggregate::RawPtr { to: f.slot(site.body, ty), mutable: false });
        let value = some(f, site, pointer);
        set(f, site, pointer, Rvalue::Aggregate { kind, fields: vec![value] })
    }),
    Fault(Rule::Type, "beside the address in", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (pointer, kind) = (f.raw(ty, false), Aggregate::RawPtr { to: f.slot(site.body, ty), mutable: false });
        let (value, beside) = (some(f, site, pointer), some(f, site, ty));
        set(f, site, pointer, Rvalue::Aggregate { kind, fields: vec![value, beside] })
    }),
    Fault(Rule::Type, "for TyId", |f, n| {
        // The result of an operation, as something else.
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let op = [
            Binary::Add, Binary::Eq, Binary::Cmp, Binary::AddWithOverflow, Binary::Shl, Binary::Lt, Binary::BitXor,
        ][n % 7];
        let (a, b) = (some(f, site, ty), some(f, site, ty));
        let to = f.f64_();
        set(f, site, to, Rvalue::Binary { op, a, b })
    }),

    // ------------------------------------------------------------ operations
    Fault(Rule::Operation, "has no variants", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let place = f.local(site.body, ty);
        f.insert(site, StatementKind::SetDiscriminant { place, variant: 0 });
        Some(site.one())
    }),
    Fault(Rule::Operation, "is assumed", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let value = some(f, site, ty);
        f.insert(site, StatementKind::Assume { value });
        Some(site.one())
    }),
    Fault(Rule::Operation, "has no size", |f, n| {
        let (site, ty, usize_) = (anywhere(f, n)?, string(f)?, f.usize_());
        let (from, count) = (some(f, site, ty), some(f, site, usize_));
        f.insert(site, StatementKind::CopyNonOverlapping { from: from.clone(), to: from, count });
        Some(site.one())
    }),
    Fault(Rule::Operation, "is a number of elements", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let pointer = f.raw(ty, true);
        let (from, count) = (some(f, site, pointer), some(f, site, ty));
        f.insert(site, StatementKind::CopyNonOverlapping { from: from.clone(), to: from, count });
        Some(site.one())
    }),
    Fault(Rule::Operation, "is no pointer", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let one = some(f, site, ty);
        f.insert(site, StatementKind::CopyNonOverlapping { from: one.clone(), to: one.clone(), count: one });
        Some(site.one())
    }),
    Fault(Rule::Operation, "of TyId", |f, n| {
        let (site, float, int) = (anywhere(f, n)?, f.f64_(), f.u32_());
        let (op, ty) = [(Unary::Not, float), (Unary::Neg, int)][n % 2];
        let a = some(f, site, ty);
        set(f, site, ty, Rvalue::Unary { op, a })
    }),
    Fault(Rule::Operation, "of TyId", |f, n| {
        // Each operation on something that it is not for.
        use Binary::*;
        let (site, bool_, float, int) = (anywhere(f, n)?, f.bool_(), f.f64_(), f.u32_());
        let thin = f.reference(int, false);
        let (op, ty) = [
            (Add, bool_), (BitAnd, float), (Shl, float), (Cmp, float), (Lt, thin), (AddWithOverflow, float),
            (SubUnchecked, bool_), (Offset, thin), (Rem, thin), (Eq, thin),
        ][n % 10];
        let (a, b) = (some(f, site, ty), some(f, site, ty));
        set(f, site, ty, Rvalue::Binary { op, a, b })
    }),
    Fault(Rule::Operation, "and TyId", |f, n| {
        // Two numbers that are not of the same type.
        let (site, one, other) = (anywhere(f, n)?, f.u32_(), f.usize_());
        let op = [Binary::Add, Binary::Eq, Binary::BitOr, Binary::Cmp, Binary::MulWithOverflow][n % 5];
        let (a, b) = (some(f, site, one), some(f, site, other));
        set(f, site, one, Rvalue::Binary { op, a, b })
    }),
    Fault(Rule::Operation, "from TyId", |f, n| {
        // Each conversion from or to something that it is not for.
        let (site, int, float, bool_) = (anywhere(f, n)?, f.u32_(), f.f64_(), f.bool_());
        let (thin, function, wide) = (f.raw(int, false), function_pointer(f), string(f)?);
        let (kind, from, to) = [
            (Cast::IntToInt, float, int),
            (Cast::IntToInt, int, bool_),
            (Cast::IntToFloat, float, float),
            (Cast::FloatToInt, int, int),
            (Cast::FloatToFloat, int, float),
            (Cast::ExposeProvenance, int, int),
            (Cast::WithExposedProvenance, int, int),
            (Cast::PtrToPtr, int, thin),
            (Cast::FnPtrToPtr, thin, thin),
            (Cast::UnsafeFnPointer, thin, function),
            (Cast::BoxDerefTransmute, int, float),
            (Cast::Subtype, int, float),
            (Cast::PtrToPtr, wide, thin),
        ][n % 13];
        cast(f, site, kind, from, to, None)
    }),
    Fault(Rule::Operation, "the number of a variant as", |f, n| {
        let (site, of, float) = (anywhere(f, n)?, enum_(f)?, f.f64_());
        let place = f.local(site.body, of);
        set(f, site, float, Rvalue::Discriminant { place })
    }),
    Fault(Rule::Operation, "is no binder", |f, n| {
        let (site, ty) = (anywhere(f, n)?, f.u32_());
        let (value, slot) = (some(f, site, ty), f.slot(site.body, ty));
        set(f, site, ty, Rvalue::WrapBinder { value, ty: slot })
    }),
    Fault(Rule::Operation, "from another one", |f, n| {
        let (site, ty, other) = (anywhere(f, n)?, f.u32_(), f.usize_());
        let (place, slot) = (f.local(site.body, other), f.slot(site.body, ty));
        set(f, site, ty, Rvalue::Reborrow { ty: slot, mutable: false, place })
    }),
    Fault(Rule::Operation, "is asserted", |f, n| {
        let (site, ty) = (f.end(n, |_, _, end| matches!(end, TerminatorKind::Assert { .. }))?, f.u32_());
        let other = some(f, site, ty);
        let TerminatorKind::Assert { cond, .. } = f.end_mut(site) else { return None };
        *cond = other;
        Some(site.one())
    }),
    Fault(Rule::Operation, "for TyId", |f, n| {
        // `*const` made of `*mut`.
        let (site, ty, usize_) = (anywhere(f, n)?, f.u32_(), f.usize_());
        let (from, to, kind) =
            (f.raw(ty, true), f.raw(ty, false), Aggregate::RawPtr { to: f.slot(site.body, ty), mutable: false });
        let (value, beside) = (some(f, site, from), some(f, site, usize_));
        set(f, site, to, Rvalue::Aggregate { kind, fields: vec![value, beside] })
    }),

    // ------------------------------------------------------------ calls
    Fault(Rule::Call, "the last argument is not the place of the call", |f, n| {
        let is_one = |s: Seen, end: &TerminatorKind| {
            is_outside(s, end) && !s.file.instances[callee(s, end).unwrap()].track_caller
        };
        let site = f.end(n, |s, _, end| is_one(s, end))?;
        let at = callee(f.seen(site.inst), f.end_of(site))?;
        f.instances[at].track_caller = true;
        Some(site.one())
    }),
    Fault(Rule::Call, "the callee asks where it is called, but nobody says it", |f, n| {
        let place = |s: Seen, block: &BlockData| {
            callee(s, &block.end.kind).filter(|at| s.file.instances[*at].track_caller)?;
            let TerminatorKind::Call { fn_span, .. } = &block.end.kind else { return None };
            s.body.caller(s.instance.track_caller, *fn_span, block.end.scope)
        };
        let site = f.end(n, |s, block, _| place(s, block).is_some())?;
        let span = place(f.seen(site.inst), &f.bodies[site.body].blocks[site.block])?;
        f.callers.retain(|one| one.span != span);
        Some(site.one())
    }),
    Fault(Rule::Call, "a function that drops nothing", |f, n| {
        let at = dropped(f, n)?;
        let abi = f.own_abi(at.1);
        (abi.args, abi.fixed) = (Vec::new(), 0);
        Some(at.0.one())
    }),
    Fault(Rule::Call, "for a function that drops", |f, n| {
        let at = dropped(f, n)?;
        let other = direct(f.u32_());
        f.own_abi(at.1).args[0] = other;
        Some(at.0.one())
    }),
    Fault(Rule::Call, "a function that drops several values", |f, n| {
        let at = dropped(f, n)?;
        let other = direct(f.u32_());
        f.own_abi(at.1).args.push(other);
        Some(at.0.one())
    }),
    Fault(Rule::Call, "a convention that is not the one of the function", |f, n| {
        let variadic = |s: Seen, end: &TerminatorKind| match s.link(link_of(end)?) {
            Link::Variadic { inst, abi } => Some((*inst, *abi)),
            _ => None,
        };
        let site = f.end(n, |s, _, end| variadic(s, end).is_some())?;
        let (inst, abi) = variadic(f.seen(site.inst), f.end_of(site))?;
        let other = direct(f.usize_());
        let mut new = f.abis[abi.index()].clone();
        new.ret = other;
        f.abis.push(new);
        relink_end(f, site, Link::Variadic { inst, abi: AbiId(f.abis.len() as u32 - 1) })
    }),
    Fault(Rule::Call, "a convention for other arguments or for another result", |f, n| {
        let indirect = |s: Seen, end: &TerminatorKind| match s.link(link_of(end)?) {
            Link::Indirect { abi } => Some(*abi),
            _ => None,
        };
        let site = f.end(n, |s, _, end| indirect(s, end).is_some())?;
        let abi = indirect(f.seen(site.inst), f.end_of(site))?;
        let other = direct(f.f64_());
        let mut new = f.abis[abi.index()].clone();
        if n % 2 == 0 { new.args.push(other) } else { new.ret = other }
        f.abis.push(new);
        relink_end(f, site, Link::Indirect { abi: AbiId(f.abis.len() as u32 - 1) })
    }),
    Fault(Rule::Call, "a convention for other arguments or for another result", |f, n| {
        let site = f.value(n, |_, value, _| is_reify(value))?;
        let Rvalue::Cast { link: Some(link), .. } = f.assignment(site).1.clone() else { return None };
        let Link::Code { inst } = *f.seen(site.inst).link(link) else { return None };
        let at = f.instances[inst.index()].clone();
        f.instances.push(Instance { here: false, filled: None, ..at });
        let (new, other) = (f.instances.len() - 1, direct(f.f64_()));
        f.own_abi(new).ret = other;
        relink(f, site, Link::Code { inst: InstId(new as u32) })
    }),
    Fault(Rule::Call, "travel", |f, n| {
        // One argument too few, or too many.
        let site = f.end(n, |s, _, end| {
            let TerminatorKind::Call { args, .. } = end else { return false };
            let last = args.last().and_then(|arg| s.operand(arg));
            callee(s, end).is_some() && last.is_some_and(|last| !matches!(s.ty(last), Type::Tuple { .. }))
        })?;
        let args = call(f, site).0;
        if n % 2 == 0 { args.truncate(args.len() - 1) } else { args.push(args[0].clone()) }
        Some(site.one())
    }),
    Fault(Rule::Call, "a convention for methods of objects", |f, n| {
        let site = f.end(n, |s, _, end| {
            is_outside(s, end) && callee(s, end).is_some_and(|at| {
                let one = &s.file.instances[at];
                !one.track_caller && !s.file.abis[one.abi.unwrap().index()].args.is_empty()
            })
        })?;
        let at = callee(f.seen(site.inst), f.end_of(site))?;
        let other = direct(object(f)?);
        f.own_abi(at).args[0] = other;
        Some(site.one())
    }),
    Fault(Rule::Call, "a method of an object without a list of functions", |f, n| {
        let (site, ty) = (f.end(n, |s, _, end| is_virtual(s, end))?, f.u32_());
        let other = some(f, site, ty);
        *call(f, site).0.first_mut()? = other;
        Some(site.one())
    }),
    Fault(Rule::Call, "where TyId", |f, n| {
        let site = f.end(n, |s, _, end| {
            let TerminatorKind::Call { args, .. } = end else { return false };
            callee(s, end).is_some() && !is_virtual(s, end) && !args.is_empty()
        })?;
        let first = call(f, site).0[0].clone();
        let old = f.seen(site.inst).operand(&first)?;
        let ty = f.other(old);
        let other = some(f, site, ty);
        call(f, site).0[0] = other;
        Some(site.one())
    }),
    Fault(Rule::Call, "goes to", |f, n| {
        let site = f.end(n, |s, _, end| {
            callee(s, end).is_some() && matches!(end, TerminatorKind::Call { to: Some(_), .. })
        })?;
        let result = call(f, site).1.clone();
        let old = f.seen(site.inst).place(&result);
        let ty = f.other(old);
        let other = f.local(site.body, ty);
        *call(f, site).1 = other;
        Some(site.one())
    }),
    Fault(Rule::Call, "arguments for an intrinsic that takes", |f, n| {
        let site = f.end(n, |s, _, end| intrinsic(s, end).is_some())?;
        let args = call(f, site).0;
        if n % 2 == 0 {
            args.pop()?;
        } else {
            args.push(args.first()?.clone());
        }
        Some(site.one())
    }),
    Fault(Rule::Call, "where an intrinsic takes", |f, n| {
        let site = f.end(n, |s, _, end| {
            intrinsic(s, end).is_some() && matches!(end, TerminatorKind::Call { args, .. } if !args.is_empty())
        })?;
        let last = call(f, site).0.last()?.clone();
        let old = f.seen(site.inst).operand(&last)?;
        let ty = f.other(old);
        let other = some(f, site, ty);
        *call(f, site).0.last_mut()? = other;
        Some(site.one())
    }),
    Fault(Rule::Call, "goes to", |f, n| {
        let site = f.end(n, |s, _, end| {
            intrinsic(s, end).is_some() && matches!(end, TerminatorKind::Call { to: Some(_), .. })
        })?;
        let result = call(f, site).1.clone();
        let old = f.seen(site.inst).place(&result);
        let ty = f.other(old);
        let other = f.local(site.body, ty);
        *call(f, site).1 = other;
        Some(site.one())
    }),
    Fault(Rule::Call, "nothing comes after a call that can return", |f, n| {
        let site = f.end(n, |s, _, end| {
            let can_end = |at: usize| s.file.instances[at].objection.is_some();
            intrinsic(s, end).is_some_and(|at| !can_end(at)) && matches!(end, TerminatorKind::Call { to: Some(_), .. })
        })?;
        *call(f, site).2 = None;
        Some(site.one())
    }),
    Fault(Rule::Call, "nothing comes after a call that can return", |f, n| {
        let site = f.end(n, |s, _, end| {
            callee(s, end).is_some() && matches!(end, TerminatorKind::Call { to: Some(_), .. })
        })?;
        *call(f, site).2 = None;
        Some(site.one())
    }),

    // ------------------------------------------------------------ switches
    Fault(Rule::Switch, "targets for", |f, n| {
        let site = f.end(n, |_, _, end| is_switch(end))?;
        switch(f, site).2.pop();
        Some(site.all())
    }),
    Fault(Rule::Switch, "two targets for the same value", |f, n| {
        let site = f.end(n, |_, _, end| is_switch(end))?;
        let (_, values, targets) = switch(f, site);
        values.push(values[0]);
        targets.push(targets[0]);
        Some(site.all())
    }),
    Fault(Rule::Switch, "a switch on", |f, n| {
        let (site, ty) = (f.end(n, |_, _, end| is_switch(end))?, f.f64_());
        let other = some(f, site, ty);
        *switch(f, site).0 = other;
        Some(site.one())
    }),
    Fault(Rule::Switch, "cannot have", |f, n| {
        let site = f.end(n, |s, _, end| match end {
            TerminatorKind::Switch { on, .. } => {
                is_switch(end) && s.operand(on).is_some_and(|ty| f.size(ty) < 16)
            }
            _ => false,
        })?;
        switch(f, site).1[0] = u128::MAX;
        Some(site.one())
    }),

    // ------------------------------------------------------------ assembly
    Fault(Rule::Assembly, "options", |f, n| {
        let site = f.end(n, |_, _, end| is_assembly(end))?;
        let TerminatorKind::Asm { options, .. } = f.end_mut(site) else { return None };
        *options |= 1 << 9;
        Some(site.all())
    }),
    Fault(Rule::Assembly, "operand 99 of", |f, n| {
        let site = f.end(n, |_, _, end| is_assembly(end))?;
        let TerminatorKind::Asm { template, .. } = f.end_mut(site) else { return None };
        template.push(AsmPiece::Operand { index: 99, modifier: None });
        Some(site.all())
    }),
    Fault(Rule::Assembly, "label 99 of", |f, n| {
        let site = f.end(n, |_, _, end| is_assembly(end))?;
        operands(f, site).push(AsmOperand::Label { target: 99 });
        Some(site.all())
    }),
    Fault(Rule::Assembly, "in one register", |f, n| {
        let (site, ty) = (f.end(n, |_, _, end| is_assembly(end))?, f.large());
        let (value, reg) = (f.local(site.body, ty), AsmReg::Class { name: StrId(0) });
        let other = match n % 3 {
            0 => AsmOperand::In { reg, value: copy(&value) },
            1 => AsmOperand::Out { reg, late: false, place: Some(value) },
            _ => AsmOperand::InOut { reg, late: false, value: copy(&value), place: None },
        };
        operands(f, site).push(other);
        Some(site.one())
    }),
    Fault(Rule::Assembly, "is no static", |f, n| {
        let site = f.end(n, |_, _, end| is_assembly(end))?;
        let def = f.no_static();
        operands(f, site).push(AsmOperand::Static { def });
        Some(site.one())
    }),
];

/// A drop that leads to a function whose own body comes later, so that only the drop is wrong if the convention is. Returns
/// the function too.
fn dropped(f: &Records, n: usize) -> Option<(Site, usize)> {
    let glue = |s: Seen, end: &TerminatorKind| match s.link(link_of(end).filter(|_| is_drop(end))?) {
        Link::Code { inst } => {
            let one = &s.file.instances[inst.index()];
            let is_later = one.filled.as_ref().is_none_or(|one| one.body > s.filled.body);
            (is_later && !one.track_caller && !matches!(one.code, Code::Virtual { .. })).then_some(inst.index())
        }
        _ => None,
    };
    let site = f.end(n, |s, _, end| glue(s, end).is_some())?;
    Some((site, glue(f.seen(site.inst), f.end_of(site))?))
}
