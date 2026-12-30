//! Prints bodies and instances in a form close to rustc's own MIR dumps.

use std::fmt::Write;

use crate::file::Export;
use crate::record::*;
use crate::wire::*;

type Text = Result<String, Fault>;

/// Prints one body: with the parameters it was written with, or filled in for one instance.
pub struct Printer<'a> {
    export: Export<'a>,
    body: Body,
    filled: Option<Filled>,
}

impl<'a> Printer<'a> {
    pub fn generic(export: Export<'a>, body: BodyId) -> Result<Self, Fault> {
        Ok(Printer { export, body: export.table::<Body>().get(body.0)?, filled: None })
    }

    /// `None` if this crate has no code for the instance.
    pub fn instance(export: Export<'a>, inst: InstId) -> Result<Option<Self>, Fault> {
        let Some(filled) = export.table::<Instance>().get(inst.0)?.filled else { return Ok(None) };
        let body = export.table::<Body>().get(filled.body.0)?;
        Ok(Some(Printer { export, body, filled: Some(filled) }))
    }

    pub fn print(&self) -> Text {
        let (x, body) = (&self.export, &self.body);
        let mut out = String::new();
        let promoted = body.promoted.map_or(String::new(), |n| format!("::promoted[{n}]"));
        let _ = writeln!(out, "fn {}{promoted} // {:?}, {}", code(x, &body.code)?, body.phase, span(x, body.span)?);
        for (number, local) in body.locals.iter().enumerate() {
            let role = match number as u32 {
                0 => " // result",
                n if n <= body.args => " // argument",
                _ => "",
            };
            let mutable = if local.mutable { "mut " } else { "" };
            let _ = writeln!(out, "    let {mutable}_{number}: {};{role}", self.ty(local.ty)?);
        }
        for variable in &body.variables {
            let value = match &variable.value {
                VariableValue::Place { place } => self.place(place)?,
                VariableValue::Const { value } => format!("const {}", self.constant(*value)?),
            };
            let name = x.str(variable.name)?;
            let name = match &variable.part {
                Some(part) => self.projected(format!("({name}: {})", self.ty(part.of)?), &part.projection)?,
                None => name.into(),
            };
            let _ = writeln!(out, "    debug {name} => {value};");
        }
        for (number, block) in body.blocks.iter().enumerate() {
            let cleanup = if block.cleanup { " (cleanup)" } else { "" };
            let dead = self.filled.as_ref().is_some_and(|f| f.dead.contains(&Block(number as u32)));
            let _ = writeln!(out, "  bb{number}{cleanup}:{}", if dead { " // never reached" } else { "" });
            for statement in &block.statements {
                let _ = writeln!(out, "    {};", self.statement(&statement.kind)?);
            }
            let _ = writeln!(out, "    {};", self.terminator(&block.end.kind)?);
        }
        Ok(out)
    }

    fn out_of_range(what: &'static str, id: u32, limit: usize) -> Fault {
        Fault::Range { what, id, limit: limit as u32 }
    }

    fn ty(&self, slot: TySlot) -> Text {
        let list = self.filled.as_ref().map_or(&self.body.types, |filled| &filled.types);
        ty(&self.export, *list.get(slot.index()).ok_or(Self::out_of_range("type slot", slot.0, list.len()))?)
    }

    fn constant(&self, slot: ConstSlot) -> Text {
        let list = self.filled.as_ref().map_or(&self.body.consts, |filled| &filled.consts);
        constant(&self.export, *list.get(slot.index()).ok_or(Self::out_of_range("const slot", slot.0, list.len()))?)
    }

    /// Where a link leads, if this is an instance.
    fn link(&self, slot: LinkSlot) -> Text {
        let Some(filled) = &self.filled else { return Ok(String::new()) };
        let x = &self.export;
        let link = filled.links.get(slot.index());
        Ok(match link.ok_or(Self::out_of_range("link slot", slot.0, filled.links.len()))? {
            Link::Dead => " // never resolved".into(),
            Link::Code { inst } => format!(" // {}", instance(x, *inst)?),
            Link::Variadic { inst, .. } => format!(" // variadic {}", instance(x, *inst)?),
            Link::Indirect { .. } => " // through a pointer".into(),
            Link::NoDrop => " // nothing to drop".into(),
            Link::Vtable { memory } => format!(" // vtable alloc{}", memory.0),
            Link::Length { len } => format!(" // length {len}"),
            Link::SameVtable => " // same vtable".into(),
            Link::SuperVtable { entry } => format!(" // vtable from entry {entry}"),
            Link::Static { def } => format!(" // {}", path(x, *def)?),
            Link::Name { symbol } => format!(" // {}", x.str(*symbol)?),
        })
    }

    fn place(&self, place: &Place) -> Text {
        self.projected(format!("_{}", place.local.0), &place.projection)
    }

    fn projected(&self, mut out: String, projection: &[Projection]) -> Text {
        for step in projection {
            out = match step {
                Projection::Deref => format!("(*{out})"),
                Projection::Field { index, ty } => format!("({out}.{index}: {})", self.ty(*ty)?),
                Projection::Index { local } => format!("{out}[_{}]", local.0),
                Projection::ConstantIndex { offset, min_length, from_end } => {
                    format!("{out}[{}{offset} of {min_length}]", if *from_end { "-" } else { "" })
                }
                Projection::Subslice { from, to, from_end: false, .. } => format!("{out}[{from}..{to}]"),
                Projection::Subslice { from, to: 0, from_end: true, .. } => format!("{out}[{from}:]"),
                Projection::Subslice { from: 0, to, from_end: true, .. } => format!("{out}[:-{to}]"),
                Projection::Subslice { from, to, from_end: true, .. } => format!("{out}[{from}:-{to}]"),
                Projection::Downcast { variant } => format!("({out} as variant#{variant})"),
                Projection::OpaqueCast { ty } => format!("({out} as {})", self.ty(*ty)?),
                Projection::UnwrapBinder { ty } => format!("unwrap_binder!({out}; {})", self.ty(*ty)?),
                Projection::PhantomDeref => format!("reborrow!({out})"),
                Projection::MaybeDangling => format!("maybe_dangling!({out})"),
                Projection::View { fields } => format!("view!({out}.{{ {fields:?} }}"),
            };
        }
        Ok(out)
    }

    fn operand(&self, operand: &Operand) -> Text {
        Ok(match operand {
            Operand::Copy { place } => format!("copy {}", self.place(place)?),
            Operand::Move { place } => format!("move {}", self.place(place)?),
            Operand::Const { value } => format!("const {}", self.constant(*value)?),
            Operand::Check { which: RuntimeCheck::UndefinedBehaviour } => "UbChecks".into(),
            Operand::Check { which: RuntimeCheck::Contracts } => "ContractChecks".into(),
            Operand::Check { which: RuntimeCheck::Overflow } => "OverflowChecks".into(),
        })
    }

    fn operands(&self, operands: &[Operand]) -> Text {
        Ok(operands.iter().map(|operand| self.operand(operand)).collect::<Result<Vec<_>, _>>()?.join(", "))
    }

    fn statement(&self, statement: &StatementKind) -> Text {
        Ok(match statement {
            StatementKind::Assign { to, value } => format!("{} = {}", self.place(to)?, self.rvalue(value)?),
            StatementKind::FakeRead { cause, place } => {
                let cause = match cause {
                    FakeRead::MatchGuard => "ForMatchGuard",
                    FakeRead::MatchedPlace => "ForMatchedPlace",
                    FakeRead::GuardBinding => "ForGuardBinding",
                    FakeRead::Let => "ForLet",
                    FakeRead::Index => "ForIndex",
                };
                format!("FakeRead({cause}, {})", self.place(place)?)
            }
            StatementKind::SetDiscriminant { place, variant } => {
                format!("discriminant({}) = {variant}", self.place(place)?)
            }
            StatementKind::StorageLive { local } => format!("StorageLive(_{})", local.0),
            StatementKind::StorageDead { local } => format!("StorageDead(_{})", local.0),
            StatementKind::StorageAlloc { local } => format!("StorageAlloc(_{})", local.0),
            StatementKind::Mention { place } => format!("PlaceMention({})", self.place(place)?),
            StatementKind::Ascribe { place } => format!("AscribeUserType({})", self.place(place)?),
            StatementKind::Coverage => "Coverage".into(),
            StatementKind::Assume { value } => format!("assume({})", self.operand(value)?),
            StatementKind::CopyNonOverlapping { from, to, count } => format!(
                "copy_nonoverlapping(dst = {}, src = {}, count = {})",
                self.operand(to)?,
                self.operand(from)?,
                self.operand(count)?
            ),
            StatementKind::ConstEvalCounter => "ConstEvalCounter".into(),
            StatementKind::Nop => "nop".into(),
            StatementKind::DropHint { place } => format!("BackwardIncompatibleDropHint({})", self.place(place)?),
        })
    }

    fn rvalue(&self, value: &Rvalue) -> Text {
        Ok(match value {
            Rvalue::Use { value } => self.operand(value)?,
            Rvalue::UseWithoutRetag { value } => format!("no_retag {}", self.operand(value)?),
            Rvalue::Repeat { value, count } => format!("[{}; {}]", self.operand(value)?, self.constant(*count)?),
            Rvalue::Ref { kind, place } => {
                let kind = match kind {
                    Borrow::Shared => "",
                    Borrow::FakeShallow => "fake shallow ",
                    Borrow::FakeDeep => "fake ",
                    Borrow::Mut => "mut ",
                    Borrow::TwoPhase => "mut /*two-phase*/ ",
                    Borrow::ClosureCapture => "mut /*unique*/ ",
                };
                format!("&{kind}{}", self.place(place)?)
            }
            Rvalue::ThreadLocal { def, link } => {
                format!("&/*tls*/ {}{}", path(&self.export, *def)?, self.link(*link)?)
            }
            Rvalue::RawPtr { mutable, place, .. } => {
                format!("&raw {} {}", if *mutable { "mut" } else { "const" }, self.place(place)?)
            }
            Rvalue::Cast { kind, value, to, link } => {
                let kind = match kind {
                    Cast::ExposeProvenance => "PointerExposeProvenance",
                    Cast::WithExposedProvenance => "PointerWithExposedProvenance",
                    Cast::ReifyFnPointer => "PointerCoercion(ReifyFnPointer)",
                    Cast::UnsafeFnPointer => "PointerCoercion(UnsafeFnPointer)",
                    Cast::ClosureFnPointer => "PointerCoercion(ClosureFnPointer)",
                    Cast::MutToConstPointer => "PointerCoercion(MutToConstPointer)",
                    Cast::ArrayToPointer => "PointerCoercion(ArrayToPointer)",
                    Cast::Unsize => "PointerCoercion(Unsize)",
                    other => &format!("{other:?}"),
                };
                let link = link.map_or(Ok(String::new()), |link| self.link(link))?;
                format!("{} as {} ({kind}){link}", self.operand(value)?, self.ty(*to)?)
            }
            Rvalue::Binary { op, a, b } => format!("{op:?}({}, {})", self.operand(a)?, self.operand(b)?),
            Rvalue::Unary { op, a } => format!("{op:?}({})", self.operand(a)?),
            Rvalue::Discriminant { place } => format!("discriminant({})", self.place(place)?),
            Rvalue::Aggregate { kind, fields } => {
                let fields = self.operands(fields)?;
                match kind {
                    Aggregate::Array { .. } => format!("[{fields}]"),
                    Aggregate::Tuple => format!("({fields})"),
                    Aggregate::Adt { ty, variant, field } => {
                        let field = field.map_or(String::new(), |field| format!(" field#{field}"));
                        format!("{} variant#{variant}{field} {{ {fields} }}", self.ty(*ty)?)
                    }
                    Aggregate::Closure { ty } | Aggregate::Coroutine { ty } | Aggregate::CoroutineClosure { ty } => {
                        format!("{} {{ {fields} }}", self.ty(*ty)?)
                    }
                    Aggregate::RawPtr { to, mutable } => {
                        format!("*{} {} from ({fields})", if *mutable { "mut" } else { "const" }, self.ty(*to)?)
                    }
                }
            }
            Rvalue::CopyForDeref { place } => format!("deref_copy {}", self.place(place)?),
            Rvalue::WrapBinder { value, ty } => format!("wrap_binder!({}; {})", self.operand(value)?, self.ty(*ty)?),
            Rvalue::Reborrow { ty, mutable, place } => {
                let kind = if *mutable { "reborrow" } else { "coerce shared" };
                format!("{}({kind} {})", self.ty(*ty)?, self.place(place)?)
            }
        })
    }

    /// The arrow, the blocks that may follow and what unwinding does, then where the links lead.
    fn edges(&self, named: &[(&str, Option<Block>)], unwind: Option<Unwind>, links: &[LinkSlot]) -> Text {
        let mut edges = Vec::new();
        for (name, to) in named {
            edges.extend(to.map(|to| (format!("{name}: bb{}", to.0), to)));
        }
        let mut other = "";
        let mut links = links.to_vec();
        match unwind {
            None => {}
            Some(Unwind::Cleanup { to }) => edges.push((format!("unwind: bb{}", to.0), to)),
            Some(Unwind::Continue) => other = "unwind continue",
            Some(Unwind::Unreachable) => other = "unwind unreachable",
            Some(Unwind::Terminate { reason, link }) => {
                other = match reason {
                    Terminate::Abi => "unwind terminate(abi)",
                    Terminate::InCleanup => "unwind terminate(cleanup)",
                };
                links.push(link);
            }
        }
        let mut out = match (&edges[..], other) {
            ([], "") => String::new(),
            ([], other) => format!(" -> {other}"),
            ([(_, to)], "") => format!(" -> bb{}", to.0),
            (edges, other) => {
                let list = edges.iter().map(|(text, _)| text.as_str()).chain((!other.is_empty()).then_some(other));
                format!(" -> [{}]", list.collect::<Vec<_>>().join(", "))
            }
        };
        for link in links {
            out += &self.link(link)?;
        }
        Ok(out)
    }

    fn terminator(&self, terminator: &TerminatorKind) -> Text {
        Ok(match terminator {
            TerminatorKind::Goto { to, .. } => format!("goto -> bb{}", to.0),
            TerminatorKind::Switch { on, values, targets } => {
                let names: Vec<_> = values.iter().map(|v| v.to_string()).chain(["otherwise".into()]).collect();
                let named: Vec<_> = names.iter().map(String::as_str).zip(targets.iter().copied().map(Some)).collect();
                format!("switchInt({}){}", self.operand(on)?, self.edges(&named, None, &[])?)
            }
            TerminatorKind::UnwindResume => "resume".into(),
            TerminatorKind::UnwindTerminate { reason, link } => {
                let reason = match reason {
                    Terminate::Abi => "abi",
                    Terminate::InCleanup => "cleanup",
                };
                format!("terminate({reason}){}", self.link(*link)?)
            }
            TerminatorKind::Return => "return".into(),
            TerminatorKind::Unreachable => "unreachable".into(),
            TerminatorKind::Drop { place, to, unwind, coroutine_drop, link, .. } => {
                let after = Some(*unwind).filter(|unwind| !matches!(unwind, Unwind::Cleanup { .. }));
                let cleanup = match unwind {
                    Unwind::Cleanup { to } => Some(*to),
                    _ => None,
                };
                let named = [("return", Some(*to)), ("unwind", cleanup), ("drop", *coroutine_drop)];
                format!("drop({}){}", self.place(place)?, self.edges(&named, after, &[*link])?)
            }
            TerminatorKind::Call { func, args, result, to, unwind, link, .. } => format!(
                "{} = {}({}){}",
                self.place(result)?,
                self.operand(func)?,
                self.operands(args)?,
                self.edges(&[("return", *to)], Some(*unwind), &[*link])?
            ),
            TerminatorKind::TailCall { func, args, link, .. } => {
                format!("tailcall {}({}){}", self.operand(func)?, self.operands(args)?, self.link(*link)?)
            }
            TerminatorKind::Assert { cond, expected, why, to, unwind, link } => format!(
                "assert({}{}, {}){}",
                if *expected { "" } else { "!" },
                self.operand(cond)?,
                self.assertion(why)?,
                self.edges(&[("success", Some(*to))], Some(*unwind), &[*link])?
            ),
            TerminatorKind::Yield { value, resume, argument, drop } => format!(
                "{} = yield({}){}",
                self.place(argument)?,
                self.operand(value)?,
                self.edges(&[("resume", Some(*resume)), ("drop", *drop)], None, &[])?
            ),
            TerminatorKind::CoroutineDrop => "coroutine_drop".into(),
            TerminatorKind::FalseEdge { real, imaginary } => {
                format!(
                    "falseEdge{}",
                    self.edges(&[("real", Some(*real)), ("imaginary", Some(*imaginary))], None, &[])?
                )
            }
            TerminatorKind::FalseUnwind { real, unwind } => {
                format!("falseUnwind{}", self.edges(&[("real", Some(*real))], Some(*unwind), &[])?)
            }
            TerminatorKind::Asm { naked, template, operands, options, targets, unwind } => {
                let mut text = String::new();
                for piece in template {
                    match piece {
                        AsmPiece::Text { text: piece } => text.push_str(self.export.str(*piece)?),
                        AsmPiece::Operand { index, .. } => {
                            let _ = write!(text, "{{{index}}}");
                        }
                    }
                }
                let mut out = format!("asm!({text:?}");
                let mut links = Vec::new();
                for operand in operands {
                    out += ", ";
                    out += &self.asm_operand(operand, &mut links)?;
                }
                const NORETURN: u32 = 1 << 4;
                let returns = !naked && options & NORETURN == 0;
                let named: Vec<_> = (0..)
                    .zip(targets)
                    .map(|(number, to)| (if number == 0 && returns { "return" } else { "label" }, Some(*to)))
                    .collect();
                format!("{out}, options({options:#x})){}", self.edges(&named, Some(*unwind), &links)?)
            }
        })
    }

    fn asm_operand(&self, operand: &AsmOperand, links: &mut Vec<LinkSlot>) -> Text {
        let x = &self.export;
        let reg = |reg: &AsmReg| match reg {
            AsmReg::Fixed { name } => x.str(*name).map(|name| format!("{name:?}")),
            AsmReg::Class { name } => x.str(*name).map(str::to_owned),
        };
        let late = |late: &bool| if *late { "late" } else { "" };
        let place = |place: &Option<Place>| place.as_ref().map_or(Ok("_".into()), |place| self.place(place));
        Ok(match operand {
            AsmOperand::In { reg: at, value } => format!("in({}) {}", reg(at)?, self.operand(value)?),
            AsmOperand::Out { reg: at, late: l, place: to } => format!("{}out({}) {}", late(l), reg(at)?, place(to)?),
            AsmOperand::InOut { reg: at, late: l, value, place: to } => {
                format!("in{}out({}) {} => {}", late(l), reg(at)?, self.operand(value)?, place(to)?)
            }
            AsmOperand::Const { value } => format!("const {}", self.constant(*value)?),
            AsmOperand::Fn { value, link } => {
                links.push(*link);
                format!("sym_fn {}", self.constant(*value)?)
            }
            AsmOperand::Static { def } => format!("sym_static {}", path(x, *def)?),
            AsmOperand::Label { target } => format!("label {target}"),
        })
    }

    /// The message with rustc's words, then what goes into its gaps.
    fn assertion(&self, why: &Assertion) -> Text {
        let (message, operands): (&str, Vec<&Operand>) = match why {
            Assertion::Bounds { len, index } => {
                ("index out of bounds: the length is {} but the index is {}", vec![len, index])
            }
            Assertion::Overflow { op, a, b } => match op {
                Binary::Add => ("attempt to compute `{} + {}`, which would overflow", vec![a, b]),
                Binary::Sub => ("attempt to compute `{} - {}`, which would overflow", vec![a, b]),
                Binary::Mul => ("attempt to compute `{} * {}`, which would overflow", vec![a, b]),
                Binary::Div => ("attempt to compute `{} / {}`, which would overflow", vec![a, b]),
                Binary::Rem => ("attempt to compute the remainder of `{} % {}`, which would overflow", vec![a, b]),
                Binary::Shr => ("attempt to shift right by `{}`, which would overflow", vec![b]),
                Binary::Shl => ("attempt to shift left by `{}`, which would overflow", vec![b]),
                _ => ("an operation that cannot overflow", vec![a, b]),
            },
            Assertion::NegOverflow { a } => ("attempt to negate `{}`, which would overflow", vec![a]),
            Assertion::DivisionByZero { a } => ("attempt to divide `{}` by zero", vec![a]),
            Assertion::RemainderByZero { a } => {
                ("attempt to calculate the remainder of `{}` with a divisor of zero", vec![a])
            }
            Assertion::ResumedAfterReturn { .. } => ("coroutine resumed after completion", vec![]),
            Assertion::ResumedAfterPanic { .. } => ("coroutine resumed after panicking", vec![]),
            Assertion::ResumedAfterDrop { .. } => ("coroutine resumed after async drop", vec![]),
            Assertion::Misaligned { required, found } => {
                ("misaligned pointer dereference: address must be a multiple of {} but is {}", vec![required, found])
            }
            Assertion::NullDereference => ("null pointer dereference occurred", vec![]),
            Assertion::NullReference => ("null reference produced", vec![]),
            Assertion::InvalidEnum { value } => ("trying to construct an enum from an invalid value {}", vec![value]),
        };
        let mut out = format!("{message:?}");
        for operand in operands {
            let _ = write!(out, ", {}", self.operand(operand)?);
        }
        Ok(out)
    }
}

pub fn path(x: &Export<'_>, def: DefId) -> Text {
    x.table::<Def>().get(def.0).and_then(|def| x.str(def.path)).map(str::to_owned)
}

fn span(x: &Export<'_>, id: SpanId) -> Text {
    let span = x.table::<Span>().get(id.0)?;
    let Some(file) = span.file else { return Ok("no source".into()) };
    let file = x.table::<File>().get(file.0)?;
    let line = file.lines.partition_point(|&start| start <= span.start);
    Ok(format!("{}:{line}", x.str(file.name)?))
}

fn args(x: &Export<'_>, list: &[Arg]) -> Text {
    let mut out = Vec::new();
    for arg in list {
        match arg {
            // Erased regions say nothing and rustc leaves them out as well.
            Arg::Region { region: Region::Erased } => {}
            Arg::Region { region: r } => out.push(region(x, r)?),
            Arg::Type { ty: id } => out.push(ty(x, *id)?),
            Arg::Const { value } => out.push(constant(x, *value)?),
        }
    }
    Ok(if out.is_empty() { String::new() } else { format!("::<{}>", out.join(", ")) })
}

fn region(x: &Export<'_>, region: &Region) -> Text {
    Ok(match region {
        Region::Erased => "'_".into(),
        Region::Static => "'static".into(),
        Region::Param { name, .. } => x.str(*name)?.into(),
        Region::Bound { depth, var } => format!("'^{depth}.{var}"),
        Region::Other { text } => x.str(*text)?.into(),
    })
}

fn tys(x: &Export<'_>, list: &[TyId]) -> Text {
    Ok(list.iter().map(|id| ty(x, *id)).collect::<Result<Vec<_>, _>>()?.join(", "))
}

pub fn ty(x: &Export<'_>, id: TyId) -> Text {
    let mutability = |mutable: bool| if mutable { "mut " } else { "" };
    let bits = |bytes: u32| u64::from(bytes) * 8;
    Ok(match x.table::<Type>().get(id.0)? {
        Type::Bool => "bool".into(),
        Type::Char => "char".into(),
        Type::Int { bytes } => format!("i{}", bits(bytes)),
        Type::Uint { bytes } => format!("u{}", bits(bytes)),
        Type::Float { bytes } => format!("f{}", bits(bytes)),
        Type::Isize => "isize".into(),
        Type::Usize => "usize".into(),
        Type::Str => "str".into(),
        Type::Never => "!".into(),
        Type::Adt { def, args: list } => path(x, def)? + &args(x, &list)?,
        Type::Foreign { def } => path(x, def)?,
        Type::Array { of, len } => format!("[{}; {}]", ty(x, of)?, constant(x, len)?),
        Type::Slice { of } => format!("[{}]", ty(x, of)?),
        Type::Tuple { of } if of.len() == 1 => format!("({},)", tys(x, &of)?),
        Type::Tuple { of } => format!("({})", tys(x, &of)?),
        Type::RawPtr { to, mutable: true } => format!("*mut {}", ty(x, to)?),
        Type::RawPtr { to, mutable: false } => format!("*const {}", ty(x, to)?),
        Type::Ref { region: Region::Erased, to, mutable } => format!("&{}{}", mutability(mutable), ty(x, to)?),
        Type::Ref { region: r, to, mutable } => format!("&{} {}{}", region(x, &r)?, mutability(mutable), ty(x, to)?),
        Type::FnDef { def, args: list } => format!("fn {}{}", path(x, def)?, args(x, &list)?),
        Type::FnPtr { sig } => {
            let safety = if sig.unsafe_ { "unsafe " } else { "" };
            let abi = x.str(sig.abi)?;
            format!("{safety}extern {abi:?} fn({}) -> {}", tys(x, &sig.inputs)?, ty(x, sig.output)?)
        }
        Type::Dyn { predicates, .. } => format!("dyn {}", bounds(x, &predicates)?),
        Type::Closure { def, args: list } => format!("{{closure {}{}}}", path(x, def)?, args(x, &list)?),
        Type::Coroutine { def, args: list } => format!("{{coroutine {}{}}}", path(x, def)?, args(x, &list)?),
        Type::CoroutineClosure { def, args: list } => {
            format!("{{async closure {}{}}}", path(x, def)?, args(x, &list)?)
        }
        Type::CoroutineWitness { def, .. } => format!("{{witness of {}}}", path(x, def)?),
        Type::Param { name, .. } => x.str(name)?.into(),
        Type::Alias { kind, def, args: list } => format!("{{{kind:?} {}{}}}", path(x, def)?, args(x, &list)?),
        Type::Pattern { of, pattern: limits } => format!("({} is {})", ty(x, of)?, pattern(x, &limits)?),
        Type::Binder { of } => format!("unsafe<> {}", ty(x, of)?),
        Type::Bound { depth, var } => format!("^{depth}.{var}"),
        Type::View { text, .. } | Type::Other { text } => x.str(text)?.into(),
    })
}

fn bounds(x: &Export<'_>, predicates: &[Predicate]) -> Text {
    let mut out = Vec::new();
    for predicate in predicates {
        out.push(match predicate {
            Predicate::Trait { def, args: list } => path(x, *def)? + &args(x, list)?,
            Predicate::Projection { def, ty: Some(id), .. } => format!("{} = {}", path(x, *def)?, ty(x, *id)?),
            Predicate::Projection { def, value: Some(id), .. } => format!("{} = {}", path(x, *def)?, constant(x, *id)?),
            Predicate::Projection { def, .. } | Predicate::Auto { def } => path(x, *def)?,
        });
    }
    Ok(out.join(" + "))
}

pub fn constant(x: &Export<'_>, id: ConstId) -> Text {
    let Const { ty: of, value } = x.table::<Const>().get(id.0)?;
    let typed = |text: String| of.map_or(Ok(text.clone()), |of| Ok(format!("{text}: {}", ty(x, of)?)));
    match value {
        ConstValue::Param { name, .. } => Ok(x.str(name)?.into()),
        ConstValue::Unevaluated { def, args: list, promoted } => {
            let promoted = promoted.map_or(String::new(), |n| format!("::promoted[{n}]"));
            Ok(format!("{}{}{promoted}", path(x, def)?, args(x, &list)?))
        }
        ConstValue::Bits { bits, .. } => of.map_or(Ok(bits.to_string()), |of| scalar(x, bits, of)),
        ConstValue::Pointer { to, offset } => typed(format!("alloc{}+{offset}", to.0)),
        // Functions are values without contents, so the type is the value.
        ConstValue::ZeroSized => of.map_or(Ok("()".into()), |of| ty(x, of)),
        ConstValue::Slice { to, len } => match x.table::<Alloc>().get(to.0)? {
            Alloc::Memory { data, .. } => match std::str::from_utf8(x.bytes(data)?) {
                Ok(text) => Ok(format!("{text:?}")),
                Err(_) => typed(format!("alloc{}[..{len}]", to.0)),
            },
            _ => typed(format!("alloc{}[..{len}]", to.0)),
        },
        ConstValue::Memory { at, offset } => typed(format!("*(alloc{}+{offset})", at.0)),
        ConstValue::Tree { of } => {
            let parts = of.iter().map(|id| constant(x, *id)).collect::<Result<Vec<_>, _>>()?;
            Ok(format!("{{{}}}", parts.join(", ")))
        }
        ConstValue::Failed => Ok("<failed>".into()),
        ConstValue::Other { text } => Ok(x.str(text)?.into()),
    }
}

fn scalar(x: &Export<'_>, bits: u128, of: TyId) -> Text {
    let signed = |bytes: u32| (bits as i128) << (128 - 8 * bytes) >> (128 - 8 * bytes);
    Ok(match x.table::<Type>().get(of.0)? {
        Type::Bool => (bits != 0).to_string(),
        Type::Char => format!("{:?}", char::from_u32(bits as u32).unwrap_or(char::REPLACEMENT_CHARACTER)),
        Type::Int { bytes: bytes @ 1..=16 } => format!("{}_{}", signed(bytes), ty(x, of)?),
        Type::Isize => format!("{}_isize", signed(x.meta()?.pointer_bytes.clamp(1, 16))),
        Type::Pattern { of, pattern: limits } => format!("{} is {}", scalar(x, bits, of)?, pattern(x, &limits)?),
        _ => format!("{bits}_{}", ty(x, of)?),
    })
}

fn pattern(x: &Export<'_>, limits: &Pattern) -> Text {
    Ok(match limits {
        Pattern::Range { start, end } => format!("{}..={}", constant(x, *start)?, constant(x, *end)?),
        Pattern::Or { of } => of.iter().map(|part| pattern(x, part)).collect::<Result<Vec<_>, _>>()?.join(" | "),
        Pattern::NotNull => "!null".into(),
    })
}

pub fn code(x: &Export<'_>, code: &Code) -> Text {
    Ok(match code {
        Code::Item { def } => path(x, *def)?,
        Code::Intrinsic { def } | Code::LlvmIntrinsic { def } => format!("intrinsic {}", path(x, *def)?),
        Code::Virtual { def, index } => format!("virtual {} at entry {index}", path(x, *def)?),
        Code::VtableShim { def } => format!("vtable shim of {}", path(x, *def)?),
        Code::ReifyShim { def } => format!("reify shim of {}", path(x, *def)?),
        Code::FnPtrShim { def, ty: id } => format!("fn pointer shim of {} for {}", path(x, *def)?, ty(x, *id)?),
        Code::ClosureOnceShim { closure, .. } => format!("call_once shim of {}", path(x, *closure)?),
        Code::CoroutineInClosureShim { def, .. } => format!("coroutine shim of {}", path(x, *def)?),
        Code::ThreadLocalShim { def } => format!("thread local shim of {}", path(x, *def)?),
        Code::FutureDropPollShim { ty: id, .. } => format!("future drop poll shim of {}", ty(x, *id)?),
        Code::DropGlue { ty: Some(id), .. } => format!("drop glue of {}", ty(x, *id)?),
        Code::DropGlue { ty: None, .. } => "empty drop glue".into(),
        Code::CloneShim { ty: id, .. } => format!("clone shim of {}", ty(x, *id)?),
        Code::FnAddrShim { ty: id, .. } => format!("fn addr shim of {}", ty(x, *id)?),
        Code::FnPtrFromPtrShim { ty: id, .. } => format!("fn pointer from pointer shim of {}", ty(x, *id)?),
        Code::FnStaticInstanceShim { ty: id, .. } => format!("static instance shim of {}", ty(x, *id)?),
        Code::FnStaticAsPtrShim { ty: id, .. } => format!("static pointer shim of {}", ty(x, *id)?),
        Code::AsyncDropGlueCtorShim { ty: id, .. } => format!("async drop constructor of {}", ty(x, *id)?),
        Code::AsyncDropGlue { ty: id, .. } => format!("async drop glue of {}", ty(x, *id)?),
    })
}

pub fn instance(x: &Export<'_>, id: InstId) -> Text {
    let instance = x.table::<Instance>().get(id.0)?;
    Ok(code(x, &instance.code)? + &args(x, &instance.args)?)
}
