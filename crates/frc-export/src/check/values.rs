//! What statements make of values: whether an operation is there for what it gets, and whether its result has the type of
//! the place that it goes to.
//!
//! The kinds that each operation takes follow `TypeChecker` in `compiler/rustc_mir_transform/src/validate.rs` of `rustc` at
//! 6f5af70d5 (MIT or Apache-2.0).

use super::{Beside, Checked, Rule, largest, need};
use crate::places::Here;
use crate::*;

/// A type with what its parameters stand for, or without parameters.
#[derive(Clone, Copy)]
struct Open {
    ty: TyId,
    /// The number of a [`Filling`] in a list.
    of: Option<usize>,
}

/// Arguments, which may have parameters themselves.
struct Filling<'t> {
    args: &'t [Arg],
    outer: Option<usize>,
}

impl Here<'_, '_, '_> {
    pub fn is_integer(&self, ty: TyId) -> bool {
        matches!(self.c.ty(ty), Type::Int { .. } | Type::Uint { .. } | Type::Isize | Type::Usize)
    }

    fn is_float(&self, ty: TyId) -> bool {
        matches!(self.c.ty(ty), Type::Float { .. })
    }

    fn is(&self, ty: TyId, wanted: &Type) -> bool {
        self.c.ty(ty) == wanted
    }

    /// Whether two types are the same one. The second is the one that somebody asks for.
    pub fn equal(&self, found: TyId, wanted: TyId) -> Checked {
        need!(Type, self.c.same(found, wanted), "{} instead of {}", self.c.name(found), self.c.name(wanted));
        Ok(())
    }

    /// What a pointer to this type carries beside the address, as a type that the other half of a pointer has.
    fn is_beside(&self, ty: TyId, beside: Beside) -> Checked<bool> {
        let size = self.layout(ty)?.size;
        Ok(match beside {
            Beside::Nothing => size == 0,
            Beside::Length => self.is(ty, &Type::Usize),
            Beside::Functions => size == u64::from(self.c.t.meta.pointer_bytes),
        })
    }

    pub fn statement(&self, kind: &StatementKind) -> Checked {
        match kind {
            StatementKind::Assign { to, value } => {
                let to = self.place(to)?;
                need!(Type, self.layout(to)?.sized, "{} has no size", self.c.name(to));
                self.assign(value, to)
            }
            StatementKind::SetDiscriminant { place, variant } => {
                let ty = self.place(place)?;
                let has_variants = matches!(self.c.ty(ty), Type::Adt { .. } | Type::Coroutine { .. });
                need!(Operation, has_variants, "{} has no variants", self.c.name(ty));
                self.fields(ty, Some(*variant))?;
                Ok(())
            }
            StatementKind::Assume { value } => {
                let ty = self.operand(value)?;
                need!(Operation, self.is(ty, &Type::Bool), "{} is assumed", self.c.name(ty));
                Ok(())
            }
            StatementKind::CopyNonOverlapping { from, to, count } => {
                let (from, to, count) = (self.operand(from)?, self.operand(to)?, self.operand(count)?);
                let ((from, one), (to, other)) = (self.behind(from)?, self.behind(to)?);
                self.equal(from, to)?;
                let thin = (one, other) == (Beside::Nothing, Beside::Nothing);
                need!(Operation, thin, "{} has no size", self.c.name(from));
                need!(Operation, self.is(count, &Type::Usize), "{} is a number of elements", self.c.name(count));
                Ok(())
            }
            StatementKind::Mention { place } | StatementKind::DropHint { place } => self.place(place).map(|_| ()),
            StatementKind::StorageLive { .. }
            | StatementKind::StorageDead { .. }
            | StatementKind::StorageAlloc { .. }
            | StatementKind::Coverage
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop => Ok(()),
            StatementKind::FakeRead { .. } | StatementKind::Ascribe { .. } => {
                Err((Rule::Construct, format!("{kind:?} has no meaning in a final body")))
            }
        }
    }

    /// Whether a value can go to a place of this type.
    fn assign(&self, value: &Rvalue, want: TyId) -> Checked {
        let name = |ty| self.c.name(ty);
        match value {
            Rvalue::Use { value } | Rvalue::UseWithoutRetag { value } => self.equal(self.operand(value)?, want),
            Rvalue::Repeat { value, count } => {
                let (of, ty) = (self.operand(value)?, self.constant(*count)?);
                let Type::Array { of: wanted, .. } = self.c.ty(want) else {
                    return Err((Rule::Type, format!("an array for {}", name(want))));
                };
                self.equal(of, *wanted)?;
                let count = self.known(&Operand::Const { value: *count }).filter(|_| self.is(ty, &Type::Usize));
                let Shape::Array { count: wanted, .. } = self.layout(want)?.shape else { return Ok(()) };
                need!(Type, count == Some(wanted.into()), "{count:?} elements for {}", name(want));
                Ok(())
            }
            Rvalue::Ref { kind, place } => {
                let ty = self.place(place)?;
                let Type::Ref { to, mutable, .. } = self.c.ty(want) else {
                    return Err((Rule::Type, format!("a reference for {}", name(want))));
                };
                self.equal(ty, *to)?;
                need!(
                    Type,
                    *mutable != matches!(kind, Borrow::Shared),
                    "a reference of another kind for {}",
                    name(want)
                );
                Ok(())
            }
            Rvalue::RawPtr { mutable, place, .. } => {
                let ty = self.place(place)?;
                let Type::RawPtr { to, mutable: wanted } = self.c.ty(want) else {
                    return Err((Rule::Type, format!("a raw pointer for {}", name(want))));
                };
                self.equal(ty, *to)?;
                need!(Type, mutable == wanted, "a pointer of another kind for {}", name(want));
                Ok(())
            }
            Rvalue::ThreadLocal { def, link } => {
                match self.link(*link) {
                    Link::Static { def: found } if found == def => {
                        let is_one = self.c.statics.get(def).is_some_and(|one| one.thread_local);
                        need!(Link, is_one, "{def:?} is no static for each thread");
                    }
                    Link::Code { inst } => {
                        let code = &self.c.t.instances[inst.index()].code;
                        need!(Link, *code == Code::ThreadLocalShim { def: *def }, "{code:?} does not find {def:?}");
                    }
                    link => return Err((Rule::Link, format!("{link:?} is no static for each thread"))),
                }
                let Some(to) = self.c.t.pointee(want) else {
                    return Err((Rule::Type, format!("an address for {}", name(want))));
                };
                match self.c.statics.get(def).and_then(|one| one.ty) {
                    Some(ty) => self.equal(ty, to),
                    None => Ok(()),
                }
            }
            Rvalue::Cast { kind, value, to, link } => {
                let to = self.slot(*to);
                self.equal(to, want)?;
                self.cast(*kind, self.operand(value)?, to, *link)
            }
            Rvalue::Binary { op, a, b } => self.binary(*op, self.operand(a)?, self.operand(b)?, want),
            Rvalue::Unary { op, a } => {
                let a = self.operand(a)?;
                let fits = match op {
                    Unary::Not => self.is_integer(a) || self.is(a, &Type::Bool),
                    Unary::Neg => self.is_float(a) || matches!(self.c.ty(a), Type::Int { .. } | Type::Isize),
                    Unary::PtrMetadata => {
                        let (_, beside) = self.behind(a)?;
                        need!(Type, self.is_beside(want, beside)?, "{beside:?} for {}", name(want));
                        return Ok(());
                    }
                };
                need!(Operation, fits, "{op:?} of {}", name(a));
                self.equal(a, want)
            }
            Rvalue::Discriminant { place } => {
                let ty = self.place(place)?;
                need!(Operation, self.is_integer(want), "the number of a variant as {}", name(want));
                // The tag can be larger than the number, to fill the space up to an aligned field.
                let adt = match self.c.ty(ty) {
                    Type::Adt { def, .. } => self.c.t.adt(*def).filter(|adt| adt.kind == AdtKind::Enum),
                    _ => None,
                };
                let most = largest(self.layout(want)?.size);
                let fits = adt.is_none_or(|adt| adt.variants.iter().all(|one| one.discriminant <= most));
                need!(Type, fits, "the number of a variant of {} as {}", name(ty), name(want));
                Ok(())
            }
            Rvalue::Aggregate { kind, fields } => self.aggregate(*kind, fields, want),
            Rvalue::WrapBinder { value, ty } => {
                let (value, ty) = (self.operand(value)?, self.slot(*ty));
                self.equal(ty, want)?;
                let Type::Binder { of } = self.c.ty(ty) else {
                    return Err((Rule::Operation, format!("{} is no binder", name(ty))));
                };
                self.equal(value, *of)
            }
            Rvalue::Reborrow { ty, mutable, place } => {
                let (of, ty) = (self.place(place)?, self.slot(*ty));
                self.equal(ty, want)?;
                if *mutable {
                    return self.equal(of, ty);
                }
                let (of, to) = (self.layout(of)?, self.layout(ty)?);
                need!(Operation, (of.size, of.align) == (to.size, to.align), "{} from another one", name(ty));
                Ok(())
            }
            Rvalue::CopyForDeref { .. } => {
                Err((Rule::Construct, "a copy for the next step has no meaning in a final body".to_string()))
            }
        }
    }

    fn binary(&self, op: Binary, a: TyId, b: TyId, want: TyId) -> Checked {
        use Binary::*;
        let name = |ty| self.c.name(ty);
        let both = |is: &dyn Fn(TyId) -> bool| is(a) && is(b);
        let integers = both(&|ty| self.is_integer(ty));
        let bools = both(&|ty| self.is(ty, &Type::Bool));
        let chars = both(&|ty| self.is(ty, &Type::Char));
        let fits = match op {
            Offset => {
                let (_, beside) = self.behind(a)?;
                let is_raw = matches!(self.c.ty(a), Type::RawPtr { .. });
                let counts = self.is(b, &Type::Isize) || self.is(b, &Type::Usize);
                is_raw && beside == Beside::Nothing && counts
            }
            Eq | Lt | Le | Ne | Ge | Gt => {
                let pointers = both(&|ty| matches!(self.c.ty(ty), Type::RawPtr { .. } | Type::FnPtr { .. }));
                integers || bools || chars || both(&|ty| self.is_float(ty)) || pointers
            }
            Cmp => integers || chars,
            AddUnchecked | AddWithOverflow | SubUnchecked | SubWithOverflow | MulUnchecked | MulWithOverflow | Shl
            | ShlUnchecked | Shr | ShrUnchecked => integers,
            BitAnd | BitOr | BitXor => integers || bools,
            Add | Sub | Mul | Div | Rem => integers || both(&|ty| self.is_float(ty)),
        };
        need!(Operation, fits, "{op:?} of {} and {}", name(a), name(b));
        if !matches!(op, Offset | Shl | ShlUnchecked | Shr | ShrUnchecked) {
            need!(Operation, self.c.same(a, b), "{op:?} of {} and {}", name(a), name(b));
        }
        let fits = match op {
            Eq | Lt | Le | Ne | Ge | Gt => self.is(want, &Type::Bool),
            // `core::cmp::Ordering` is -1, 0 or 1 in one byte.
            Cmp => matches!(self.c.ty(want), Type::Adt { .. }) && self.layout(want)?.size == 1,
            AddWithOverflow | SubWithOverflow | MulWithOverflow => match self.c.ty(want) {
                Type::Tuple { of } => of.len() == 2 && self.c.same(a, of[0]) && self.is(of[1], &Type::Bool),
                _ => false,
            },
            _ => self.c.same(a, want),
        };
        need!(Type, fits, "{op:?} of {} for {}", name(a), name(want));
        Ok(())
    }

    fn cast(&self, kind: Cast, from: TyId, to: TyId, link: Option<LinkSlot>) -> Checked {
        let (a, b) = (self.c.ty(from), self.c.ty(to));
        let raw = |ty: &Type| matches!(ty, Type::RawPtr { .. });
        let function = |ty: &Type| matches!(ty, Type::FnPtr { .. });
        let thin = |ty| self.behind(ty).map(|(_, beside)| beside == Beside::Nothing);
        let counts = self.is_integer(from) || matches!(a, Type::Bool | Type::Char);
        let fits = match kind {
            Cast::IntToInt => counts && (self.is_integer(to) || *b == Type::Char),
            Cast::IntToFloat => counts && self.is_float(to),
            Cast::FloatToInt => self.is_float(from) && self.is_integer(to),
            Cast::FloatToFloat => self.is_float(from) && self.is_float(to),
            Cast::ExposeProvenance => self.is_integer(to) && (function(a) || raw(a) && thin(from)?),
            Cast::WithExposedProvenance => self.is_integer(from) && raw(b) && thin(to)?,
            Cast::PtrToPtr => raw(a) && raw(b) && (thin(to)? || self.behind(from)?.1 == self.behind(to)?.1),
            Cast::FnPtrToPtr => function(a) && raw(b) && thin(to)?,
            Cast::UnsafeFnPointer => function(a) && function(b),
            Cast::ReifyFnPointer => matches!(a, Type::FnDef { .. }) && function(b),
            Cast::ClosureFnPointer => matches!(a, Type::Closure { .. }) && function(b),
            Cast::Transmute | Cast::BoxDerefTransmute => {
                let fits = self.layout(from)?.sized && self.layout(to)?.sized;
                fits && (kind == Cast::Transmute || raw(b))
            }
            Cast::Subtype => self.c.same(from, to),
            Cast::Unsize => true,
            Cast::MutToConstPointer | Cast::ArrayToPointer => {
                return Err((Rule::Construct, format!("{kind:?} has no meaning in a final body")));
            }
        };
        need!(Operation, fits, "{kind:?} from {} to {}", self.c.name(from), self.c.name(to));
        match (kind, link, b) {
            (Cast::ReifyFnPointer | Cast::ClosureFnPointer, Some(link), Type::FnPtr { sig }) => {
                let Link::Code { inst } = self.link(link) else {
                    return Err((Rule::Link, format!("{:?} is no function", self.link(link))));
                };
                let callee = &self.c.t.instances[inst.index()];
                let Some(abi) = callee.abi.filter(|_| callee.symbol.is_some()) else {
                    return Err((Rule::Link, format!("{inst:?} has no address")));
                };
                need!(Link, !callee.track_caller, "{inst:?} asks for the place of a call through a pointer");
                let abi = &self.c.t.abis[abi.index()];
                let (first, others) = match kind {
                    Cast::ClosureFnPointer => abi.args.split_at(abi.args.len().min(1)),
                    _ => abi.args.split_at(0),
                };
                let empty = first.iter().all(|pass| pass.mode == PassMode::Ignore);
                need!(Link, empty, "a closure with variables has no function of its own");
                self.travels(others, abi, sig)
            }
            (Cast::Unsize, Some(link), _) => self.unsize(from, to, self.link(link)),
            _ => Ok(()),
        }
    }

    /// Whether a convention is one for functions of this signature, where these arguments are the declared ones.
    pub fn travels(&self, args: &[Pass], abi: &Abi, sig: &Signature) -> Checked {
        let fixed = if abi.variadic { &args[..args.len().min(abi.fixed as usize)] } else { args };
        let same = |one, other| self.c.same(one, other);
        let mut inputs = sig.inputs.clone();
        // Closures declare a tuple, and take the values in it one by one.
        if self.c.t.str(sig.abi) == "rust-call" // ubs:ignore - a signature of a function
            && let Some(Type::Tuple { of }) = inputs.pop().map(|last| self.c.ty(last))
        {
            inputs.extend(of);
        }
        let fits = abi.variadic == sig.variadic // ubs:ignore - a signature of a function
            && fixed.len() == inputs.len()
            && fixed.iter().zip(&inputs).all(|(pass, input)| same(*input, pass.ty))
            && same(sig.output, abi.ret.ty);
        need!(Call, fits, "a convention for other arguments or for another result");
        Ok(())
    }

    /// Whether the other half of the new pointer belongs to what it points to.
    fn unsize(&self, from: TyId, to: TyId, link: &Link) -> Checked {
        let name = |ty| self.c.name(ty);
        let Some((old, new)) = self.tails(from, to) else {
            need!(Link, *link == Link::Dead, "{link:?} from {} to {}", name(from), name(to));
            return Ok(());
        };
        match (self.c.ty(old), self.c.ty(new), link) {
            (Type::Array { of, len: count }, Type::Slice { of: wanted }, Link::Length { len }) => {
                self.equal(*of, *wanted)?;
                self.counts(*count, *len, old)
            }
            (Type::Array { len: count, .. }, Type::Alias { .. }, Link::Length { len }) => {
                self.counts(*count, *len, old)
            }
            (Type::Dyn { .. }, Type::Dyn { .. }, Link::SameVtable | Link::SuperVtable { .. }) => Ok(()),
            (Type::Dyn { .. }, _, _) => Err((Rule::Link, format!("{link:?} from {} to {}", name(from), name(to)))),
            (_, Type::Dyn { .. } | Type::Alias { .. }, Link::Vtable { memory }) => self.c.functions_of(old, *memory),
            // Igor does not know how, and says so.
            (_, _, Link::Dead) => Ok(()),
            _ => Err((Rule::Link, format!("{link:?} from {} to {}", name(from), name(to)))),
        }
    }

    fn counts(&self, count: ConstId, len: u64, array: TyId) -> Checked {
        let fits = matches!(self.c.t.consts[count.index()].value, ConstValue::Bits { bits, .. } if bits == len.into());
        need!(Link, fits, "a length of {len} for {}", self.c.name(array));
        Ok(())
    }

    /// What the last fields of two types end in, where one is made from the other by forgetting its size.
    fn tails(&self, mut from: TyId, mut to: TyId) -> Option<(TyId, TyId)> {
        // First down to the pointers, which may be in structs such as `Rc`.
        for _ in 0..DEEPEST {
            if let (Some(one), Some(other)) = (self.c.t.pointee(from), self.c.t.pointee(to)) {
                (from, to) = (one, other);
                break;
            }
            let (old, new) = match (self.c.ty(from), self.c.ty(to)) {
                (Type::Pattern { of, .. }, Type::Pattern { of: other, .. }) => (vec![*of], vec![*other]),
                (Type::Adt { def, .. }, Type::Adt { def: other, .. }) if def == other => {
                    (self.fields(from, None).ok()??, self.fields(to, None).ok()??)
                }
                _ => return None,
            };
            let sized = |ty| self.c.t.layout(ty).is_some_and(|layout| layout.size > 0);
            (from, to) = old.into_iter().zip(new).find(|(old, new)| !self.c.same(*old, *new) && sized(*old))?;
        }
        self.ends(from, to)
    }

    /// Goes from last field to last field. The layouts know what each one is, even if it was declared as an associated type.
    /// But nobody needs the layouts of all types on the way, and then only the declaration helps.
    fn ends(&self, from: TyId, to: TyId) -> Option<(TyId, TyId)> {
        let mut fillings = Vec::new();
        let (mut from, mut to) = (Open { ty: from, of: None }, Open { ty: to, of: None });
        for _ in 0..DEEPEST {
            (from, to) = (self.filled(from, &fillings)?, self.filled(to, &fillings)?);
            match (self.c.ty(from.ty), self.c.ty(to.ty)) {
                (Type::Adt { def, args }, Type::Adt { def: other, args: found }) if def == other => {
                    let adt = self.c.t.adt(*def).filter(|adt| adt.kind == AdtKind::Struct)?;
                    let ty = adt.variants.first()?.fields.last()?.ty;
                    for (open, args) in [(&mut from, args), (&mut to, found)] {
                        let last = match open.of {
                            None => self.fields(open.ty, None).ok().flatten().and_then(|all| all.last().copied()),
                            Some(_) => None,
                        };
                        *open = match last {
                            Some(ty) => Open { ty, of: None },
                            None => {
                                fillings.push(Filling { args, outer: open.of });
                                Open { ty, of: Some(fillings.len() - 1) }
                            }
                        };
                    }
                }
                (Type::Tuple { of }, Type::Tuple { of: other }) => {
                    (from.ty, to.ty) = (*of.last()?, *other.last()?);
                }
                // They are different because an argument is, and arguments of the outermost type have no parameters. What an
                // associated type stands for, only `rustc` can say.
                _ => {
                    let is_known = |open: Open| open.of.is_none() || matches!(self.c.ty(open.ty), Type::Alias { .. });
                    return (is_known(from) && is_known(to)).then_some((from.ty, to.ty));
                }
            }
        }
        None
    }

    /// Replaces a type that is a parameter by what stands for it.
    fn filled(&self, mut open: Open, fillings: &[Filling]) -> Option<Open> {
        while let Type::Param { index, .. } = self.c.ty(open.ty) {
            let of = &fillings[open.of?];
            let Some(Arg::Type { ty }) = of.args.get(*index as usize) else { return None };
            open = Open { ty: *ty, of: of.outer };
        }
        Some(open)
    }

    fn aggregate(&self, kind: Aggregate, values: &[Operand], want: TyId) -> Checked {
        let name = |ty| self.c.name(ty);
        let types = values.iter().map(|value| self.operand(value)).collect::<Checked<Vec<_>>>()?;
        let all = |wanted: &[TyId]| {
            need!(Type, types.len() == wanted.len(), "{} values for {}", types.len(), name(want));
            types.iter().zip(wanted).try_for_each(|(ty, wanted)| self.equal(*ty, *wanted))
        };
        match kind {
            Aggregate::Array { of } => {
                let of = self.slot(of);
                let Type::Array { of: wanted, .. } = self.c.ty(want) else {
                    return Err((Rule::Type, format!("an array for {}", name(want))));
                };
                self.equal(of, *wanted)?;
                let Shape::Array { count, .. } = self.layout(want)?.shape else { return Ok(()) };
                need!(Type, types.len() as u64 == count, "{} elements for {}", types.len(), name(want));
                types.iter().try_for_each(|ty| self.equal(*ty, of))
            }
            Aggregate::Tuple => match self.c.ty(want) {
                Type::Tuple { of } => all(of),
                _ => Err((Rule::Type, format!("a tuple for {}", name(want)))),
            },
            Aggregate::Adt { ty, variant, field } => {
                let ty = self.slot(ty);
                self.equal(ty, want)?;
                let Type::Adt { def, args } = self.c.ty(ty) else {
                    return Err((Rule::Type, format!("{} is made like a struct", name(ty))));
                };
                let adt = self.c.t.adt(*def);
                if let Some(field) = field {
                    let fields = self.fields(ty, None)?.unwrap_or_default();
                    let wanted = fields.get(field as usize).filter(|_| variant == 0);
                    let Some(wanted) = wanted.filter(|_| adt.is_some_and(|adt| adt.kind == AdtKind::Union)) else {
                        return Err((Rule::Type, format!("field {field} of {}, which is no union", name(ty))));
                    };
                    return all(&[*wanted]);
                }
                need!(Type, adt.is_some_and(|adt| adt.kind != AdtKind::Union), "several fields of {}", name(ty));
                if let Some(fields) = self.fields(ty, Some(variant))? {
                    return all(&fields);
                }
                // No value can have this variant, so it has no layout, but the code is there.
                let fields = adt.and_then(|adt| adt.variants.get(variant as usize)).map_or(&[][..], |one| &one.fields);
                let fits = fields.len() == types.len()
                    && fields.iter().zip(&types).all(|(field, ty)| self.c.fits(field.ty, *ty, args));
                need!(Type, fits, "other values than the fields of variant {variant} of {}", name(ty));
                Ok(())
            }
            Aggregate::Closure { ty } | Aggregate::CoroutineClosure { ty } => {
                let ty = self.slot(ty);
                self.equal(ty, want)?;
                all(&self.fields(ty, None)?.unwrap_or_default())
            }
            Aggregate::Coroutine { ty } => {
                let ty = self.slot(ty);
                self.equal(ty, want)?;
                let mut fields = self.fields(ty, None)?.unwrap_or_default();
                // The tag comes behind the captured variables. Nobody hands it over: the first state is the number zero.
                if matches!(self.layout(ty)?.variants, Variants::Many { .. }) {
                    fields.pop();
                }
                all(&fields)
            }
            Aggregate::RawPtr { to, mutable } => {
                let to = self.slot(to);
                let Type::RawPtr { to: wanted, mutable: kind } = self.c.ty(want) else {
                    return Err((Rule::Type, format!("a raw pointer for {}", name(want))));
                };
                self.equal(to, *wanted)?;
                let [pointer, beside] = types[..] else {
                    return Err((Rule::Type, format!("{} values for {}", types.len(), name(want))));
                };
                let thin = self.behind(pointer)?.1 == Beside::Nothing;
                let same = matches!(self.c.ty(pointer), Type::RawPtr { mutable: found, .. } if *found == mutable);
                need!(Operation, thin && same && mutable == *kind, "{} for {}", name(pointer), name(want));
                let (_, wanted) = self.behind(want)?;
                need!(Type, self.is_beside(beside, wanted)?, "{} beside the address in {}", name(beside), name(want));
                Ok(())
            }
        }
    }
}
