//! Finds the types of all expressions and patterns of a body.
//!
//! The order in which things are looked at, what is expected where, and when goals are tried again follow
//! `rustc_hir_typeck` at 6f5af70d5 (MIT or Apache-2.0), because programs depend on it:
//! `rustc_hir_typeck/src/lib.rs`, `rustc_hir_typeck/src/check.rs`, `rustc_hir_typeck/src/expr.rs`,
//! `rustc_hir_typeck/src/expectation.rs`, `rustc_hir_typeck/src/_match.rs`, `rustc_hir_typeck/src/op.rs`,
//! `rustc_hir_typeck/src/place_op.rs`, `rustc_hir_typeck/src/closure.rs`, `rustc_hir_typeck/src/cast.rs` and
//! `rustc_hir_typeck/src/fn_ctxt/checks.rs`.

use frc_base::{Flags, Interner, Term};

use crate::coerce::Merge;
use crate::facts::{Clause, Known, Loader, Skips, World};
use crate::infer::{Checks, Goal, Infer, Stop};
use crate::method::Search;
use crate::pattern::Place;
use crate::settle::Need;
use crate::tree::{
    Arm, Binary, Block, BlockId, Body, Closure, ClosureKind, Expr, ExprId, Literal, Named, Pat, Path, Shape, Statement,
    Target, Unary,
};
use crate::types::{Def, Kind, Name, Types};

/// What the place of an expression says about its type.
#[derive(Clone, Copy)]
pub(crate) enum Expected {
    Nothing,
    Type(Term),
    /// The value is cast to this type.
    Cast(Term),
    /// A pointer to the value becomes a pointer to this unsized type.
    Unsized(Term),
}

impl Expected {
    fn exact(self) -> Option<Term> {
        if let Expected::Type(ty) = self { Some(ty) } else { None }
    }

    fn any(self) -> Option<Term> {
        match self {
            Expected::Nothing => None,
            Expected::Type(ty) | Expected::Cast(ty) | Expected::Unsized(ty) => Some(ty),
        }
    }
}

/// The types of a body, by the numbers of its tree.
#[derive(Default)]
pub struct Output {
    pub exprs: Vec<Option<Term>>,
    /// The type after coercions, automatic references and dereferencing, where it differs. For a closure that is called, the
    /// last reference is missing: what it is depends on what the closure captures.
    pub adjusted: Vec<Option<Term>>,
    pub pats: Vec<Option<Term>>,
    /// The function with its generic arguments for method calls and for paths such as `Type::name`.
    pub items: Vec<(ExprId, Term)>,
}

/// Something that `break` can leave.
struct Frame {
    /// Missing for `while` and `for`.
    value: Option<Merge>,
    is_left: bool,
}

/// Checks bodies, one after the other.
pub struct Checker<'w, 's, L> {
    pub(crate) infer: Infer<'w, 's, L>,
    pub(crate) out: Output,
    pub(crate) locals: Vec<Option<Term>>,
    frames: Vec<Option<Frame>>,
    returns: Merge,
    /// What `yield` returns, in a coroutine.
    resumes: Option<Term>,
    /// The opaque types that this body defines, each with the type behind it.
    hidden: Vec<(Def, Term)>,
    pub(crate) casts: Vec<(ExprId, Term, Term)>,
    /// The values of `[value; count]`, with type and count.
    pub(crate) repeats: Vec<(ExprId, Term, Term)>,
    /// What is checked when all types are known, and the expression that asks for it.
    pub(crate) needs: Vec<(ExprId, Need)>,
    /// Whether the code after this place is never reached.
    diverges: bool,
    /// Whether there is a function to `return` from.
    may_return: bool,
    /// Where the pattern stands that is being checked.
    pub(crate) place: Place,
    /// The expression that is being checked, for messages.
    pub(crate) at: ExprId,
}

impl<'w, 's, L: Loader> Checker<'w, 's, L> {
    pub fn new(world: &'w World<L>, terms: Interner<'s>) -> Self {
        Checker {
            infer: Infer::new(world, terms),
            out: Output::default(),
            locals: Vec::new(),
            frames: Vec::new(),
            returns: Merge::default(),
            resumes: None,
            hidden: Vec::new(),
            casts: Vec::new(),
            repeats: Vec::new(),
            needs: Vec::new(),
            diverges: false,
            may_return: false,
            place: Place::Other,
            at: ExprId(0),
        }
    }

    /// The types of the body, or why it stopped and at which expression.
    pub fn check(&mut self, body: &'w Body) -> Result<&Output, (Stop, ExprId)> {
        self.infer.next_body(&body.environment);
        self.infer.within = Some(body.item);
        self.infer.last_resort = &body.last_resort;
        self.infer.is_special |= !body.last_resort.is_empty();
        let tree = &body.tree;
        for (types, count) in [
            (&mut self.out.exprs, tree.exprs.len()),
            (&mut self.out.adjusted, tree.exprs.len()),
            (&mut self.out.pats, tree.pats.len()),
            (&mut self.locals, tree.locals as usize),
        ] {
            types.clear();
            types.resize(count, None);
        }
        self.out.items.clear();
        self.frames.clear();
        self.frames.resize_with(tree.targets as usize, || None);
        self.casts.clear();
        self.repeats.clear();
        self.needs.clear();
        self.hidden.clear();
        self.resumes = None;
        self.diverges = false;
        self.place = Place::Other;
        self.at = body.value;
        match self.all(body) {
            Ok(()) => Ok(&self.out),
            Err(stop) => Err((stop, self.at)),
        }
    }

    /// For messages: a type of this body, with everything that is known about it.
    pub fn resolve(&mut self, ty: Term) -> Term {
        self.infer.resolve(ty)
    }

    /// What the last [`Checker::check`] found.
    pub fn output(&self) -> &Output {
        &self.out
    }

    /// For messages: what the last [`Checker::check`] tried in vain, two types that are not equal or a chain of goals.
    pub fn failed(&mut self, stop: Stop) -> Vec<Term> {
        let unequal = self.infer.unequal.filter(|_| stop == Stop::Mismatch("types differ"));
        let failed = if let Stop::Unknown(_) = stop {
            let pending: Vec<_> = self.infer.pending().collect();
            pending
                .into_iter()
                .flat_map(|goal| match goal {
                    Goal::Clause(Clause::Trait(of)) => vec![of],
                    Goal::Clause(Clause::Projection(a, b)) | Goal::Equal(a, b) => vec![a, b],
                })
                .collect()
        } else {
            unequal.map_or_else(|| std::mem::take(&mut self.infer.refused), Vec::from)
        };
        // An attempt that was given up took its variables with it.
        let known: Vec<_> = failed.into_iter().filter(|&term| self.infer.is_live(term)).collect();
        known.into_iter().map(|term| self.infer.resolve(term)).collect()
    }

    pub fn types(&self) -> &Types<'s> {
        &self.infer.types
    }

    pub fn types_mut(&mut self) -> &mut Types<'s> {
        &mut self.infer.types
    }

    fn all(&mut self, body: &'w Body) -> Checks<()> {
        let output = self.infer.normalize(body.output)?;
        let output = self.reveal(body, output)?;
        self.may_return = body.is_function;
        self.body(body, &body.params, output, body.value)?;
        self.settle_repeats()?;
        self.infer.fall_back()?;
        self.settle()?;
        for types in [&mut self.out.exprs, &mut self.out.adjusted, &mut self.out.pats] {
            for ty in types.iter_mut().flatten() {
                *ty = self.infer.uncovered(*ty, &self.hidden);
                if self.infer.types.has(*ty, Flags::INFER) {
                    return Err(Stop::Unknown("a type stays open"));
                }
            }
        }
        for (expr, item) in &mut self.out.items {
            self.at = *expr;
            *item = self.infer.uncovered(*item, &self.hidden);
            if self.infer.types.has(*item, Flags::INFER) {
                return Err(Stop::Unknown("a generic argument stays open"));
            }
            if let Expr::Method { .. } = body.tree.exprs[expr.index()] {
                self.infer.well(*item)?;
            } else {
                // A function is looked at with the types below, and this may be a constant.
                let args = self.infer.types.args(*item);
                self.infer.well_named(self.infer.types.def(*item), &args)?;
            }
        }
        for (ty, expr) in self.out.exprs.iter().zip(0..) {
            if let Some(ty) = *ty
                && self.infer.types.kind(ty) == Kind::FnDef
            {
                self.at = ExprId(expr);
                self.infer.well(ty)?;
            }
        }
        Ok(())
    }

    /// In the body that defines an opaque type, a variable stands for the type behind it.
    fn reveal(&mut self, body: &Body, ty: Term) -> Checks<Term> {
        let view = self.infer.types.view(ty);
        let (kind, data) = (Kind::of(&view), view.data());
        if view.is_empty() && kind != Kind::Opaque {
            return Ok(ty);
        }
        if kind == Kind::Opaque && body.defines.contains(&Def(data)) {
            let args = self.infer.types.args(ty);
            let hidden = self.infer.variable();
            for &bound in self.infer.world.bounds(Def(data)).all() {
                let bound = match bound {
                    Clause::Trait(of) => {
                        let of = self.about(of, &args, ty, hidden);
                        Clause::Trait(self.infer.normalize(of)?)
                    }
                    Clause::Projection(alias, value) => {
                        let value = self.about(value, &args, ty, hidden);
                        let value = self.infer.normalize(value)?;
                        let alias = self.about(alias, &args, ty, hidden);
                        Clause::Projection(self.infer.normalize_args(alias)?, self.reveal(body, value)?)
                    }
                };
                self.infer.register(Goal::Clause(bound));
            }
            self.hidden.push((Def(data), hidden));
            return Ok(hidden);
        }
        let mut args = self.infer.types.args(ty);
        for arg in &mut args {
            *arg = self.reveal(body, *arg)?;
        }
        Ok(self.infer.types.make(kind, data, &args))
    }

    /// A term of an opaque type's declaration, about the type behind it.
    fn about(&mut self, term: Term, args: &[Term], opaque: Term, hidden: Term) -> Term {
        let term = self.infer.types.instantiate(term, args);
        self.infer.types.exchange(term, opaque, hidden)
    }

    /// Parameters and value of a function or closure.
    fn body(
        &mut self,
        body: &'w Body,
        params: &[(crate::tree::PatId, Term)],
        output: Term,
        value: ExprId,
    ) -> Checks<()> {
        let returns = std::mem::replace(&mut self.returns, Merge::new(Some(output)));
        let diverges = std::mem::replace(&mut self.diverges, false);
        for &(pat, ty) in params {
            let ty = self.infer.normalize(ty)?;
            let before = self.needs.len();
            self.parameter(body, pat, ty)?;
            if body.has_unsized_params && matches!(body.tree.pats[pat.index()], Pat::Bind { inner: None, .. }) {
                self.needs.truncate(before);
            }
        }
        self.need_size(output);
        self.result(body, value)?;
        let returns = std::mem::replace(&mut self.returns, returns);
        let actual = self.merged(returns);
        // `!` is a value of every type.
        if self.infer.kind(actual) != Kind::Never {
            self.infer.unify(output, actual)?;
        }
        self.diverges = diverges;
        Ok(())
    }

    /// The operand of `return`, or the value of the whole body.
    fn result(&mut self, body: &'w Body, value: ExprId) -> Checks<()> {
        let expected = self.returns.expected.expect("a function has a return type");
        let ty = self.expr(body, value, Expected::Type(expected))?;
        let mut returns = std::mem::take(&mut self.returns);
        let merged = self.merge(&mut returns, value, ty);
        self.returns = returns;
        merged
    }

    pub(crate) fn expr(&mut self, body: &'w Body, id: ExprId, expected: Expected) -> Checks<Term> {
        let around = std::mem::replace(&mut self.at, id);
        let before = std::mem::replace(&mut self.diverges, false);
        let ty = self.of_kind(body, id, expected)?;
        let ty = self.infer.shallow(ty);
        if self.infer.types.kind(ty) == Kind::Never {
            // A place of the type `!` ends the code only if it is read.
            self.diverges |= !matches!(body.tree.exprs[id.index()], Expr::Field(..) | Expr::Unary(Unary::Deref, _));
        }
        self.out.exprs[id.index()] = Some(ty);
        self.diverges |= before;
        self.at = around;
        Ok(ty)
    }

    /// An expression whose value becomes `ty`.
    fn coerced(&mut self, body: &'w Body, id: ExprId, ty: Term) -> Checks<Term> {
        let found = self.expr(body, id, Expected::Type(ty))?;
        self.coerce(id, found, ty)
    }

    /// An expression that has the type `ty`. Only `!` may become it.
    fn has_type(&mut self, body: &'w Body, id: ExprId, ty: Term) -> Checks<()> {
        let found = self.expr(body, id, Expected::Type(ty))?;
        let found = self.infer.known(found)?;
        if self.infer.types.kind(found) == Kind::Never {
            self.coerce(id, found, ty)?;
            return Ok(());
        }
        self.infer.unify(ty, found)
    }

    fn of_kind(&mut self, body: &'w Body, id: ExprId, expected: Expected) -> Checks<Term> {
        let common = self.infer.types.common;
        match &body.tree.exprs[id.index()] {
            Expr::Literal(literal) => self.literal(*literal, expected),
            Expr::Path(path) => {
                let (ty, item) = self.path(body, path)?;
                if let Some(item) = item {
                    self.out.items.push((id, item));
                }
                Ok(ty)
            }
            Expr::Array(all) => self.array(body, all, expected),
            Expr::Repeat(value, count) => {
                let count = self.infer.written(*count)?;
                let element = match expected.exact().map(|ty| self.infer.shallow(ty)) {
                    Some(ty) if matches!(self.infer.types.kind(ty), Kind::Array | Kind::Slice) => {
                        let element = self.infer.types.arg(ty, 0);
                        self.coerced(body, *value, element)?;
                        element
                    }
                    _ => {
                        let ty = self.expr(body, *value, Expected::Nothing)?;
                        self.coerce_to_any(*value, ty)?
                    }
                };
                self.need_size(element);
                let is_constant = match &body.tree.exprs[value.index()] {
                    Expr::Const(_) | Expr::Path(Path::Value(_)) => true,
                    Expr::Path(Path::Member { .. }) => self.infer.kind(element) != Kind::FnDef,
                    _ => false,
                };
                if !is_constant {
                    self.repeats.push((*value, element, count));
                }
                Ok(self.infer.types.make(Kind::Array, 0, &[element, count]))
            }
            Expr::Tuple(all) => {
                let expected = match expected.exact() {
                    Some(ty) => self.infer.known(ty)?,
                    None => common.unit,
                };
                let parts = if self.infer.types.kind(expected) == Kind::Tuple {
                    self.infer.types.args(expected)
                } else {
                    vec![]
                };
                let mut types = Vec::with_capacity(all.len());
                for (n, &value) in all.iter().enumerate() {
                    types.push(match parts.get(n) {
                        Some(&part) => {
                            self.coerced(body, value, part)?;
                            part
                        }
                        None => {
                            let ty = self.expr(body, value, Expected::Nothing)?;
                            self.coerce_to_any(value, ty)?
                        }
                    });
                }
                types.iter().for_each(|&ty| self.need_size(ty));
                Ok(self.infer.types.tuple(&types))
            }
            Expr::Call(callee, inputs) => self.call(body, *callee, inputs, expected),
            Expr::Method { on, name, args, inputs, lookup, skips } => {
                let receiver = self.expr(body, *on, Expected::Nothing)?;
                let receiver = self.infer.demand(receiver)?;
                let search = Search { name: *name, lookup: *lookup, modules: &body.modules, skips: *skips };
                let pick = self.infer.method(receiver, search)?;
                self.out.adjusted[on.index()] = Some(pick.on);
                let written = args.iter().map(|&arg| self.infer.written(arg)).collect::<Checks<Vec<_>>>()?;
                let (def, args) = self.infer.confirm(&pick, &written, true)?;
                self.may_name(def)?;
                let callee = self.infer.callee(def, &args)?;
                self.out.items.push((id, callee.item));
                self.arguments(body, &callee.inputs, callee.output, inputs, callee.is_variadic, expected)?;
                Ok(callee.output)
            }
            Expr::Binary(Binary::And | Binary::Or, one, two) => {
                self.coerced(body, *one, common.bool)?;
                let diverges = self.diverges;
                self.coerced(body, *two, common.bool)?;
                self.diverges = diverges;
                Ok(common.bool)
            }
            Expr::Binary(operator, one, two) => self.binary(body, id, *operator, *one, *two),
            Expr::AssignOp(operator, one, two) => {
                self.assign_op(body, id, *operator, *one, *two)?;
                Ok(common.unit)
            }
            Expr::Assign(to, value) => {
                if !is_place(body, *to) {
                    return Err(Stop::Mismatch("not a place"));
                }
                let ty = self.expr(body, *to, Expected::Nothing)?;
                self.need_size(ty);
                self.coerced(body, *value, ty)?;
                Ok(common.unit)
            }
            Expr::Unary(Unary::Deref, on) => {
                let ty = self.expr(body, *on, Expected::Nothing)?;
                let ty = self.infer.demand(ty)?;
                match self.infer.deref(ty, true)? {
                    Some((to, _)) => Ok(to),
                    None => Err(Stop::Mismatch("cannot be dereferenced")),
                }
            }
            Expr::Unary(operator, on) => {
                let ty = self.expr(body, *on, expected)?;
                let ty = self.infer.known(ty)?;
                let kind = self.infer.types.kind(ty);
                let (of, output) = if *operator == Unary::Not {
                    if kind.is_integral() || kind == Kind::Bool {
                        return Ok(ty);
                    }
                    (Known::Not, Known::NotOutput)
                } else {
                    if kind.is_integral() || kind.is_float() {
                        if let Kind::Uint | Kind::IntVar = kind {
                            self.need(Need::Signed(ty));
                        }
                        return Ok(ty);
                    }
                    (Known::Neg, Known::NegOutput)
                };
                self.overloaded(&[ty], of, Some(output))
            }
            Expr::Cast(value, to) => {
                let to = self.written(*to)?;
                self.need_size(to);
                let from = self.expr(body, *value, Expected::Cast(to))?;
                self.casts.push((*value, from, to));
                Ok(to)
            }
            Expr::Borrow(on, mutable) | Expr::RawBorrow(on, mutable) => {
                let hint = match expected.exact() {
                    Some(ty) => self.infer.known(ty)?,
                    None => common.unit,
                };
                let hint = match self.infer.types.kind(hint) {
                    Kind::Ref | Kind::Ptr => {
                        let to = self.infer.types.arg(hint, 0);
                        if is_place(body, *on) { Expected::Type(to) } else { self.hint(to)? }
                    }
                    _ => Expected::Nothing,
                };
                let ty = self.expr(body, *on, hint)?;
                if let Expr::Borrow(..) = body.tree.exprs[id.index()] {
                    return Ok(self.infer.types.reference(ty, *mutable));
                }
                if !self.is_lasting(body, *on) {
                    return Err(Stop::Mismatch("a pointer to a value that is gone"));
                }
                Ok(self.infer.types.pointer(ty, *mutable))
            }
            Expr::Let(pat, value, ty) => {
                self.declare(body, *pat, *ty, Some(*value), Place::Other)?;
                Ok(common.bool)
            }
            Expr::If(condition, then, otherwise) => {
                self.has_type(body, *condition, common.bool)?;
                let condition_diverges = std::mem::replace(&mut self.diverges, false);
                let expected = self.for_branches(expected)?;
                let ty = self.expr(body, *then, expected)?;
                let then_diverges = std::mem::replace(&mut self.diverges, false);
                let mut all = Merge::new(expected.exact());
                self.merge(&mut all, *then, ty)?;
                if let Some(otherwise) = *otherwise {
                    let ty = self.expr(body, otherwise, expected)?;
                    let diverges = self.diverges;
                    self.merge(&mut all, otherwise, ty)?;
                    self.diverges = condition_diverges || then_diverges && diverges;
                } else {
                    self.merge_unit(&mut all)?;
                    self.diverges = condition_diverges;
                }
                Ok(self.merged(all))
            }
            Expr::Loop { body: inner, target, has_value } => {
                let value = has_value.then(|| Merge::new(expected.exact()));
                let frame = self.framed(*target, value, |this| {
                    let ty = this.block(body, *inner, None, Expected::Type(common.unit))?;
                    if this.infer.kind(ty) != Kind::Never { this.infer.unify(common.unit, ty) } else { Ok(()) }
                })?;
                self.diverges = !frame.is_left;
                Ok(frame.value.map_or(common.unit, |value| self.merged(value)))
            }
            Expr::Match { on, arms } => self.matched(body, *on, arms, expected),
            Expr::Block(block, target) => self.block(body, *block, *target, expected),
            Expr::Field(on, name, number) => {
                let ty = self.expr(body, *on, Expected::Nothing)?;
                let mut ty = self.infer.demand(ty)?;
                let start = ty;
                loop {
                    if let Some(found) = self.field(body, ty, *name, *number)? {
                        if ty != start {
                            self.out.adjusted[on.index()] = Some(ty);
                        }
                        return Ok(found);
                    }
                    let Some((next, _)) = self.infer.deref(ty, false)? else {
                        return Err(Stop::Mismatch("no such field"));
                    };
                    ty = self.infer.demand(next)?;
                }
            }
            Expr::Index(on, at) => self.index(body, *on, *at),
            Expr::Struct { shape, fields, base } => {
                let (ty, types) = self.shape(*shape, |this, ty| {
                    let Some(expected) = expected.exact() else { return Ok(()) };
                    // Only a hint: if both became equal here, a goal about the type around it could decide too early.
                    let found = this.infer.probe(|infer| {
                        infer.unify(expected, ty).ok()?;
                        Some(infer.resolve(ty))
                    });
                    match found.map(|found| this.keep_structure(ty, found)) {
                        Some(hint) => this.infer.unify(hint, ty),
                        None => Ok(()),
                    }
                })?;
                if self.infer.types.has(ty, Flags::INFER) {
                    // They may say what the parameters of a closure in one of the fields are.
                    let args = self.infer.types.args(ty);
                    let clauses = self.infer.world.clauses(self.infer.types.def(ty));
                    self.infer.register_clauses(clauses, &args)?;
                }
                self.need_size(ty);
                for &(n, value) in fields {
                    self.coerced(body, value, types[n as usize])?;
                }
                if let Some(base) = *base {
                    self.has_type(body, base, ty)?;
                }
                let facts = self.infer.world.adt(self.infer.types.def(ty));
                let is_fine = if facts.is_union {
                    fields.len() == 1 && base.is_none()
                } else {
                    has_each_once(fields, types.len(), base.is_some()) && !(base.is_some() && facts.is_enum)
                };
                if !is_fine || facts.variants[shape.variant as usize].may_grow {
                    return Err(Stop::Mismatch("not each field once"));
                }
                Ok(ty)
            }
            Expr::Break(target, value) => {
                let at = target.index();
                let expected = self.frames[at].as_ref().and_then(|frame| frame.value.as_ref()?.expected);
                let ty = match *value {
                    Some(value) => {
                        let expected = expected.map_or(Expected::Nothing, Expected::Type);
                        Some((value, self.expr(body, value, expected)?))
                    }
                    None => None,
                };
                let mut frame = self.frames[at].take().ok_or(Stop::Mismatch("break without a target"))?;
                match (&mut frame.value, ty) {
                    (Some(all), Some((value, ty))) => self.merge(all, value, ty)?,
                    (Some(all), None) => self.merge_unit(all)?,
                    (None, Some(_)) => return Err(Stop::Mismatch("a value for a loop that has none")),
                    (None, None) => {}
                }
                frame.is_left |= !self.diverges;
                self.frames[at] = Some(frame);
                Ok(common.never)
            }
            Expr::Continue => Ok(common.never),
            Expr::Return(value) => {
                if !self.may_return {
                    return Err(Stop::Mismatch("return outside of a function"));
                }
                match *value {
                    Some(value) => self.result(body, value)?,
                    None => {
                        let mut returns = std::mem::take(&mut self.returns);
                        self.merge_unit(&mut returns)?;
                        self.returns = returns;
                    }
                }
                Ok(common.never)
            }
            Expr::Group(value) => self.expr(body, *value, expected),
            Expr::Const(value) => {
                let may_return = std::mem::replace(&mut self.may_return, false);
                let resumes = self.resumes.take();
                let ty = self.expr(body, *value, expected)?;
                self.need_size(ty);
                (self.may_return, self.resumes) = (may_return, resumes);
                Ok(ty)
            }
            Expr::Closure(closure) => self.closure(body, closure, expected),
            Expr::OffsetOf(of, way) => {
                let mut ty = self.written(*of)?;
                for &(name, number) in way {
                    ty = self.infer.demand(ty)?;
                    if self.infer.types.kind(ty) == Kind::Adt && self.infer.world.adt(self.infer.types.def(ty)).is_enum
                    {
                        return Err(Stop::Unsupported("offset_of! for an enum"));
                    }
                    ty = self.field(body, ty, name, number)?.ok_or(Stop::Mismatch("no such field"))?;
                    self.need_size(ty);
                }
                Ok(common.usize)
            }
            Expr::Yield(value) => {
                self.coerced(body, *value, common.unit)?;
                self.resumes.ok_or(Stop::Mismatch("yield outside of a coroutine"))
            }
        }
    }

    /// The type of a field that a struct, union or tuple itself has and that this body may use.
    fn field(&mut self, body: &Body, ty: Term, name: Name, number: u32) -> Checks<Option<Term>> {
        match self.infer.types.kind(ty) {
            Kind::Tuple => Ok(self.infer.types.view(ty).arg(number as usize)),
            Kind::Adt => {
                let facts = self.infer.world.adt(self.infer.types.def(ty));
                let fields = if facts.is_enum { &[][..] } else { &facts.variants[0].fields };
                let visible = |module: Def| body.modules.contains(&module);
                match fields.iter().find(|field| field.name == name) {
                    Some(field) if field.visible_in.is_none_or(visible) => {
                        let args = self.infer.types.args(ty);
                        self.infer.instance(field.ty, &args).map(Some)
                    }
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    pub(crate) fn literal(&mut self, literal: Literal, expected: Expected) -> Checks<Term> {
        let common = self.infer.types.common;
        let wanted = expected.any().map(|ty| self.infer.shallow(ty));
        let is_exact = expected.exact().is_some();
        Ok(match literal {
            Literal::Bool => common.bool,
            Literal::Char => common.char,
            Literal::Str => self.infer.types.reference(common.str, false),
            Literal::Bytes(count) => {
                let array = self.infer.types.make(Kind::Array, 0, &[common.u8, count]);
                self.infer.types.reference(array, false)
            }
            Literal::CStr => {
                let of = self.infer.world.known(Known::CStr).ok_or(Stop::Unsupported("no CStr"))?;
                let ty = self.infer.types.make(Kind::Adt, of.0, &[]);
                self.infer.types.reference(ty, false)
            }
            Literal::Int(Some(ty)) | Literal::Float(Some(ty)) => ty,
            Literal::Int(None) => match wanted.map(|ty| (self.infer.types.kind(ty), ty)) {
                Some((Kind::Int | Kind::Uint, ty)) => ty,
                Some((Kind::IntVar, ty)) if is_exact => ty,
                Some((Kind::Char, _)) => common.u8,
                Some((Kind::Ptr | Kind::FnDef | Kind::FnPtr, _)) => common.usize,
                _ => self.infer.open(Kind::IntVar),
            },
            Literal::Float(None) => match wanted.map(|ty| (self.infer.types.kind(ty), ty)) {
                Some((Kind::Float, ty)) => ty,
                Some((Kind::FloatVar, ty)) if is_exact => ty,
                _ => self.infer.open(Kind::FloatVar),
            },
        })
    }

    /// The type of a path, and the function with its arguments if only the types could tell which one it is.
    pub(crate) fn path(&mut self, body: &'w Body, path: &'w Path) -> Checks<(Term, Option<Term>)> {
        let world = self.infer.world;
        match path {
            Path::Local(local) => {
                Ok((self.locals[local.index()].ok_or(Stop::Mismatch("a variable without a type"))?, None))
            }
            Path::Function(Named { def, args }) => {
                self.may_name(*def)?;
                let args = args.iter().map(|&arg| self.infer.written(arg)).collect::<Checks<Vec<_>>>()?;
                self.infer.register_clauses(world.clauses(*def), &args)?;
                Ok((self.infer.types.make(Kind::FnDef, def.0, &args), None))
            }
            Path::Value(Named { def, args }) => {
                let args = args.iter().map(|&arg| self.written(arg)).collect::<Checks<Vec<_>>>()?;
                self.infer.register_clauses(world.clauses(*def), &args)?;
                Ok((self.infer.instance(world.type_of(*def), &args)?, None))
            }
            Path::Static(def) => Ok((self.infer.normalize(world.type_of(*def))?, None)),
            Path::Param(ty) | Path::Unit(ty) => Ok((self.written(*ty)?, None)),
            Path::Member { of, name, args, lookup } => {
                let ty = self.written(*of)?;
                let search = Search { name: *name, lookup: *lookup, modules: &body.modules, skips: Skips::default() };
                let pick = self.infer.member(ty, search)?;
                let written = args.iter().map(|&arg| self.infer.written(arg)).collect::<Checks<Vec<_>>>()?;
                let (def, args) = self.infer.confirm(&pick, &written, false)?;
                self.may_name(def)?;
                let item = self.infer.types.make(Kind::FnDef, def.0, &args);
                Ok(if pick.is_function() {
                    (item, Some(item))
                } else {
                    (self.infer.instance(world.type_of(def), &args)?, Some(item))
                })
            }
        }
    }

    /// Only the compiler calls `Drop::drop`.
    fn may_name(&self, function: Def) -> Checks<()> {
        let world = self.infer.world;
        let parent = world.generics(function).parent;
        if parent.is_some() && parent == world.known(Known::Drop) {
            return Err(Stop::Mismatch("a call of `Drop::drop`"));
        }
        Ok(())
    }

    /// Whether a place is still there after the expression around it. Those behind a pointer are.
    fn is_lasting(&self, body: &Body, id: ExprId) -> bool {
        match body.tree.exprs[id.index()] {
            Expr::Field(on, ..) | Expr::Index(on, _) => {
                self.out.adjusted[on.index()].is_some() || self.is_lasting(body, on)
            }
            _ => is_place(body, id),
        }
    }

    fn array(&mut self, body: &'w Body, all: &[ExprId], expected: Expected) -> Checks<Term> {
        let element = match expected.any() {
            Some(ty) => {
                let ty = self.infer.known(ty)?;
                match self.infer.types.kind(ty) {
                    Kind::Array | Kind::Slice => {
                        let element = self.infer.known(self.infer.types.arg(ty, 0))?;
                        (self.infer.types.kind(element) != Kind::Var).then_some(element)
                    }
                    _ => None,
                }
            }
            None => None,
        };
        let mut merge = Merge::new(element);
        let mut hint = element.map_or(Expected::Nothing, Expected::Type);
        for &value in all {
            let ty = self.expr(body, value, hint)?;
            self.merge(&mut merge, value, ty)?;
            if let Expected::Nothing = hint
                && self.infer.types.kind(self.infer.shallow(ty)) != Kind::Never
            {
                hint = Expected::Type(ty);
            }
        }
        let element = if all.is_empty() { self.infer.variable() } else { self.merged(merge) };
        self.need_size(element);
        let count = self.infer.types.length(all.len());
        Ok(self.infer.types.make(Kind::Array, 0, &[element, count]))
    }

    /// What to expect of a value behind a pointer to this type.
    fn hint(&mut self, ty: Term) -> Checks<Expected> {
        let mut tail = self.infer.shallow(ty);
        loop {
            match self.infer.types.kind(tail) {
                Kind::Slice | Kind::Str | Kind::Dyn => return Ok(Expected::Unsized(ty)),
                Kind::Adt => {
                    let Some(last) = self.infer.world.adt(self.infer.types.def(tail)).sized_if else { break };
                    let args = self.infer.types.args(tail);
                    let next = self.infer.instance(last, &args)?;
                    tail = self.infer.shallow(next);
                }
                _ => break,
            }
        }
        Ok(Expected::Type(ty))
    }

    /// Branches are not told about a variable, since the first one would decide for all.
    fn for_branches(&mut self, expected: Expected) -> Checks<Expected> {
        Ok(match expected {
            Expected::Type(ty) => {
                let ty = self.infer.known(ty)?;
                if self.infer.types.kind(ty) == Kind::Var { Expected::Nothing } else { Expected::Type(ty) }
            }
            Expected::Unsized(_) => expected,
            Expected::Nothing | Expected::Cast(_) => Expected::Nothing,
        })
    }

    fn framed(
        &mut self,
        target: Target,
        value: Option<Merge>,
        act: impl FnOnce(&mut Self) -> Checks<()>,
    ) -> Checks<Frame> {
        self.frames[target.index()] = Some(Frame { value, is_left: false });
        act(self)?;
        Ok(self.frames[target.index()].take().expect("a frame stays until its end"))
    }

    fn block(&mut self, body: &'w Body, id: BlockId, target: Option<Target>, expected: Expected) -> Checks<Term> {
        let block = &body.tree.blocks[id.index()];
        let Some(target) = target else {
            let mut all = Merge::new(expected.exact());
            self.statements(body, block)?;
            return self.block_value(body, block, expected, &mut all).map(|()| self.merged(all));
        };
        let before = self.diverges;
        let frame = self.framed(target, Some(Merge::new(expected.exact())), |this| {
            this.statements(body, block)?;
            // The value of the block is one of those that `break` may give it.
            let value = match block.value {
                Some(value) => Some((value, this.expr(body, value, expected)?)),
                None => None,
            };
            let mut frame = this.frames[target.index()].take().expect("a frame stays until its end");
            let all = frame.value.as_mut().expect("a block has a value");
            match value {
                Some((value, ty)) => this.merge(all, value, ty)?,
                None if !this.diverges => this.merge_unit(all)?,
                None => {}
            }
            this.frames[target.index()] = Some(frame);
            Ok(())
        })?;
        if frame.is_left {
            self.diverges = before;
        }
        Ok(self.merged(frame.value.expect("a block has a value")))
    }

    fn block_value(&mut self, body: &'w Body, block: &Block, expected: Expected, all: &mut Merge) -> Checks<()> {
        match block.value {
            Some(value) => {
                let ty = self.expr(body, value, expected)?;
                self.merge(all, value, ty)
            }
            None if !self.diverges => self.merge_unit(all),
            None => Ok(()),
        }
    }

    fn statements(&mut self, body: &'w Body, block: &'w Block) -> Checks<()> {
        for statement in &block.statements {
            let before = std::mem::replace(&mut self.diverges, false);
            match *statement {
                Statement::Let { pat, ty, value, otherwise, is_assignment } => {
                    let place = match otherwise {
                        _ if is_assignment => Place::Assignment,
                        None => Place::Let,
                        Some(_) => Place::Other,
                    };
                    self.declare(body, pat, ty, value, place)?;
                    if let Some(otherwise) = otherwise {
                        let diverges = self.diverges;
                        let ty = self.block(body, otherwise, None, Expected::Nothing)?;
                        self.infer.unify(self.infer.types.common.never, ty)?;
                        self.diverges = diverges;
                    }
                }
                Statement::Unit(value) => self.has_type(body, value, self.infer.types.common.unit)?,
                Statement::Expr(value) => {
                    self.expr(body, value, Expected::Nothing)?;
                }
            }
            self.diverges |= before;
        }
        Ok(())
    }

    fn declare(
        &mut self,
        body: &'w Body,
        pat: crate::tree::PatId,
        ty: Option<Term>,
        value: Option<ExprId>,
        place: Place,
    ) -> Checks<()> {
        let written = ty.map(|ty| self.written(ty)).transpose()?;
        let ty = match (written, value) {
            (Some(ty), Some(value)) if self.binds_by_ref(body, pat) => {
                let found = self.expr(body, value, Expected::Nothing)?;
                self.infer.unify(ty, found)?;
                ty
            }
            (Some(ty), Some(value)) => {
                self.coerced(body, value, ty)?;
                ty
            }
            (Some(ty), None) => ty,
            (None, Some(value)) => {
                let found = self.expr(body, value, Expected::Nothing)?;
                if self.binds_by_ref(body, pat) { found } else { self.coerce_to_any(value, found)? }
            }
            (None, None) => {
                let ty = self.infer.variable();
                // Nothing that is written or computed has this type.
                if !matches!(body.tree.pats[pat.index()], Pat::Bind { inner: None, .. } | Pat::Wild) {
                    self.need(Need::WellFormed(ty));
                }
                ty
            }
        };
        self.place = place;
        self.parameter(body, pat, ty)?;
        self.place = Place::Other;
        Ok(())
    }

    fn matched(&mut self, body: &'w Body, on: ExprId, arms: &[Arm], expected: Expected) -> Checks<Term> {
        let common = self.infer.types.common;
        let mut ty = self.expr(body, on, Expected::Nothing)?;
        if arms.is_empty() {
            self.diverges = true;
            return Ok(common.never);
        }
        if !arms.iter().any(|arm| self.binds_by_ref(body, arm.pat)) {
            ty = self.coerce_to_any(on, ty)?;
        }
        let before = std::mem::replace(&mut self.diverges, false);
        for arm in arms {
            self.parameter(body, arm.pat, ty)?;
        }
        let expected = self.for_branches(expected)?;
        let mut all = Merge::new(expected.exact().filter(|&ty| ty != common.unit));
        let mut all_diverge = true;
        for arm in arms {
            self.diverges = false;
            if let Some(guard) = arm.guard {
                self.has_type(body, guard, common.bool)?;
            }
            let ty = self.expr(body, arm.body, expected)?;
            all_diverge &= self.diverges;
            self.merge(&mut all, arm.body, ty)?;
        }
        self.diverges = before || all_diverge;
        Ok(self.merged(all))
    }

    /// The type of a struct or variant, with the types of its fields. `settle` may say more about the type first.
    pub(crate) fn shape(
        &mut self,
        shape: Shape,
        settle: impl FnOnce(&mut Self, Term) -> Checks<()>,
    ) -> Checks<(Term, Vec<Term>)> {
        let ty = self.written(shape.ty)?;
        settle(self, ty)?;
        if self.infer.types.kind(ty) != Kind::Adt {
            return Err(Stop::Mismatch("not a struct"));
        }
        let args = self.infer.types.args(ty);
        let fields = &self.infer.world.adt(self.infer.types.def(ty)).variants[shape.variant as usize].fields;
        let types = fields.iter().map(|field| self.infer.instance(field.ty, &args)).collect::<Checks<_>>()?;
        Ok((ty, types))
    }

    fn call(&mut self, body: &'w Body, callee: ExprId, inputs: &[ExprId], expected: Expected) -> Checks<Term> {
        let start = self.expr(body, callee, Expected::Nothing)?;
        let start = self.infer.known(start)?;
        let mut ty = start;
        loop {
            let kind = self.infer.types.kind(ty);
            match kind {
                Kind::FnDef | Kind::FnPtr | Kind::Closure => {
                    if ty != start {
                        self.out.adjusted[callee.index()] = Some(ty);
                    }
                    let is_variadic = match kind {
                        Kind::FnDef => self.infer.world.signature(self.infer.types.def(ty)).is_variadic,
                        // The second bit of the sort.
                        Kind::FnPtr => self.infer.types.data(ty) & 2 != 0,
                        _ => false,
                    };
                    let pointer = self.infer.as_pointer(ty)?;
                    let mut formal = self.infer.types.args(pointer);
                    let output = formal.pop().expect("a function has an output");
                    self.arguments(body, &formal, output, inputs, is_variadic, expected)?;
                    return Ok(output);
                }
                Kind::Var => return Err(Stop::Unknown("what is called")),
                Kind::Ref if ty == start => {}
                Kind::Param | Kind::Rigid | Kind::Opaque | Kind::Dyn | Kind::Adt | Kind::Ref => {
                    if let Some((adjusted, formal, output)) = self.callable(ty, inputs.len())? {
                        self.out.adjusted[callee.index()] = Some(adjusted);
                        self.arguments(body, &formal, output, inputs, false, expected)?;
                        return Ok(output);
                    }
                }
                _ => {}
            }
            match self.infer.deref(ty, false)? {
                Some((next, _)) => ty = self.infer.known(next)?,
                None => return Err(Stop::Mismatch("cannot be called")),
            }
        }
    }

    /// Something that implements `Fn`, `FnMut` or `FnOnce`: the callee's type for the call, inputs and output.
    fn callable(&mut self, ty: Term, count: usize) -> Checks<Option<(Term, Vec<Term>, Term)>> {
        let world = self.infer.world;
        let output = world.known(Known::FnOnceOutput).ok_or(Stop::Unsupported("no Fn traits"))?;
        for of in [Known::Fn, Known::FnMut, Known::FnOnce] {
            let of_def = world.known(of).ok_or(Stop::Unsupported("no Fn traits"))?;
            let formal: Vec<_> = (0..count).map(|_| self.infer.variable()).collect();
            let inputs = self.infer.types.tuple(&formal);
            let goal = self.infer.types.make(Kind::Trait, of_def.0, &[ty, inputs]);
            if !self.infer.may_hold(goal)? {
                continue;
            }
            self.infer.register(Goal::Clause(Clause::Trait(goal)));
            let alias = self.infer.types.make(Kind::Alias, output.0, &[ty, inputs]);
            let output = self.infer.normalize(alias)?;
            let adjusted = match of {
                Known::Fn => self.infer.types.reference(ty, false),
                Known::FnMut => self.infer.types.reference(ty, true),
                _ => ty,
            };
            return Ok(Some((adjusted, formal, output)));
        }
        Ok(None)
    }

    fn arguments(
        &mut self,
        body: &'w Body,
        formal: &[Term],
        output: Term,
        inputs: &[ExprId],
        is_variadic: bool,
        expected: Expected,
    ) -> Checks<()> {
        if inputs.len() < formal.len() || inputs.len() > formal.len() && !is_variadic {
            return Err(Stop::Mismatch("wrong number of arguments"));
        }
        let from_output = match expected.exact() {
            Some(expected) => self.expected_inputs(expected, output, formal)?,
            None => None,
        };
        let is_closure = |input: ExprId| matches!(&body.tree.exprs[input.index()], Expr::Closure(closure) if closure.kind == ClosureKind::Closure);
        // Closures come last, when the other arguments have said what they can about their parameters.
        for closures in [false, true] {
            if closures {
                self.infer.select()?;
            }
            for (n, &input) in inputs.iter().enumerate().take(formal.len()) {
                if is_closure(input) != closures {
                    continue;
                }
                let wanted = from_output.as_ref().map_or(formal[n], |all| all[n]);
                let hint = self.hint(wanted)?;
                let ty = self.expr(body, input, hint)?;
                let target = hint.exact().unwrap_or(formal[n]);
                let target = self.infer.known(target)?;
                self.coerce(input, ty, target)?;
                self.infer.unify(formal[n], target)?;
            }
        }
        for &input in &inputs[formal.len()..] {
            let ty = self.expr(body, input, Expected::Nothing)?;
            let ty = self.infer.demand(ty)?;
            let bytes = self.infer.types.data(ty);
            let is_passed = match self.infer.types.kind(ty) {
                Kind::Int | Kind::Uint => !matches!(bytes, 1 | 2),
                Kind::Float => bytes != 4,
                Kind::Bool | Kind::FnDef => false,
                _ => true,
            };
            if !is_passed {
                return Err(Stop::Mismatch("a value that a variadic function cannot get"));
            }
        }
        Ok(())
    }

    /// What the inputs would be if the output had the type that is expected. That is a hint and decides nothing.
    fn expected_inputs(&mut self, expected: Term, output: Term, formal: &[Term]) -> Checks<Option<Vec<Term>>> {
        if self.infer.is_open(expected) {
            return Ok(None);
        }
        self.infer.known(output)?;
        let output = self.infer.resolve(output);
        if !self.infer.types.has(output, Flags::INFER) {
            return Ok(None);
        }
        let found = self.infer.probe(|infer| {
            infer.unify(expected, output).ok()?;
            Some(formal.iter().map(|&input| infer.resolve(input)).collect::<Vec<_>>())
        });
        Ok(found.map(|found| {
            let pairs = formal.iter().zip(found);
            pairs.map(|(&formal, found)| self.keep_structure(formal, found)).collect()
        }))
    }

    /// Takes from `found` only what is more than another variable.
    fn keep_structure(&mut self, formal: Term, found: Term) -> Term {
        let formal = self.infer.shallow(formal);
        let types = &self.infer.types;
        let (view, other) = (types.view(formal), types.view(found));
        let (kind, other_kind) = (Kind::of(&view), Kind::of(&other));
        if formal == found || kind.is_variable() && kind == other_kind {
            return formal;
        }
        if kind != other_kind || view.data() != other.data() || view.len() != other.len() || view.is_empty() {
            return found;
        }
        let data = view.data();
        let (old, others) = (types.args(formal), types.args(found));
        let new: Vec<_> = old.iter().zip(others).map(|(&one, two)| self.keep_structure(one, two)).collect();
        if new == old { formal } else { self.infer.types.make(kind, data, &new) }
    }

    /// Calls the method of an operator, and returns its output.
    fn overloaded(&mut self, args: &[Term], of: Known, output: Option<Known>) -> Checks<Term> {
        let known = |one| self.infer.world.known(one).ok_or(Stop::Unsupported("an operator without a trait"));
        let (of, output) = (known(of)?, output.map(known).transpose()?);
        let goal = self.infer.types.make(Kind::Trait, of.0, args);
        self.infer.register(Goal::Clause(Clause::Trait(goal)));
        match output {
            Some(output) => {
                let alias = self.infer.types.make(Kind::Alias, output.0, args);
                self.infer.normalize(alias)
            }
            None => Ok(self.infer.types.common.unit),
        }
    }

    /// The type without a shared reference around it, and its kind. Operators on numbers look through references.
    fn operand(&self, ty: Term) -> (Term, Kind) {
        let ty = self.infer.shallow(ty);
        let types = &self.infer.types;
        let ty = if types.kind(ty) == Kind::Ref && types.data(ty) == 0 { types.arg(ty, 0) } else { ty };
        let ty = self.infer.shallow(ty);
        (ty, types.kind(ty))
    }

    /// The operands of an operator, and the type of its result if it is built in.
    fn operands(
        &mut self,
        body: &'w Body,
        operator: Binary,
        one: ExprId,
        two: ExprId,
        is_assignment: bool,
        overload: impl FnOnce(&mut Self, Term, Term) -> Checks<Term>,
    ) -> Checks<(Term, bool)> {
        if is_assignment && !is_place(body, one) {
            return Err(Stop::Mismatch("not a place"));
        }
        let ty = self.expr(body, one, Expected::Nothing)?;
        let ty = if is_assignment { ty } else { self.coerce_to_any(one, ty)? };
        let ty = self.infer.known(ty)?;
        let is_comparison = operator.is_comparison();
        let kind = self.infer.types.kind(ty);
        // The impls for a number do not say anything about the other operand before it is known.
        let is_number = kind.is_integral() || kind.is_float() || kind == Kind::Bool || kind == Kind::Char;
        let mut result = None;
        let mut other = None;
        let mut overload = Some(overload);
        if !is_number {
            let wanted = self.infer.variable();
            let call = overload.take().expect("the operator is called once");
            result = Some(call(self, ty, wanted)?);
            self.infer.select()?;
            other = Some(wanted);
        }
        let found = match other {
            Some(wanted) => self.coerced(body, two, wanted)?,
            None => {
                let found = self.expr(body, two, Expected::Nothing)?;
                self.coerce_to_any(two, found)?
            }
        };
        let found = self.infer.known(found)?;
        let ((left, left_kind), (right, right_kind)) = (self.operand(ty), self.operand(found));
        let both = |test: fn(Kind) -> bool| test(left_kind) && test(right_kind);
        let is_builtin = if is_comparison {
            both(Kind::is_scalar)
        } else if operator.is_shift() {
            both(Kind::is_integral)
        } else {
            let is_bitwise = matches!(operator, Binary::BitAnd | Binary::BitOr | Binary::BitXor);
            both(Kind::is_integral) || both(Kind::is_float) || is_bitwise && both(|kind| kind == Kind::Bool)
        };
        if is_builtin {
            // There is an `impl` for `1 + &2`, and none for `1 == &2`.
            if is_comparison
                && found != right
                && let Some(call) = overload.take()
            {
                result = Some(call(self, ty, found)?);
            }
            if !operator.is_shift() {
                self.infer.unify(left, right)?;
            }
            let builtin = if is_comparison { self.infer.types.common.bool } else { left };
            if let Some(result) = result
                && !is_assignment
            {
                self.infer.unify(builtin, result)?;
            }
            return Ok((builtin, true));
        }
        if let Some(call) = overload.take() {
            result = Some(call(self, ty, found)?);
        }
        Ok((result.expect("the operator was called"), false))
    }

    fn binary(&mut self, body: &'w Body, _id: ExprId, operator: Binary, one: ExprId, two: ExprId) -> Checks<Term> {
        let (ty, _) = self.operands(body, operator, one, two, false, |this, left, right| {
            let (of, output) = operator.of_trait();
            let ty = this.overloaded(&[left, right], of, output)?;
            Ok(if output.is_some() { ty } else { this.infer.types.common.bool })
        })?;
        Ok(ty)
    }

    fn assign_op(&mut self, body: &'w Body, _id: ExprId, operator: Binary, one: ExprId, two: ExprId) -> Checks<()> {
        self.operands(body, operator, one, two, true, |this, left, right| {
            this.overloaded(&[left, right], operator.of_assignment()?, None)
        })?;
        Ok(())
    }

    fn index(&mut self, body: &'w Body, on: ExprId, at: ExprId) -> Checks<Term> {
        let ty = self.expr(body, on, Expected::Nothing)?;
        let index = self.expr(body, at, Expected::Nothing)?;
        let start = self.infer.demand(ty)?;
        let index = self.infer.known(index)?;
        let common = self.infer.types.common;
        let (Some(of), Some(output)) =
            (self.infer.world.known(Known::Index), self.infer.world.known(Known::IndexOutput))
        else {
            return Err(Stop::Unsupported("no Index trait"));
        };
        let mut ty = start;
        loop {
            let kind = self.infer.types.kind(ty);
            if let Kind::Array | Kind::Slice = kind
                && (index == common.usize || self.infer.types.kind(index) == Kind::IntVar)
            {
                self.infer.unify(index, common.usize)?;
                if ty != start {
                    self.out.adjusted[on.index()] = Some(ty);
                }
                return Ok(self.infer.types.arg(ty, 0));
            }
            // The index may be coerced to what the implementation asks for, and only these change then.
            let may_change =
                matches!(self.infer.types.kind(index), Kind::Ref | Kind::FnDef | Kind::Closure | Kind::Never);
            let asked = if may_change { self.infer.variable() } else { index };
            let goal = self.infer.types.make(Kind::Trait, of.0, &[ty, asked]);
            if self.infer.may_hold(goal)? {
                if ty != start {
                    self.out.adjusted[on.index()] = Some(ty);
                }
                self.infer.register(Goal::Clause(Clause::Trait(goal)));
                let alias = self.infer.types.make(Kind::Alias, output.0, &[ty, asked]);
                let output = self.infer.normalize(alias)?;
                if may_change {
                    self.coerce(at, index, asked)?;
                }
                self.infer.select()?;
                return Ok(output);
            }
            match self.infer.deref(ty, false)? {
                Some((next, _)) => ty = self.infer.demand(next)?,
                None => return Err(Stop::Mismatch("cannot be indexed")),
            }
        }
    }

    fn closure(&mut self, body: &'w Body, closure: &'w Closure, expected: Expected) -> Checks<Term> {
        let expected = match expected.any() {
            Some(ty) if matches!(closure.kind, ClosureKind::Closure) => {
                let ty = self.infer.known(ty)?;
                self.expected_signature(ty)?
            }
            _ => None,
        };
        let mut inputs = closure.params.iter().map(|&(_, ty)| self.written(ty)).collect::<Checks<Vec<_>>>()?;
        let mut output = self.written(closure.output)?;
        if let Some(expected) = expected
            && expected.len() == inputs.len() + 1
        {
            let fits = self.infer.attempt(|infer| {
                for (&one, &two) in expected.iter().zip(inputs.iter().chain([&output])) {
                    infer.unify(one, two)?;
                }
                Ok(())
            });
            if fits.is_ok() {
                inputs = expected;
                output = inputs.pop().expect("a signature has an output");
            }
        }
        let ty = if closure.kind == ClosureKind::Closure {
            let mut signature = inputs.clone();
            signature.push(output);
            let pointer = self.infer.types.make(Kind::FnPtr, 0, &signature);
            self.infer.types.make(Kind::Closure, closure.def.0, &[pointer])
        } else {
            if closure.kind == ClosureKind::AsyncFunction
                && let Some(promised) = self.promised_output()?
            {
                output = promised;
            }
            self.infer.types.make(Kind::Coroutine, closure.def.0, &[output])
        };
        if closure.is_capturing {
            self.infer.capturing.push(closure.def);
        }
        for &ty in &inputs {
            self.need_size(ty);
            // It may come from what is expected, and not from what is written.
            self.need_well(ty);
        }
        let may_return = std::mem::replace(&mut self.may_return, true);
        let resumes = std::mem::replace(&mut self.resumes, inputs.first().copied());
        let params: Vec<_> = closure.params.iter().zip(inputs).map(|(&(pat, _), ty)| (pat, ty)).collect();
        self.body(body, &params, output, closure.value)?;
        (self.resumes, self.may_return) = (resumes, may_return);
        Ok(ty)
    }

    /// What the signature of the `async` function around says that its body returns.
    fn promised_output(&mut self) -> Checks<Option<Term>> {
        let returned = self.returns.expected.ok_or(Stop::Mismatch("a coroutine outside of a function"))?;
        let returned = self.infer.known(returned)?;
        let output = self.infer.world.known(Known::FutureOutput);
        let is_about = |alias| {
            Some(self.infer.types.def(alias)) == output
                && self.infer.shallow(self.infer.types.arg(alias, 0)) == returned
        };
        Ok(self.infer.pending().find_map(|goal| match goal {
            Goal::Clause(Clause::Projection(alias, value)) if is_about(alias) => Some(value),
            _ => None,
        }))
    }

    /// The inputs and the output of a closure, as far as the type that is expected of it tells them.
    fn expected_signature(&mut self, ty: Term) -> Checks<Option<Vec<Term>>> {
        let world = self.infer.world;
        let Some(output) = world.known(Known::FnOnceOutput) else { return Ok(None) };
        let found = match self.infer.types.kind(ty) {
            Kind::FnPtr => return Ok(Some(self.infer.types.args(ty))),
            Kind::Dyn => {
                let shape = world.shape(self.infer.types.data(ty));
                let at = shape.types.iter().position(|&of| of == output);
                at.map(|at| (self.infer.types.arg(ty, 0), self.infer.types.arg(ty, shape.args + at)))
            }
            Kind::Var => {
                let pending: Vec<_> = self.infer.pending().collect();
                let mut found = None;
                for goal in pending {
                    let Goal::Clause(clause) = goal else { continue };
                    let (Clause::Trait(about) | Clause::Projection(about, _)) = clause;
                    if self.infer.shallow(self.infer.types.arg(about, 0)) == ty {
                        found = self.signature_from(clause, output)?;
                    }
                    if found.is_some() {
                        break;
                    }
                }
                found
            }
            Kind::Opaque => {
                let args = self.infer.types.args(ty);
                let mut found = None;
                for &bound in world.bounds(self.infer.types.def(ty)).own() {
                    let bound = self.infer.clause(bound, &args)?;
                    found = found.or(self.signature_from(bound, output)?);
                }
                found
            }
            _ => None,
        };
        let Some((inputs, output)) = found else { return Ok(None) };
        let (inputs, output) = (self.infer.resolve(inputs), self.infer.resolve(output));
        if self.infer.types.kind(inputs) != Kind::Tuple
            || self.infer.types.kind(ty) == Kind::Var
                && (self.infer.mentions(inputs, ty) || self.infer.mentions(output, ty))
        {
            return Ok(None);
        }
        let mut signature = self.infer.types.args(inputs);
        signature.push(output);
        Ok(Some(signature))
    }

    fn signature_from(&mut self, clause: Clause, output: Def) -> Checks<Option<(Term, Term)>> {
        match clause {
            Clause::Projection(alias, value) if self.infer.types.def(alias) == output => {
                Ok(Some((self.infer.types.arg(alias, 1), value)))
            }
            Clause::Projection(..) => Ok(None),
            Clause::Trait(of) => {
                let args = self.infer.types.args(of);
                let supers = &self.infer.world.a_trait(self.infer.types.def(of)).supers;
                for &clause in supers {
                    if let Clause::Projection(alias, _) = clause
                        && self.infer.types.def(alias) == output
                        && let Clause::Projection(alias, value) = self.infer.clause(clause, &args)?
                    {
                        return Ok(Some((self.infer.types.arg(alias, 1), value)));
                    }
                }
                Ok(None)
            }
        }
    }
}

/// Whether an expression names a place in memory.
fn is_place(body: &Body, id: ExprId) -> bool {
    matches!(
        &body.tree.exprs[id.index()],
        Expr::Path(Path::Local(_) | Path::Static(_)) | Expr::Unary(Unary::Deref, _) | Expr::Field(..) | Expr::Index(..)
    )
}

/// Whether all fields are there and none of them twice. If the list is open, some may be missing.
pub(crate) fn has_each_once<T>(fields: &[(u32, T)], count: usize, is_open: bool) -> bool {
    if !is_open && fields.len() != count {
        return false;
    }
    // Most are in the order of the declaration.
    if fields.windows(2).all(|two| two[0].0 < two[1].0) {
        return true;
    }
    let mut numbers: Vec<_> = fields.iter().map(|&(n, _)| n).collect();
    numbers.sort_unstable();
    numbers.windows(2).all(|two| two[0] < two[1])
}

impl Binary {
    pub fn is_comparison(self) -> bool {
        matches!(self, Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge)
    }

    fn is_shift(self) -> bool {
        matches!(self, Binary::Shl | Binary::Shr)
    }

    /// The trait, and the type of the result if that is not `bool`.
    fn of_trait(self) -> (Known, Option<Known>) {
        let (of, output) = match self {
            Binary::Add => (Known::Add, Known::AddOutput),
            Binary::Sub => (Known::Sub, Known::SubOutput),
            Binary::Mul => (Known::Mul, Known::MulOutput),
            Binary::Div => (Known::Div, Known::DivOutput),
            Binary::Rem => (Known::Rem, Known::RemOutput),
            Binary::BitXor => (Known::BitXor, Known::BitXorOutput),
            Binary::BitAnd => (Known::BitAnd, Known::BitAndOutput),
            Binary::BitOr => (Known::BitOr, Known::BitOrOutput),
            Binary::Shl => (Known::Shl, Known::ShlOutput),
            Binary::Shr => (Known::Shr, Known::ShrOutput),
            Binary::Eq | Binary::Ne => return (Known::PartialEq, None),
            _ => return (Known::PartialOrd, None),
        };
        (of, Some(output))
    }

    fn of_assignment(self) -> Checks<Known> {
        Ok(match self {
            Binary::Add => Known::AddAssign,
            Binary::Sub => Known::SubAssign,
            Binary::Mul => Known::MulAssign,
            Binary::Div => Known::DivAssign,
            Binary::Rem => Known::RemAssign,
            Binary::BitXor => Known::BitXorAssign,
            Binary::BitAnd => Known::BitAndAssign,
            Binary::BitOr => Known::BitOrAssign,
            Binary::Shl => Known::ShlAssign,
            Binary::Shr => Known::ShrAssign,
            _ => return Err(Stop::Mismatch("not an operator that assigns")),
        })
    }
}
