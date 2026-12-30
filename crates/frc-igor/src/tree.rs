//! Converts a function body for Cortex's checker, from rustc's HIR. For spike K7 (plan §26.3), see [`crate::types`].
//!
//! rustc has checked the body before. What it inferred must not get into the tree, so types are taken from its results
//! only where they are written out in full, and lengths of arrays only where they are written.

use std::cell::Cell;

use frc_base::Term;
use frc_cortex::facts::{Lookup, Skips};
use frc_cortex::tree::{
    Arm, Binary, Binding, Block, BlockId, Body, Closure, ClosureKind, End, Expr, ExprId, Literal, Local, Named, Pat,
    PatId, Path, Shape, Statement, Target, Tree, Unary,
};
use frc_cortex::types::{Kind, Name};
use rustc_ast::{BinOpKind, BindingMode, BorrowKind, ByRef, LitFloatType, LitIntType, LitKind, UnOp};
use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def::{CtorKind, CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::{self as hir, ExprKind, HirId, PatKind, QPath, TyKind};
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt};
use rustc_span::{Ident, Symbol, kw};

use crate::facts::{Aliases, Items, sort};

/// Something that the checker has no form for.
pub type Converts<T> = Result<T, &'static str>;

pub struct Converted {
    pub body: Body,
    /// Where the expressions and patterns come from, by their number.
    pub exprs: Vec<HirId>,
    pub pats: Vec<HirId>,
}

struct Convert<'a, 'tcx, 's> {
    items: &'a Items<'tcx, 's>,
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx ty::TypeckResults<'tcx>,
    tree: Tree,
    exprs: Vec<HirId>,
    pats: Vec<HirId>,
    locals: FxHashMap<HirId, Local>,
    targets: FxHashMap<HirId, Target>,
    holes: Cell<u32>,
}

pub fn convert<'tcx>(items: &Items<'tcx, '_>, def: LocalDefId) -> Converts<Converted> {
    let tcx = items.tcx;
    let body = tcx.hir_maybe_body_owned_by(def).ok_or("no body")?;
    let mut convert = Convert {
        items,
        tcx,
        typeck: tcx.typeck(def),
        tree: Tree::default(),
        exprs: Vec::new(),
        pats: Vec::new(),
        locals: FxHashMap::default(),
        targets: FxHashMap::default(),
        holes: Cell::new(0),
    };
    let whole = |ty| items.ty(ty, Aliases::Open);
    let (inputs, output) = match tcx.def_kind(def) {
        DefKind::Fn | DefKind::AssocFn => {
            let signature = tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder();
            if signature.c_variadic() {
                return Err("variadic function");
            }
            (signature.inputs().iter().map(|&ty| whole(ty)).collect(), whole(signature.output()))
        }
        DefKind::Const | DefKind::AssocConst | DefKind::Static { .. } | DefKind::AnonConst => {
            (Vec::new(), whole(tcx.type_of(def).instantiate_identity().skip_norm_wip()))
        }
        _ => return Err("another kind of body"),
    };
    let mut params = Vec::new();
    for (param, ty) in body.params.iter().zip(inputs) {
        params.push((convert.pat(param.pat)?, ty));
    }
    let value = convert.expr(body.value)?;
    let mut modules = Vec::new();
    let mut module = Some(tcx.parent_module_from_def_id(def).to_def_id());
    while let Some(of) = module {
        modules.push(items.def(of));
        module = tcx.opt_parent(of);
    }
    let defines = tcx.opaque_types_defined_by(def).iter().map(|of| items.def(of.to_def_id())).collect();
    let Convert { tree, exprs, pats, .. } = convert;
    let body = Body {
        tree,
        modules,
        environment: items.environment(def.to_def_id()),
        last_resort: items.last_resort(def.to_def_id()),
        defines,
        params,
        output,
        value,
        item: items.def(def.to_def_id()),
        is_function: tcx.def_kind(def).is_fn_like(),
        has_unsized_params: tcx.features().unsized_fn_params(),
    };
    Ok(Converted { body, exprs, pats })
}

impl<'tcx> Convert<'_, 'tcx, '_> {
    /// Each one has its own number, because a type alias may use its parameter in several places.
    fn hole(&self) -> Term {
        let number = self.holes.replace(self.holes.get() + 1);
        self.items.with_types(|types| types.leaf(Kind::Hole, number))
    }

    fn local(&mut self, id: HirId) -> Local {
        let next = Local(self.locals.len() as u32);
        let local = *self.locals.entry(id).or_insert(next);
        self.tree.locals = self.locals.len() as u32;
        local
    }

    fn target(&mut self, id: HirId) -> Target {
        let next = Target(self.targets.len() as u32);
        let target = *self.targets.entry(id).or_insert(next);
        self.tree.targets = self.targets.len() as u32;
        target
    }

    fn lookup(&self, name: Symbol, places: [HirId; 2]) -> Lookup {
        let traits = places.iter().find_map(|&place| self.tcx.in_scope_traits(place)).unwrap_or_default();
        self.items.lookup(name, traits.iter().map(|of| of.def_id).collect())
    }

    fn all(&mut self, all: &'tcx [hir::Expr<'tcx>]) -> Converts<Vec<ExprId>> {
        all.iter().map(|expr| self.expr(expr)).collect()
    }

    fn maybe(&mut self, expr: Option<&'tcx hir::Expr<'tcx>>) -> Converts<Option<ExprId>> {
        expr.map(|expr| self.expr(expr)).transpose()
    }

    fn expr(&mut self, expr: &'tcx hir::Expr<'tcx>) -> Converts<ExprId> {
        let new = self.expr_kind(expr)?;
        self.tree.exprs.push(new);
        self.exprs.push(expr.hir_id);
        Ok(ExprId(self.exprs.len() as u32 - 1))
    }

    fn expr_kind(&mut self, expr: &'tcx hir::Expr<'tcx>) -> Converts<Expr> {
        Ok(match expr.kind {
            ExprKind::Lit(literal) => Expr::Literal(self.literal(&literal.node)?),
            ExprKind::Path(ref path) => Expr::Path(self.path(path, expr.hir_id)?),
            ExprKind::Array(all) => Expr::Array(self.all(all)?),
            ExprKind::Repeat(value, count) => {
                let count = if let hir::ConstArgKind::Infer(..) = count.kind {
                    self.hole()
                } else {
                    let ty::Array(_, count) = self.typeck.node_type(expr.hir_id).kind() else { return Err("array") };
                    count.error_reported().map_err(|_| "a length that rustc rejects")?;
                    self.items.constant(count)
                };
                Expr::Repeat(self.expr(value)?, count)
            }
            ExprKind::Tup(all) => Expr::Tuple(self.all(all)?),
            ExprKind::Call(callee, inputs) => Expr::Call(self.expr(callee)?, self.all(inputs)?),
            ExprKind::MethodCall(segment, on, inputs, _) => Expr::Method {
                on: self.expr(on)?,
                name: self.items.name(segment.ident.name),
                args: self.written_args(segment)?,
                inputs: self.all(inputs)?,
                lookup: self.lookup(segment.ident.name, [expr.hir_id, segment.hir_id]),
                skips: Skips {
                    arrays: !segment.ident.span.at_least_rust_2021(),
                    boxed_slices: !segment.ident.span.at_least_rust_2024(),
                },
            },
            ExprKind::Binary(operator, one, two) => {
                Expr::Binary(binary(operator.node), self.expr(one)?, self.expr(two)?)
            }
            ExprKind::AssignOp(operator, one, two) => {
                Expr::AssignOp(binary(operator.node.into()), self.expr(one)?, self.expr(two)?)
            }
            ExprKind::Assign(to, value, _) => Expr::Assign(self.expr(to)?, self.expr(value)?),
            ExprKind::Unary(operator, on) => {
                let operator = match operator {
                    UnOp::Deref => Unary::Deref,
                    UnOp::Not => Unary::Not,
                    UnOp::Neg => Unary::Neg,
                };
                Expr::Unary(operator, self.expr(on)?)
            }
            ExprKind::Cast(value, ty) => Expr::Cast(self.expr(value)?, self.written(ty)?),
            ExprKind::AddrOf(BorrowKind::Ref, mutability, on) => Expr::Borrow(self.expr(on)?, mutability.is_mut()),
            ExprKind::AddrOf(BorrowKind::Raw, mutability, on) => Expr::RawBorrow(self.expr(on)?, mutability.is_mut()),
            ExprKind::Let(of) => {
                let ty = of.ty.map(|ty| self.written(ty)).transpose()?;
                Expr::Let(self.pat(of.pat)?, self.expr(of.init)?, ty)
            }
            ExprKind::If(condition, then, otherwise) => {
                Expr::If(self.expr(condition)?, self.expr(then)?, self.maybe(otherwise)?)
            }
            ExprKind::Loop(body, _, source, _) => {
                let target = self.target(expr.hir_id);
                let has_value = matches!(source, hir::LoopSource::Loop);
                Expr::Loop { body: self.block(body)?, target, has_value }
            }
            ExprKind::Match(on, arms, _) => {
                let on = self.expr(on)?;
                let mut all = Vec::with_capacity(arms.len());
                for arm in arms {
                    let pat = self.pat(arm.pat)?;
                    all.push(Arm { pat, guard: self.maybe(arm.guard)?, body: self.expr(arm.body)? });
                }
                Expr::Match { on, arms: all }
            }
            ExprKind::Block(block, _) => {
                let target = block.targeted_by_break.then(|| self.target(block.hir_id));
                Expr::Block(self.block(block)?, target)
            }
            ExprKind::Field(on, name) => {
                let on = self.expr(on)?;
                let (name, number) = self.field_name(name);
                Expr::Field(on, name, number)
            }
            ExprKind::Index(on, at, _) => Expr::Index(self.expr(on)?, self.expr(at)?),
            ExprKind::Struct(path, fields, tail) => {
                let (shape, variant) = self.shape(path, expr.hir_id)?;
                let mut all = Vec::with_capacity(fields.len());
                for field in fields {
                    all.push((self.field_number(variant, field.ident)?, self.expr(field.expr)?));
                }
                let base = match tail {
                    hir::StructTailExpr::Base(base) => Some(self.expr(base)?),
                    hir::StructTailExpr::None => None,
                    _ => return Err("fields by default"),
                };
                Expr::Struct { shape, fields: all, base }
            }
            ExprKind::Break(to, value) => {
                let target = self.target(to.target_id.map_err(|_| "break without a target")?);
                Expr::Break(target, self.maybe(value)?)
            }
            ExprKind::Continue(to) => {
                let target = to.target_id.map_err(|_| "continue without a loop")?;
                let is_loop =
                    matches!(self.tcx.hir_node(target), hir::Node::Expr(of) if matches!(of.kind, ExprKind::Loop(..)));
                if !is_loop {
                    return Err("continue without a loop");
                }
                Expr::Continue
            }
            ExprKind::Ret(value) => Expr::Return(self.maybe(value)?),
            ExprKind::DropTemps(value) => Expr::Group(self.expr(value)?),
            ExprKind::Closure(closure) => {
                use hir::{CoroutineDesugaring::Async, CoroutineKind::Desugared, CoroutineSource};
                let kind = match closure.kind {
                    hir::ClosureKind::Closure => ClosureKind::Closure,
                    hir::ClosureKind::Coroutine(Desugared(Async, CoroutineSource::Fn)) => ClosureKind::AsyncFunction,
                    hir::ClosureKind::Coroutine(Desugared(Async, _)) => ClosureKind::AsyncBlock,
                    hir::ClosureKind::Coroutine(_) => return Err("another coroutine"),
                    hir::ClosureKind::CoroutineClosure(_) => return Err("async closure"),
                };
                let body = self.tcx.hir_body(closure.body);
                let mut params = Vec::with_capacity(body.params.len());
                for (param, ty) in body.params.iter().zip(closure.fn_decl.inputs) {
                    params.push((self.pat(param.pat)?, self.written(ty)?));
                }
                let output = match closure.fn_decl.output {
                    hir::FnRetTy::DefaultReturn(_) => self.hole(),
                    hir::FnRetTy::Return(ty) => self.written(ty)?,
                };
                let def = self.items.def(closure.def_id.to_def_id());
                let is_capturing = self.tcx.upvars_mentioned(closure.def_id).is_some_and(|all| !all.is_empty());
                let value = self.expr(body.value)?;
                Expr::Closure(Box::new(Closure { def, kind, params, output, value, is_capturing }))
            }
            ExprKind::ConstBlock(ref block) => Expr::Const(self.expr(self.tcx.hir_body(block.body).value)?),
            ExprKind::InlineAsm(_) => return Err("inline assembly"),
            ExprKind::OffsetOf(of, way) => {
                let way = way.iter().map(|&name| self.field_name(name)).collect();
                Expr::OffsetOf(self.written(of)?, way)
            }
            ExprKind::Yield(value, _) => Expr::Yield(self.expr(value)?),
            _ => return Err("another expression"),
        })
    }

    fn literal(&self, literal: &LitKind) -> Converts<Literal> {
        let tcx = self.tcx;
        let ty = |ty| Some(self.items.ty(ty, Aliases::Open));
        Ok(match *literal {
            LitKind::Str(..) => Literal::Str,
            LitKind::ByteStr(bytes, _) => {
                Literal::Bytes(self.items.with_types(|types| types.length(bytes.as_byte_str().len())))
            }
            LitKind::CStr(..) => Literal::CStr,
            LitKind::Byte(_) => Literal::Int(ty(tcx.types.u8)),
            LitKind::Char(_) => Literal::Char,
            LitKind::Bool(_) => Literal::Bool,
            LitKind::Int(_, LitIntType::Signed(int)) => Literal::Int(ty(ty::Ty::new_int(tcx, int))),
            LitKind::Int(_, LitIntType::Unsigned(int)) => Literal::Int(ty(ty::Ty::new_uint(tcx, int))),
            LitKind::Int(_, LitIntType::Unsuffixed) => Literal::Int(None),
            LitKind::Float(_, LitFloatType::Suffixed(float)) => Literal::Float(ty(ty::Ty::new_float(tcx, float))),
            LitKind::Float(_, LitFloatType::Unsuffixed) => Literal::Float(None),
            LitKind::Err(_) => return Err("an error"),
        })
    }

    fn block(&mut self, block: &'tcx hir::Block<'tcx>) -> Converts<BlockId> {
        let mut statements = Vec::with_capacity(block.stmts.len());
        for statement in block.stmts {
            statements.push(match statement.kind {
                hir::StmtKind::Let(of) => {
                    let ty = of.ty.map(|ty| self.written(ty)).transpose()?;
                    let value = self.maybe(of.init)?;
                    let pat = self.pat(of.pat)?;
                    let otherwise = of.els.map(|block| self.block(block)).transpose()?;
                    let is_assignment = matches!(of.source, hir::LocalSource::AssignDesugar);
                    Statement::Let { pat, ty, value, otherwise, is_assignment }
                }
                hir::StmtKind::Item(_) => continue,
                hir::StmtKind::Expr(value) => Statement::Unit(self.expr(value)?),
                hir::StmtKind::Semi(value) => Statement::Expr(self.expr(value)?),
            });
        }
        let value = self.maybe(block.expr)?;
        self.tree.blocks.push(Block { statements, value });
        Ok(BlockId(self.tree.blocks.len() as u32 - 1))
    }

    fn pats(&mut self, all: &'tcx [hir::Pat<'tcx>]) -> Converts<Vec<PatId>> {
        all.iter().map(|pat| self.pat(pat)).collect()
    }

    fn pat(&mut self, pat: &'tcx hir::Pat<'tcx>) -> Converts<PatId> {
        let new = match pat.kind {
            PatKind::Wild | PatKind::Missing => Pat::Wild,
            PatKind::Never => Pat::Never,
            PatKind::Binding(BindingMode(by_ref, mutability), id, _, inner) => {
                let mode = match by_ref {
                    ByRef::Yes(_, mutability) if mutability.is_mut() => Binding::RefMut,
                    ByRef::Yes(..) => Binding::Ref,
                    ByRef::No if mutability.is_mut() => Binding::MoveMut,
                    ByRef::No => Binding::Move,
                };
                Pat::Bind { local: self.local(id), mode, inner: inner.map(|inner| self.pat(inner)).transpose()? }
            }
            PatKind::Struct(ref path, fields, rest) => {
                let (shape, variant) = self.shape(path, pat.hir_id)?;
                let mut all = Vec::with_capacity(fields.len());
                for field in fields {
                    all.push((self.field_number(variant, field.ident)?, self.pat(field.pat)?));
                }
                Pat::Fields { shape, fields: all, is_open: rest.is_some() }
            }
            PatKind::TupleStruct(ref path, parts, gap) => {
                let (shape, variant) = self.shape(path, pat.hir_id)?;
                let skipped = variant.fields.len().checked_sub(parts.len()).ok_or("wrong number of fields")?;
                let gap = gap.as_opt_usize();
                let parts = self.pats(parts)?.into_iter().enumerate();
                let at = |n| if gap.is_some_and(|gap| n >= gap) { n + skipped } else { n };
                let fields = parts.map(|(n, part)| (at(n) as u32, part)).collect();
                Pat::Fields { shape, fields, is_open: gap.is_some() }
            }
            PatKind::Tuple(parts, gap) => Pat::Tuple { parts: self.pats(parts)?, gap: gap.as_opt_usize() },
            PatKind::Or(all) => Pat::Or(self.pats(all)?),
            PatKind::Ref(inner, hir::Pinnedness::Not, mutability) => Pat::Ref(self.pat(inner)?, mutability.is_mut()),
            PatKind::Expr(of) => match &of.kind {
                hir::PatExprKind::Lit { lit, negated } => Pat::Literal(self.literal(&lit.node)?, *negated),
                hir::PatExprKind::Path(path) => Pat::Path(self.path(path, of.hir_id)?),
            },
            PatKind::Range(from, to, _) => {
                let mut ends = [None, None];
                for (end, of) in ends.iter_mut().zip([from, to]) {
                    *end = match of.map(|of| (&of.kind, of.hir_id)) {
                        Some((hir::PatExprKind::Lit { lit, negated }, _)) => {
                            Some(End::Literal(self.literal(&lit.node)?, *negated))
                        }
                        Some((hir::PatExprKind::Path(path), id)) => Some(End::Path(self.path(path, id)?)),
                        None => None,
                    };
                }
                Pat::Range(ends)
            }
            PatKind::Slice(before, middle, after) => {
                let middle = match middle {
                    Some(hir::Pat { kind: PatKind::Wild, .. }) => Some(None),
                    Some(middle) => Some(Some(self.pat(middle)?)),
                    None => None,
                };
                Pat::Slice { before: self.pats(before)?, middle, after: self.pats(after)? }
            }
            _ => return Err("another pattern"),
        };
        self.tree.pats.push(new);
        self.pats.push(pat.hir_id);
        Ok(PatId(self.pats.len() as u32 - 1))
    }

    /// The generic arguments of a name whose item is not known, without lifetimes.
    fn written_args(&self, segment: &'tcx hir::PathSegment<'tcx>) -> Converts<Vec<Term>> {
        let mut all = Vec::new();
        for arg in segment.args().args {
            all.push(match arg {
                hir::GenericArg::Lifetime(_) => continue,
                hir::GenericArg::Type(ty) => self.written(ty.as_unambig_ty())?,
                hir::GenericArg::Const(value) => self.const_arg(value.as_unambig_ct(), None)?,
                hir::GenericArg::Infer(_) => self.hole(),
            });
        }
        Ok(all)
    }

    /// The arguments for the parameters that an item itself declares, added to those of the item around it. The `Self` of
    /// a trait may be there already, because `trait PartialEq<Rhs = Self>` refers to it.
    fn own_args(&self, of: DefId, segment: Option<&'tcx hir::PathSegment<'tcx>>, all: &mut Vec<Term>) -> Converts<()> {
        let tcx = self.tcx;
        let written = segment.map_or(&[][..], |segment| segment.args().args);
        let mut written = written.iter().filter(|arg| !matches!(arg, hir::GenericArg::Lifetime(_)));
        let is_open = segment.is_none_or(|segment| segment.infer_args);
        let generics = tcx.generics_of(of);
        let known = all.len() - generics.parent_count;
        for param in &generics.own_params[known..] {
            all.push(match param.kind {
                ty::GenericParamDefKind::Lifetime => self.items.with_types(|types| types.common.erased),
                _ if is_open || param.name == kw::SelfUpper => self.hole(),
                ty::GenericParamDefKind::Type { synthetic: true, .. } => self.hole(),
                _ => match written.next() {
                    Some(hir::GenericArg::Type(ty)) => self.written(ty.as_unambig_ty())?,
                    Some(hir::GenericArg::Const(value)) => self.const_arg(value.as_unambig_ct(), Some(param.def_id))?,
                    Some(_) => self.hole(),
                    None => match param.default_value(tcx).map(|value| value.instantiate_identity().skip_norm_wip()) {
                        Some(value) => {
                            let value = match value.kind() {
                                ty::GenericArgKind::Type(ty) => self.items.ty(ty, Aliases::Open),
                                ty::GenericArgKind::Const(value) => self.items.constant(value),
                                ty::GenericArgKind::Lifetime(_) => return Err("a lifetime by default"),
                            };
                            self.items.with_types(|types| types.instantiate(value, all))
                        }
                        None => self.hole(),
                    },
                },
            });
        }
        Ok(())
    }

    fn const_arg(&self, value: &'tcx hir::ConstArg<'tcx>, param: Option<DefId>) -> Converts<Term> {
        let tcx = self.tcx;
        match value.kind {
            hir::ConstArgKind::Infer(..) => Ok(self.hole()),
            hir::ConstArgKind::Path(QPath::Resolved(None, path)) => match path.res {
                Res::Def(DefKind::ConstParam, def) => {
                    let generics = tcx.generics_of(self.typeck.hir_owner.to_def_id());
                    let index =
                        generics.param_def_id_to_index(tcx, def).ok_or("a constant parameter of another item")?;
                    Ok(self.items.with_types(|types| types.leaf(Kind::Param, index)))
                }
                _ => Err("a constant as a generic argument"),
            },
            hir::ConstArgKind::Literal { lit: LitKind::Int(value, _), negated: false } => {
                let ty = param.map_or(tcx.types.usize, |param| tcx.type_of(param).skip_binder());
                let env = ty::TypingEnv::fully_monomorphized();
                Ok(self.items.constant(ty::Const::from_bits(tcx, value.get(), env, ty)))
            }
            hir::ConstArgKind::Anon(of) => {
                let kind = ty::AliasConstKind::Anon { def_id: of.def_id.to_def_id() };
                let args = ty::GenericArgs::identity_for_item(tcx, of.def_id);
                let value = ty::AliasConst::new(tcx, kind, args);
                Ok(self.items.constant(ty::Const::new_alias(tcx, ty::IsRigid::No, value)))
            }
            hir::ConstArgKind::Literal { lit: LitKind::Bool(value), .. } => {
                Ok(self.items.constant(ty::Const::from_bool(tcx, value)))
            }
            _ => Err("a constant as a generic argument"),
        }
    }

    /// A type as it is written, with holes for what is to be inferred.
    fn written(&self, ty: &'tcx hir::Ty<'tcx>) -> Converts<Term> {
        if !self.has_hole(ty) {
            let known = self.typeck.node_type_opt(ty.hir_id).ok_or("a type without a record")?;
            known.error_reported().map_err(|_| "a type that rustc rejects")?;
            return Ok(self.items.ty(known, Aliases::Rigid));
        }
        let make = |kind, data: bool, args: &[Term]| self.items.with_types(|types| types.make(kind, data.into(), args));
        Ok(match ty.kind {
            TyKind::Infer(()) => self.hole(),
            TyKind::Slice(of) => make(Kind::Slice, false, &[self.written(of)?]),
            TyKind::Array(of, count) => {
                let count = if let hir::ConstArgKind::Infer(..) = count.kind {
                    self.hole()
                } else {
                    let known = self.typeck.node_type_opt(ty.hir_id).map(|ty| ty.kind());
                    let Some(ty::Array(_, count)) = known else { return Err("an array without a record") };
                    count.error_reported().map_err(|_| "a length that rustc rejects")?;
                    self.items.constant(count)
                };
                make(Kind::Array, false, &[self.written(of)?, count])
            }
            TyKind::Ptr(to, mutability) => make(Kind::Ptr, mutability.is_mut(), &[self.written(to)?]),
            TyKind::Ref(_, to, mutability) => make(Kind::Ref, mutability.is_mut(), &[self.written(to)?]),
            TyKind::Tup(parts) => {
                let parts = parts.iter().map(|part| self.written(part)).collect::<Converts<Vec<_>>>()?;
                make(Kind::Tuple, false, &parts)
            }
            TyKind::FnPtr(of) => {
                let inputs = of.decl.inputs.iter().map(|ty| self.written(ty));
                let mut all = inputs.collect::<Converts<Vec<_>>>()?;
                all.push(match of.decl.output {
                    hir::FnRetTy::Return(ty) => self.written(ty)?,
                    hir::FnRetTy::DefaultReturn(_) => make(Kind::Tuple, false, &[]),
                });
                let sort = sort(of.abi, of.decl.c_variadic(), of.safety);
                self.items.with_types(|types| types.make(Kind::FnPtr, sort, &all))
            }
            TyKind::Path(QPath::Resolved(None, path)) => {
                let Res::Def(kind, def) = path.res else { return Err("another type with holes") };
                let mut args = Vec::new();
                self.own_args(def, path.segments.last(), &mut args)?;
                self.named_type(kind, def, &args)?
            }
            _ => return Err("another type with holes"),
        })
    }

    fn named_type(&self, kind: DefKind, def: DefId, args: &[Term]) -> Converts<Term> {
        match kind {
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                let def = self.items.def(def);
                Ok(self.items.with_types(|types| types.make(Kind::Adt, def.0, args)))
            }
            DefKind::TyAlias => {
                let of = self.tcx.type_of(def).instantiate_identity().skip_norm_wip();
                let of = self.items.ty(of, Aliases::Open);
                Ok(self.items.with_types(|types| types.instantiate(of, args)))
            }
            _ => Err("another type with holes"),
        }
    }

    /// Whether something in the type is left to inference.
    fn has_hole(&self, ty: &hir::Ty<'_>) -> bool {
        match &ty.kind {
            TyKind::Infer(()) => true,
            TyKind::Slice(of) | TyKind::Ptr(of, _) | TyKind::Ref(_, of, _) | TyKind::Pat(of, _) => self.has_hole(of),
            TyKind::Array(of, count) => matches!(count.kind, hir::ConstArgKind::Infer(..)) || self.has_hole(of),
            TyKind::Tup(parts) => parts.iter().any(|part| self.has_hole(part)),
            TyKind::FnPtr(of) => {
                let output = if let hir::FnRetTy::Return(ty) = of.decl.output { Some(ty) } else { None };
                of.decl.inputs.iter().chain(output).any(|ty| self.has_hole(ty))
            }
            TyKind::Path(QPath::TypeRelative(of, segment)) => self.has_hole(of) || self.args_have_hole(segment),
            TyKind::Path(QPath::Resolved(of, path)) => {
                let is_generic = match path.res {
                    Res::Def(DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::TyAlias, def) => {
                        let own = &self.tcx.generics_of(def).own_params;
                        own.iter().any(|param| !matches!(param.kind, ty::GenericParamDefKind::Lifetime))
                    }
                    _ => false,
                };
                let last = path.segments.last();
                of.is_some_and(|of| self.has_hole(of))
                    || is_generic && last.is_some_and(|last| last.infer_args)
                    || path.segments.iter().any(|segment| self.args_have_hole(segment))
            }
            TyKind::TraitObject(bounds, _) => bounds
                .iter()
                .any(|bound| bound.trait_ref.path.segments.iter().any(|segment| self.args_have_hole(segment))),
            _ => false,
        }
    }

    fn args_have_hole(&self, segment: &hir::PathSegment<'_>) -> bool {
        let args = segment.args();
        args.args.iter().any(|arg| match arg {
            hir::GenericArg::Type(ty) => self.has_hole(ty.as_unambig_ty()),
            hir::GenericArg::Infer(_) => true,
            _ => false,
        }) || args.constraints.iter().any(|of| match of.kind {
            hir::AssocItemConstraintKind::Equality { term: hir::Term::Ty(ty) } => self.has_hole(ty),
            _ => false,
        })
    }

    /// The type of a variant, with the generic arguments behind the variant or behind the enum.
    fn variant(&self, path: &'tcx hir::Path<'tcx>, variant: DefId) -> Converts<(Shape, &'tcx ty::VariantDef)> {
        let of = self.tcx.parent(variant);
        let adt = self.tcx.adt_def(of);
        let [.., before, last] = path.segments else {
            let mut args = Vec::new();
            self.own_args(of, path.segments.last(), &mut args)?;
            return self.shape_of(adt, adt.variant_index_with_id(variant).as_u32(), &args);
        };
        let mut args = Vec::new();
        self.own_args(of, Some(if last.args.is_some() { last } else { before }), &mut args)?;
        self.shape_of(adt, adt.variant_index_with_id(variant).as_u32(), &args)
    }

    fn shape_of(&self, adt: ty::AdtDef<'tcx>, variant: u32, args: &[Term]) -> Converts<(Shape, &'tcx ty::VariantDef)> {
        let ty = self.named_type(DefKind::Struct, adt.did(), args)?;
        Ok((Shape { ty, variant }, adt.variant(variant.into())))
    }

    /// A struct or variant by its type, which may be an alias.
    fn shape_from(&self, ty: Term, name: Option<Symbol>) -> Converts<(Shape, &'tcx ty::VariantDef)> {
        let (kind, def) = self.items.with_types(|types| (types.kind(ty), types.def(ty)));
        if kind != Kind::Adt {
            return Err("a path through an associated type");
        }
        let adt = self.tcx.adt_def(self.items.def_id(def));
        let variant = match name {
            Some(name) if adt.is_enum() => adt.variants().iter().position(|variant| variant.name == name),
            None if !adt.is_enum() => Some(0),
            _ => None,
        };
        let variant = variant.ok_or("a path through an associated type")? as u32;
        Ok((Shape { ty, variant }, adt.variant(variant.into())))
    }

    /// `Self`, as the type that an impl is for.
    fn self_type(&self, of: DefId) -> Term {
        self.items.ty(self.tcx.type_of(of).instantiate_identity().skip_norm_wip(), Aliases::Open)
    }

    fn shape(&self, path: &'tcx QPath<'tcx>, id: HirId) -> Converts<(Shape, &'tcx ty::VariantDef)> {
        match path {
            // `Self::Item { .. }` says exactly which struct it means, so nothing inferred gets in this way.
            QPath::TypeRelative(of, segment)
                if !self.has_hole(of)
                    && !self.args_have_hole(segment)
                    && let Some((DefKind::AssocTy, _)) = self.typeck.type_dependent_def(id) =>
            {
                let known = self.typeck.node_type_opt(id).ok_or("a type without a record")?;
                self.shape_from(self.items.ty(known, Aliases::Rigid), None)
            }
            QPath::Resolved(_, path) => self.shape_by_name(path),
            QPath::TypeRelative(of, segment) => self.shape_from(self.written(of)?, Some(segment.ident.name)),
        }
    }

    fn shape_by_name(&self, path: &'tcx hir::Path<'tcx>) -> Converts<(Shape, &'tcx ty::VariantDef)> {
        match path.res {
            Res::Def(DefKind::Variant, def) => self.variant(path, def),
            Res::Def(DefKind::Ctor(CtorOf::Variant, _), def) => self.variant(path, self.tcx.parent(def)),
            Res::Def(DefKind::Ctor(CtorOf::Struct, _), def) => {
                let def = self.tcx.parent(def);
                let mut args = Vec::new();
                self.own_args(def, path.segments.last(), &mut args)?;
                self.shape_of(self.tcx.adt_def(def), 0, &args)
            }
            Res::Def(kind @ (DefKind::Struct | DefKind::Union | DefKind::TyAlias), def) => {
                let mut args = Vec::new();
                self.own_args(def, path.segments.last(), &mut args)?;
                self.shape_from(self.named_type(kind, def, &args)?, None)
            }
            Res::SelfCtor(of) | Res::SelfTyAlias { alias_to: of, .. } => self.shape_from(self.self_type(of), None),
            _ => Err("another path to a struct"),
        }
    }

    /// The value of a tuple or unit variant.
    fn constructor(&self, (shape, variant): (Shape, &ty::VariantDef)) -> Converts<Path> {
        match variant.ctor {
            Some((CtorKind::Fn, def)) => {
                let args = self.items.with_types(|types| types.args(shape.ty));
                Ok(Path::Function(Named { def: self.items.def(def), args }))
            }
            Some((CtorKind::Const, _)) => Ok(Path::Unit(shape.ty)),
            None => Err("a struct as a value"),
        }
    }

    fn path(&mut self, path: &'tcx QPath<'tcx>, id: HirId) -> Converts<Path> {
        let (of, path) = match path {
            QPath::Resolved(of, path) => (of, path),
            QPath::TypeRelative(of, segment) => {
                let of = self.written(of)?;
                if let Ok(shape) = self.shape_from(of, Some(segment.ident.name)) {
                    return self.constructor(shape);
                }
                let name = self.items.name(segment.ident.name);
                let lookup = self.lookup(segment.ident.name, [id, segment.hir_id]);
                return Ok(Path::Member { of, name, args: self.written_args(segment)?, lookup });
            }
        };
        let mut args = Vec::new();
        let last = path.segments.last();
        match path.res {
            Res::Local(id) => Ok(Path::Local(self.local(id))),
            Res::SelfCtor(of) => self.constructor(self.shape_from(self.self_type(of), None)?),
            Res::Def(DefKind::Ctor(..), _) => self.constructor(self.shape_by_name(path)?),
            Res::Def(DefKind::ConstParam, def) => {
                let ty = self.tcx.type_of(def).instantiate_identity().skip_norm_wip();
                Ok(Path::Param(self.items.ty(ty, Aliases::Open)))
            }
            Res::Def(DefKind::Static { .. }, def) => Ok(Path::Static(self.items.def(def))),
            Res::Def(kind @ (DefKind::Fn | DefKind::Const), def) => {
                self.own_args(def, last, &mut args)?;
                let named = Named { def: self.items.def(def), args };
                Ok(if kind == DefKind::Fn { Path::Function(named) } else { Path::Value(named) })
            }
            Res::Def(kind @ (DefKind::AssocFn | DefKind::AssocConst), def) => {
                let parent = self.tcx.parent(def);
                if let DefKind::Trait = self.tcx.def_kind(parent) {
                    let before = path.segments.len().checked_sub(2).map(|n| &path.segments[n]);
                    if let Some(of) = of {
                        args.push(self.written(of)?);
                    }
                    self.own_args(parent, before, &mut args)?;
                } else {
                    // Only the compiler names such an item, as for `a..=b`.
                    self.own_args(parent, None, &mut args)?;
                }
                self.own_args(def, last, &mut args)?;
                let named = Named { def: self.items.def(def), args };
                Ok(if kind == DefKind::AssocFn { Path::Function(named) } else { Path::Value(named) })
            }
            _ => Err("another path"),
        }
    }

    /// The name of a field, and its number if it is one of a tuple.
    fn field_name(&self, name: Ident) -> (Name, u32) {
        (self.items.name(name.name), name.name.as_str().parse().unwrap_or(u32::MAX))
    }

    /// Two fields may have the same name if a macro has written one of them.
    fn field_number(&self, variant: &ty::VariantDef, name: Ident) -> Converts<u32> {
        let tcx = self.tcx;
        let is_it = |field: &ty::FieldDef| tcx.hygienic_eq(name, field.ident(tcx), variant.def_id);
        variant.fields.iter().position(is_it).map(|n| n as u32).ok_or("no such field")
    }
}

fn binary(operator: BinOpKind) -> Binary {
    match operator {
        BinOpKind::Add => Binary::Add,
        BinOpKind::Sub => Binary::Sub,
        BinOpKind::Mul => Binary::Mul,
        BinOpKind::Div => Binary::Div,
        BinOpKind::Rem => Binary::Rem,
        BinOpKind::And => Binary::And,
        BinOpKind::Or => Binary::Or,
        BinOpKind::BitXor => Binary::BitXor,
        BinOpKind::BitAnd => Binary::BitAnd,
        BinOpKind::BitOr => Binary::BitOr,
        BinOpKind::Shl => Binary::Shl,
        BinOpKind::Shr => Binary::Shr,
        BinOpKind::Eq => Binary::Eq,
        BinOpKind::Lt => Binary::Lt,
        BinOpKind::Le => Binary::Le,
        BinOpKind::Ne => Binary::Ne,
        BinOpKind::Ge => Binary::Ge,
        BinOpKind::Gt => Binary::Gt,
    }
}
