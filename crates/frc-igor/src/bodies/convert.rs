//! From rustc's THIR to the tree that Custody builds bodies from.
//!
//! THIR has an expression of its own for everything that type checking added. The tree does not: adjustments stand beside
//! an expression there, as type checking leaves them, so this takes them off again. It also resolves constants in
//! patterns, because rustc has done that in THIR.

use frc_custody::body::{self, Constant, Step, Variance};
use frc_custody::build::Types;
use frc_custody::build::tree::{
    Adjust, Adjustment, Arm, Block, BlockId, Borrowing, Callee, Capture, CaptureStep, Casting, Compare, Expr, ExprId,
    Interval, IntervalId, Kind, Known, KnownId, List, Look, MOST_ADJUSTMENTS, Operator, Parameter, Pat, PatId, PatKind,
    Statement, Tree, Var, Written,
};
use rustc_abi::FieldIdx;
use rustc_attr_ir::find_attr;
use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def::{CtorKind, DefKind, Res};
use rustc_hir::def_id::LocalDefId;
use rustc_hir::{self as hir, HirId, ItemLocalId, MatchSource};
use rustc_middle::hir::place::{Place as HirPlace, PlaceBase, ProjectionKind};
use rustc_middle::middle::region;
use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::{self, BinOp, BorrowKind, ConstValue, FakeReadCause, PlaceTy, UnOp};
use rustc_middle::thir::{self, BodyTy, ExprKind, LogicalOp, PatRangeBoundary, StmtKind, Thir};
use rustc_middle::ty::adjustment::{self, AutoBorrow, DerefAdjustKind};
use rustc_middle::ty::cast::mir_cast_kind;
use rustc_middle::ty::consts::lit_to_mir_constant;
use rustc_middle::ty::{self, CanonicalUserType, LitToConstInput, Ty, TyCtxt};
use rustc_span::{Span, sym};

use super::table::{self, Table};

/// If it cannot be done, why not.
pub type Result<T> = std::result::Result<T, String>;

struct Converter<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    results: &'tcx ty::TypeckResults<'tcx>,
    thir: &'a Thir<'tcx>,
    table: &'a mut Table<'tcx>,
    tree: &'a mut Tree,
    origins: Origins<'tcx>,
    vars: FxHashMap<HirId, Var>,
    /// Loops and blocks, by the scope that `break` and `continue` name.
    targets: FxHashMap<ItemLocalId, ExprId>,
}

/// Which things in THIR became which patterns and `match` expressions of the tree, and where the program has them.
#[derive(Default)]
pub struct Origins<'tcx> {
    pub pats: FxHashMap<*const thir::Pat<'tcx>, PatId>,
    /// By [`PatId`].
    pub places: Vec<Span>,
    /// With the code and the place of the error if a value is left over.
    pub matches: FxHashMap<thir::ExprId, (ExprId, &'static str, Span)>,
    /// For the pattern of a `let`, the place of the message that it always fits.
    pub lets: FxHashMap<PatId, Span>,
}

fn left_out<T>(why: &str) -> Result<T> {
    Err(why.to_owned())
}

/// Appends to one of the lists of the tree.
fn list<T>(all: &mut Vec<T>, items: impl IntoIterator<Item = T>) -> List {
    let first = all.len() as u32;
    all.extend(items);
    List { first, len: all.len() as u32 - first }
}

pub fn variance(variance: ty::Variance) -> Variance {
    match variance {
        ty::Covariant => Variance::Covariant,
        ty::Contravariant => Variance::Contravariant,
        ty::Invariant => Variance::Invariant,
        ty::Bivariant => Variance::Bivariant,
    }
}

fn borrowing(kind: BorrowKind) -> Result<Borrowing> {
    Ok(match kind {
        BorrowKind::Shared => Borrowing::Shared,
        BorrowKind::Mut { kind: mir::MutBorrowKind::Default } => Borrowing::Unique,
        BorrowKind::Mut { kind: mir::MutBorrowKind::TwoPhaseBorrow } => Borrowing::TwoPhase,
        BorrowKind::Mut { kind: mir::MutBorrowKind::ClosureCapture } => Borrowing::Captured,
        BorrowKind::Fake(_) => return left_out("a borrow that no program can write"),
    })
}

pub fn operator(operator: BinOp) -> Result<Operator> {
    Ok(match operator {
        BinOp::Add => Operator::Add,
        BinOp::Sub => Operator::Sub,
        BinOp::Mul => Operator::Mul,
        BinOp::AddWithOverflow => Operator::AddFlagged,
        BinOp::SubWithOverflow => Operator::SubFlagged,
        BinOp::MulWithOverflow => Operator::MulFlagged,
        BinOp::Div => Operator::Div,
        BinOp::Rem => Operator::Rem,
        BinOp::BitXor => Operator::BitXor,
        BinOp::BitAnd => Operator::BitAnd,
        BinOp::BitOr => Operator::BitOr,
        BinOp::Shl => Operator::Shl,
        BinOp::Shr => Operator::Shr,
        BinOp::Eq => Operator::Equal,
        BinOp::Lt => Operator::Less,
        BinOp::Le => Operator::LessEqual,
        BinOp::Ne => Operator::NotEqual,
        BinOp::Ge => Operator::GreaterEqual,
        BinOp::Gt => Operator::Greater,
        BinOp::AddUnchecked
        | BinOp::SubUnchecked
        | BinOp::MulUnchecked
        | BinOp::ShlUnchecked
        | BinOp::ShrUnchecked
        | BinOp::Cmp
        | BinOp::Offset => return left_out("an operator that no program can write"),
    })
}

/// Fills an empty tree with a body.
pub fn convert<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    (thir, value): (&Thir<'tcx>, thir::ExprId),
    table: &mut Table<'tcx>,
    tree: &mut Tree,
) -> Result<Origins<'tcx>> {
    let results = tcx.typeck(def);
    let (vars, targets) = (FxHashMap::default(), FxHashMap::default());
    let origins = Origins::default();
    let mut converter = Converter { tcx, def, results, thir, table, tree, origins, vars, targets };
    converter.body(value)?;
    Ok(converter.origins)
}

impl<'tcx> Converter<'_, 'tcx> {
    fn body(&mut self, value: thir::ExprId) -> Result<()> {
        let (tcx, thir) = (self.tcx, self.thir);
        let owner = tcx.local_def_id_to_hir_id(self.def);
        let kind = tcx.hir_body_owner_kind(self.def);
        self.tree.is_coroutine = tcx.is_coroutine(self.def.to_def_id());
        if find_attr!(tcx, owner, CustomMir(..)) {
            return left_out("MIR that the program wrote itself");
        }
        self.tree.checks_overflow = find_attr!(tcx, owner, RustcInheritOverflowChecks)
            || tcx.sess.overflow_checks()
            || !kind.is_fn_or_closure();
        self.tree.has_unsized_arguments = tcx.features().unsized_fn_params();
        let result = match thir.body_type {
            BodyTy::Fn(signature) => signature.output(),
            BodyTy::Const(ty) => ty,
            BodyTy::GlobalAsm(_) => return left_out("inline assembly"),
        };
        self.tree.is_function = matches!(thir.body_type, BodyTy::Fn(_));
        self.tree.result = self.table.number(result);
        self.tree.captured = List::default();
        self.tree.is_captured_by_reference = false;
        if tcx.is_closure_like(self.def.to_def_id()) {
            let captured = match self.results.node_type(owner).kind() {
                ty::Closure(_, args) => args.as_closure().upvar_tys(),
                ty::Coroutine(_, args) => args.as_coroutine().upvar_tys(),
                ty::CoroutineClosure(_, args) => args.as_coroutine_closure().upvar_tys(),
                _ => return left_out("a closure with another type"),
            };
            self.tree.captured = self.captures(self.def, captured)?;
            let environment = thir.params.iter().next().expect("a closure gets itself");
            self.tree.is_captured_by_reference = environment.ty.is_ref();
        }
        for parameter in &thir.params {
            let ty = self.table.number(parameter.ty);
            let pat = parameter.pat.as_ref().map(|pat| self.pat(pat)).transpose()?;
            self.tree.parameters.push(Parameter { ty, pat });
        }
        self.tree.value = self.expr(value)?;
        self.tree.vars = self.vars.len() as u32;
        Ok(())
    }

    fn var(&mut self, id: HirId) -> Var {
        let next = Var(self.vars.len() as u32);
        let var = *self.vars.entry(id).or_insert(next);
        if var == next {
            // Its pattern says what it is called. No pattern of this body declares those of a function around a closure.
            self.tree.names.push(sym::empty.as_u32());
        }
        var
    }

    fn written(&mut self, written: &Option<Box<CanonicalUserType<'tcx>>>, inferred: Ty<'tcx>) -> Option<u32> {
        written.as_ref().map(|written| self.table.written(written, inferred))
    }

    // Expressions.

    fn is_scope(&self, id: thir::ExprId) -> bool {
        matches!(self.thir.exprs[id].kind, ExprKind::Scope { .. })
    }

    /// Converts an expression with everything around it.
    fn expr(&mut self, id: thir::ExprId) -> Result<ExprId> {
        let thir = self.thir;
        let own = ExprId(self.tree.exprs.len() as u32);
        let nothing = Kind::Tuple(List::default());
        self.tree.exprs.push(Expr { kind: nothing, ty: body::Ty(0), adjustments: List::default() });
        let (mut inner, mut origin) = (id, None);
        let mut adjustments = Vec::new();
        if let ExprKind::Scope { value, hir_id, .. } = thir.exprs[id].kind {
            let hir = self.tcx.hir_expect_expr(hir_id);
            (inner, origin) = (value, Some(hir));
            for adjustment in self.results.expr_adjustments(hir).iter().rev() {
                if matches!(adjustment.kind, adjustment::Adjust::NeverToAny) && adjustment.target.is_never() {
                    continue;
                }
                let (kind, below) = self.adjustment(adjustment, inner)?;
                adjustments.push(Adjustment { kind, ty: self.table.number(thir.exprs[inner].ty) });
                inner = below;
            }
        }
        if adjustments.len() > MOST_ADJUSTMENTS {
            return left_out("too many adjustments");
        }
        let ty = self.table.number(thir.exprs[inner].ty);
        let kind = self.kind(own, inner, origin)?;
        let adjustments = list(&mut self.tree.adjustments, adjustments.into_iter().rev());
        self.tree.exprs[own.index()] = Expr { kind, ty, adjustments };
        Ok(own)
    }

    /// Takes one adjustment off, and returns it with the expression below.
    fn adjustment(
        &mut self,
        adjustment: &adjustment::Adjustment<'tcx>,
        id: thir::ExprId,
    ) -> Result<(Adjust, thir::ExprId)> {
        let exprs = &self.thir.exprs;
        let unexpected = || left_out("an adjustment that is not in THIR as expected");
        Ok(match (adjustment.kind.clone(), &exprs[id].kind) {
            (adjustment::Adjust::NeverToAny, &ExprKind::NeverToAny { source }) => (Adjust::NeverToAny, source),
            (adjustment::Adjust::Deref(DerefAdjustKind::Builtin), &ExprKind::Deref { arg }) => (Adjust::Deref, arg),
            (adjustment::Adjust::Deref(DerefAdjustKind::Overloaded(how)), &ExprKind::Deref { arg }) => {
                let ExprKind::Call { fun, args, .. } = &exprs[arg].kind else { return unexpected() };
                let &[argument] = &args[..] else { return unexpected() };
                let ExprKind::Borrow { arg: below, .. } = exprs[argument].kind else { return unexpected() };
                let (callee, _) = self.constant(*fun)?;
                let is_mutable = how.mutbl.is_mut();
                let (argument, reference) = (self.table.number(exprs[argument].ty), self.table.number(exprs[arg].ty));
                (Adjust::Overloaded { callee, is_mutable, argument, reference }, below)
            }
            (adjustment::Adjust::Borrow(AutoBorrow::Ref(_)), &ExprKind::Borrow { borrow_kind, arg }) => {
                (Adjust::Borrow(borrowing(borrow_kind)?), arg)
            }
            (adjustment::Adjust::Borrow(AutoBorrow::RawPtr(_)), &ExprKind::RawBorrow { mutability, arg }) => {
                (Adjust::RawBorrow(mutability.is_mut()), arg)
            }
            (adjustment::Adjust::Pointer(_), &ExprKind::PointerCoercion { cast, source, .. }) => {
                (Adjust::Pointer(table::pointer(cast)), source)
            }
            (adjustment::Adjust::Deref(DerefAdjustKind::Pin) | adjustment::Adjust::Borrow(AutoBorrow::Pin(_)), _) => {
                return left_out("a pinned borrow");
            }
            (adjustment::Adjust::GenericReborrow(_), _) => return left_out("a reborrow through a trait"),
            _ => return unexpected(),
        })
    }

    fn exprs(&mut self, ids: &[thir::ExprId]) -> Result<List> {
        let values = ids.iter().map(|&id| self.expr(id)).collect::<Result<Vec<_>>>()?;
        Ok(list(&mut self.tree.values, values))
    }

    /// `own` is the number that the expression has in the tree. `origin` is what the program wrote, if it did.
    fn kind(&mut self, own: ExprId, id: thir::ExprId, origin: Option<&'tcx hir::Expr<'tcx>>) -> Result<Kind> {
        let (tcx, thir) = (self.tcx, self.thir);
        let thir::Expr { ref kind, ty, .. } = thir.exprs[id];
        Ok(match *kind {
            ExprKind::Literal { .. }
            | ExprKind::NonHirLiteral { .. }
            | ExprKind::ZstLiteral { .. }
            | ExprKind::NamedConst { .. }
            | ExprKind::ConstParam { .. }
            | ExprKind::ConstBlock { .. } => {
                let (constant, written) = self.constant(id)?;
                Kind::Constant(constant, written)
            }
            ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. } => Kind::Variable(self.var(id.0)),
            ExprKind::Call { fun, ref args, .. } => self.call(fun, args, origin)?,
            ExprKind::Deref { arg } if self.is_scope(arg) => Kind::Deref(self.expr(arg)?),
            ExprKind::Deref { arg } => {
                let address = &thir.exprs[arg];
                match address.kind {
                    ExprKind::StaticRef { .. } => {
                        let (constant, _) = self.constant(arg)?;
                        Kind::Static(constant, self.table.number(address.ty))
                    }
                    ExprKind::ThreadLocalRef(_) => Kind::ThreadLocal(self.table.number(address.ty)),
                    ExprKind::Call { fun, ref args, .. } => {
                        let (callee, _) = self.constant(fun)?;
                        let arguments = self.exprs(args)?;
                        Kind::Overloaded { callee, arguments, reference: self.table.number(address.ty) }
                    }
                    _ => return left_out("a dereference that is not in THIR as expected"),
                }
            }
            ExprKind::Adt(ref adt) => self.structure(adt, ty, origin)?,
            ExprKind::Tuple { ref fields } => Kind::Tuple(self.exprs(fields)?),
            ExprKind::Array { ref fields } => Kind::Array(self.exprs(fields)?),
            ExprKind::Repeat { value, count } => {
                let is_empty = count.try_to_target_usize(tcx) == Some(0);
                Kind::Repeat { value: self.expr(value)?, is_empty }
            }
            ExprKind::Unary { op, arg } => {
                let operator = match op {
                    UnOp::Not => Operator::Not,
                    UnOp::Neg => Operator::Negate,
                    UnOp::PtrMetadata => return left_out("an operator that no program can write"),
                };
                Kind::Unary(operator, self.expr(arg)?)
            }
            ExprKind::Binary { op: BinOp::Add, lhs, rhs } if !self.is_scope(lhs) => {
                Kind::AddOffsets(self.expr(lhs)?, self.expr(rhs)?)
            }
            ExprKind::Binary { op, lhs, rhs } => Kind::Binary(operator(op)?, self.expr(lhs)?, self.expr(rhs)?),
            ExprKind::LogicalOp { op, lhs, rhs } => {
                let is_and = matches!(op, LogicalOp::And);
                Kind::Logical { is_and, left: self.expr(lhs)?, right: self.expr(rhs)? }
            }
            ExprKind::Assign { lhs, rhs } => Kind::Assign(self.expr(lhs)?, self.expr(rhs)?),
            ExprKind::AssignOp { op, lhs, rhs } => {
                Kind::AssignOperator(operator(op.into())?, self.expr(lhs)?, self.expr(rhs)?)
            }
            ExprKind::Cast { source } => {
                let from = thir.exprs[source].ty;
                let casting = match from.kind() {
                    ty::Adt(adt, _) if adt.is_enum() => {
                        let from = self.table.number(from);
                        let discriminant = self.table.discriminant(from);
                        let number = self.table.type_of(discriminant);
                        Casting::Enum(table::cast(mir_cast_kind(number, ty)), discriminant)
                    }
                    _ => Casting::Plain(table::cast(mir_cast_kind(from, ty))),
                };
                Kind::Cast(casting, self.expr(source)?, None)
            }
            ExprKind::PointerCoercion { cast, source, .. } => {
                Kind::Cast(Casting::Plain(table::pointer(cast)), self.expr(source)?, None)
            }
            ExprKind::ValueExpr { source } => match origin.map(|origin| &origin.kind) {
                Some(hir::ExprKind::DropTemps(_)) => Kind::Group(self.expr(source)?),
                Some(hir::ExprKind::Cast(..)) => Kind::Cast(Casting::Coercion, self.expr(source)?, None),
                _ => return left_out("a value that is not in THIR as expected"),
            },
            ExprKind::ValueTypeAscription { source, ref user_ty, .. } if !self.is_scope(source) => {
                let written = self.written(user_ty, ty);
                match self.kind(own, source, origin)? {
                    Kind::Cast(casting, on, None) => Kind::Cast(casting, on, written),
                    _ => return left_out("a type ascription"),
                }
            }
            ExprKind::Borrow { borrow_kind, arg } => Kind::Borrow(borrowing(borrow_kind)?, self.expr(arg)?),
            ExprKind::RawBorrow { mutability, arg } => Kind::RawBorrow(mutability.is_mut(), self.expr(arg)?),
            ExprKind::Let { expr, ref pat } => {
                let value = self.expr(expr)?;
                let pat = self.pat(pat)?;
                self.origins.lets.insert(pat, thir.exprs[id].span);
                Kind::Let(pat, value)
            }
            ExprKind::If { if_then_scope, cond, then, else_opt } => Kind::If {
                condition: self.expr(cond)?,
                then: self.expr(then)?,
                otherwise: else_opt.map(|otherwise| self.expr(otherwise)).transpose()?,
                ends_early: if_then_scope.data == region::ScopeData::IfThenRescope,
            },
            ExprKind::Loop { body } => {
                let origin = origin.expect("the program wrote every loop");
                self.targets.insert(origin.hir_id.local_id, own);
                let ExprKind::Block { block } = thir.exprs[body].kind else {
                    return left_out("a loop that is not in THIR as expected");
                };
                Kind::Loop(self.block(block)?)
            }
            ExprKind::Match { scrutinee, ref arms, match_source } => {
                let is_quiet = match match_source {
                    MatchSource::ForLoopDesugar => arms.len() == 1,
                    MatchSource::AwaitDesugar | MatchSource::TryDesugar(_) => true,
                    MatchSource::Normal | MatchSource::Postfix | MatchSource::FormatArgs => false,
                };
                let (code, place) = match (match_source, &arms[..]) {
                    // The second arm is `Some(pattern of the loop)`.
                    (MatchSource::ForLoopDesugar, &[_, some]) => match &thir.arms[some].pattern.kind {
                        thir::PatKind::Variant { subpatterns, .. } => ("E0005", subpatterns[0].pattern.span),
                        _ => return left_out("a loop that is not in THIR as expected"),
                    },
                    _ => ("E0004", thir.exprs[scrutinee].span),
                };
                self.origins.matches.insert(id, (own, code, place));
                let value = self.expr(scrutinee)?;
                let arms = arms.iter().map(|&arm| self.arm(arm)).collect::<Result<Vec<_>>>()?;
                Kind::Match { value, arms: list(&mut self.tree.arms, arms), is_quiet }
            }
            ExprKind::Block { block } => {
                self.targets.insert(thir.blocks[block].region_scope.local_id, own);
                Kind::Block(self.block(block)?)
            }
            ExprKind::Field { lhs, name, .. } => Kind::Field(self.expr(lhs)?, name.as_u32()),
            ExprKind::Index { lhs, index } => Kind::Index(self.expr(lhs)?, self.expr(index)?),
            ExprKind::Break { label, value } => {
                let target = self.targets[&label.local_id];
                Kind::Break(target, value.map(|value| self.expr(value)).transpose()?)
            }
            ExprKind::Continue { label } => Kind::Continue(self.targets[&label.local_id]),
            ExprKind::Return { value } => Kind::Return(value.map(|value| self.expr(value)).transpose()?),
            ExprKind::Closure(ref closure) => {
                let captures = self.captures(closure.closure_id, closure.args.upvar_tys())?;
                let looks = self.looks(closure.closure_id)?;
                Kind::Closure { body: closure.closure_id.local_def_index.as_u32(), captures, looks }
            }
            ExprKind::Scope { .. } | ExprKind::NeverToAny { .. } => {
                return left_out("an expression that is not in THIR as expected");
            }
            ExprKind::StaticRef { .. } | ExprKind::ThreadLocalRef(_) => {
                return left_out("an address that is not in THIR as expected");
            }
            ExprKind::ByUse { .. } => return left_out("`.use`"),
            ExprKind::LoopMatch { .. } | ExprKind::ConstContinue { .. } => return left_out("`#[loop_match]`"),
            ExprKind::Become { .. } => return left_out("a tail call"),
            ExprKind::PlaceTypeAscription { .. } | ExprKind::ValueTypeAscription { .. } => {
                return left_out("a type ascription");
            }
            ExprKind::PlaceUnwrapUnsafeBinder { .. }
            | ExprKind::ValueUnwrapUnsafeBinder { .. }
            | ExprKind::WrapUnsafeBinder { .. } => return left_out("an unsafe binder"),
            ExprKind::InlineAsm(_) => return left_out("inline assembly"),
            ExprKind::Yield { value } => Kind::Yield(self.expr(value)?),
            ExprKind::Reborrow { .. } => return left_out("a reborrow through a trait"),
            ExprKind::ViewProjection { .. } => return left_out("a view"),
        })
    }

    /// See `as_constant_inner` in `compiler/rustc_mir_build/src/builder/expr/as_constant.rs`.
    fn constant(&mut self, id: thir::ExprId) -> Result<(Constant, Option<u32>)> {
        let (tcx, thir) = (self.tcx, self.thir);
        let thir::Expr { ref kind, ty, .. } = thir.exprs[id];
        let none = None;
        let (constant, written) = match *kind {
            ExprKind::Literal { lit, neg } => {
                (lit_to_mir_constant(tcx, LitToConstInput { lit: lit.node, ty: Some(ty), neg }), &none)
            }
            ExprKind::NonHirLiteral { lit, ref user_ty } => {
                (mir::Const::Val(ConstValue::Scalar(Scalar::Int(lit)), ty), user_ty)
            }
            ExprKind::ZstLiteral { ref user_ty } => (mir::Const::zero_sized(ty), user_ty),
            ExprKind::NamedConst { def_id, args, ref user_ty } => {
                (mir::Const::Unevaluated(mir::UnevaluatedConst::new(def_id, args), ty), user_ty)
            }
            ExprKind::ConstParam { param, .. } => (mir::Const::Ty(ty, ty::Const::new_param(tcx, param)), &none),
            ExprKind::ConstBlock { did, args } => {
                (mir::Const::Unevaluated(mir::UnevaluatedConst::new(did, args), ty), &none)
            }
            ExprKind::StaticRef { alloc_id, ty, def_id } => {
                let constant = match def_id.as_local().map_or(Ok(()), |def| tcx.check_well_formed(def)) {
                    Ok(()) => mir::Const::Val(ConstValue::Scalar(Scalar::from_pointer(alloc_id.into(), &tcx)), ty),
                    Err(told) => mir::Const::Ty(ty, ty::Const::new_error(tcx, told)),
                };
                (constant, &none)
            }
            _ => return left_out("a constant that is not in THIR as expected"),
        };
        Ok((self.table.constant(constant), self.written(written, ty)))
    }

    fn call(&mut self, fun: thir::ExprId, args: &[thir::ExprId], origin: Option<&hir::Expr<'tcx>>) -> Result<Kind> {
        let thir = self.thir;
        if let Some(origin) = origin
            && self.results.is_splatted_call(origin)
        {
            return left_out("a call with splatted arguments");
        }
        if let ty::FnDef(item, _) = thir.exprs[fun].ty.kind()
            && let Some(intrinsic) = self.tcx.intrinsic(item)
            && let ty::Intrinsic::Rustc(name @ (sym::write_via_move | sym::write_box_via_move)) = intrinsic.name
        {
            let &[pointer, value] = args else { return left_out("a call that is not in THIR as expected") };
            let is_box = name == sym::write_box_via_move;
            let fields = is_box.then(|| {
                // A box of a `MaybeUninit`, whose field 1 is a `ManuallyDrop`, whose field 0 is the value.
                let mut ty = thir.exprs[pointer].ty.builtin_deref(true).expect("a box points to something");
                let mut field = |number| {
                    ty = PlaceTy::field_ty(self.tcx, ty, None, FieldIdx::from_u32(number)).skip_norm_wip();
                    Step::Field(number, self.table.number(ty))
                };
                (field(1), field(0))
            });
            return Ok(Kind::Write { pointer: self.expr(pointer)?, value: self.expr(value)?, fields });
        }
        if let Some(origin) = origin
            && matches!(origin.kind, hir::ExprKind::Call(..))
            && self.results.is_method_call(origin)
        {
            let (callee, _) = self.constant(fun)?;
            let &[on, tuple] = args else { return left_out("a call that is not in THIR as expected") };
            let thir::Expr { kind: ExprKind::Tuple { ref fields }, ty, .. } = thir.exprs[tuple] else {
                return left_out("a call that is not in THIR as expected");
            };
            let on = self.expr(on)?;
            return Ok(Kind::CallValue { callee, on, arguments: self.exprs(fields)?, tuple: self.table.number(ty) });
        }
        let callee = if self.is_scope(fun) {
            Callee::Value(self.expr(fun)?)
        } else {
            let (callee, written) = self.constant(fun)?;
            Callee::Named(callee, written)
        };
        Ok(Kind::Call(callee, self.exprs(args)?))
    }

    fn structure(&mut self, adt: &thir::AdtExpr<'tcx>, ty: Ty<'tcx>, origin: Option<&hir::Expr<'tcx>>) -> Result<Kind> {
        let mut fields = Vec::with_capacity(adt.fields.len());
        for field in &adt.fields {
            fields.push((field.name.as_u32(), self.expr(field.expr)?));
        }
        let (base, types) = match &adt.base {
            thir::AdtExprBase::None => (None, List::default()),
            thir::AdtExprBase::Base(base) => {
                let types: Vec<_> = base.field_types.iter().map(|&ty| self.table.number(ty)).collect();
                (Some(self.expr(base.base)?), list(&mut self.tree.types, types))
            }
            thir::AdtExprBase::DefaultFields(_) => return left_out("a struct with default fields"),
        };
        // See `resolve_expr` in `compiler/rustc_hir_analysis/src/check/region.rs`.
        let extends = match origin.map(|origin| &origin.kind) {
            Some(hir::ExprKind::Call(callee, _)) => match callee.kind {
                hir::ExprKind::Path(hir::QPath::Resolved(None, path)) => {
                    matches!(path.res, Res::SelfCtor(_) | Res::Def(DefKind::Ctor(_, CtorKind::Fn), _))
                }
                _ => false,
            },
            Some(hir::ExprKind::Struct(..) | hir::ExprKind::Path(_)) => true,
            _ => return left_out("a pinned borrow"),
        };
        Ok(Kind::Struct {
            variant: adt.variant_index.as_u32(),
            fields: list(&mut self.tree.fields, fields),
            base,
            types,
            written: self.written(&adt.user_ty, ty),
            is_union: adt.adt_def.is_union(),
            extends,
        })
    }

    fn block(&mut self, id: thir::BlockId) -> Result<BlockId> {
        let thir = self.thir;
        let block = &thir.blocks[id];
        let mut statements = Vec::with_capacity(block.stmts.len());
        for &statement in &block.stmts {
            statements.push(match &thir.stmts[statement].kind {
                &StmtKind::Expr { expr, .. } => Statement::Expr(self.expr(expr)?),
                StmtKind::Let { pattern, initializer, else_block, hir_id, span, .. } => {
                    let hir::Node::LetStmt(origin) = self.tcx.hir_node(*hir_id) else {
                        return left_out("a `let` that is not in THIR as expected");
                    };
                    let pat = self.pat(pattern)?;
                    let mut place = *span;
                    if else_block.is_some() && !place.from_expansion() {
                        // Like `check_let` in rustc: the word behind, which is `else`.
                        let map = self.tcx.sess.source_map();
                        let behind = map.span_extend_while_whitespace(place).hi();
                        place = map.span_until_whitespace(map.span_extend_to_line(place).with_lo(behind));
                    }
                    self.origins.lets.insert(pat, place);
                    Statement::Let {
                        otherwise: else_block.map(|otherwise| self.block(otherwise)).transpose()?,
                        pat,
                        value: initializer.map(|value| self.expr(value)).transpose()?,
                        is_super: origin.super_.is_some(),
                    }
                }
            });
        }
        let value = block.expr.map(|value| self.expr(value)).transpose()?;
        let block = Block {
            statements: list(&mut self.tree.statements, statements),
            value,
            is_target: block.targeted_by_break,
            ends_early: block.span.at_least_rust_2024(),
        };
        self.tree.blocks.push(block);
        Ok(BlockId(self.tree.blocks.len() as u32 - 1))
    }

    fn arm(&mut self, id: thir::ArmId) -> Result<Arm> {
        let arm = &self.thir.arms[id];
        Ok(Arm {
            pat: self.pat(&arm.pattern)?,
            guard: arm.guard.map(|guard| self.expr(guard)).transpose()?,
            body: self.expr(arm.body)?,
        })
    }

    // Closures.

    /// The variable and the steps of a captured place, and its type.
    fn captured(&mut self, place: &HirPlace<'tcx>) -> Result<(Var, List, Ty<'tcx>)> {
        let PlaceBase::Upvar(upvar) = place.base else {
            return left_out("a capture of something else than a variable");
        };
        let mut ty = place.base_ty;
        let mut steps = Vec::with_capacity(place.projections.len());
        for projection in &place.projections {
            steps.push(match projection.kind {
                ProjectionKind::Deref => CaptureStep::Deref,
                ProjectionKind::Field(field, variant) => CaptureStep::Field {
                    variant: ty.ty_adt_def().is_some_and(|adt| adt.is_enum()).then(|| variant.as_u32()),
                    field: field.as_u32(),
                    ty: self.table.number(projection.ty),
                },
                ProjectionKind::Index | ProjectionKind::Subslice => continue,
                ProjectionKind::OpaqueCast => return left_out("a capture through an opaque type"),
                ProjectionKind::UnwrapUnsafeBinder => return left_out("an unsafe binder"),
            });
            ty = projection.ty;
        }
        Ok((self.var(upvar.var_path.hir_id), list(&mut self.tree.capture_steps, steps), ty))
    }

    fn captures(&mut self, closure: LocalDefId, types: &[Ty<'tcx>]) -> Result<List> {
        let mut captures = Vec::with_capacity(types.len());
        for (captured, &upvar) in self.tcx.closure_captures(closure).iter().zip(types) {
            let (var, steps, ty) = self.captured(&captured.place)?;
            let borrow = match captured.info.capture_kind {
                ty::UpvarCapture::ByValue => None,
                ty::UpvarCapture::ByUse => return left_out("`.use`"),
                ty::UpvarCapture::ByRef(kind) => {
                    let kind = match kind {
                        ty::BorrowKind::Immutable => Borrowing::Shared,
                        ty::BorrowKind::UniqueImmutable => Borrowing::Captured,
                        ty::BorrowKind::Mutable => Borrowing::Unique,
                    };
                    Some((kind, self.table.number(upvar)))
                }
            };
            let is_mutable = captured.mutability.is_mut();
            captures.push(Capture { var, steps, ty: self.table.number(ty), borrow, is_mutable });
        }
        Ok(list(&mut self.tree.captures, captures))
    }

    fn looks(&mut self, closure: LocalDefId) -> Result<List> {
        let mut looks = Vec::new();
        for (place, cause, _) in self.results.closure_fake_reads.get(&closure).into_iter().flatten() {
            let (var, steps, _) = self.captured(place)?;
            looks.push(Look { var, steps, is_let: matches!(cause, FakeReadCause::ForLet(_)) });
        }
        Ok(list(&mut self.tree.looks, looks))
    }

    // Patterns.

    fn pats(&mut self, pats: &[thir::Pat<'tcx>]) -> Result<List> {
        let pats = pats.iter().map(|pat| self.pat(pat)).collect::<Result<Vec<_>>>()?;
        Ok(list(&mut self.tree.pat_list, pats))
    }

    fn pat_fields(&mut self, fields: &[thir::FieldPat<'tcx>]) -> Result<List> {
        let fields = fields.iter().map(|field| Ok((field.field.as_u32(), self.pat(&field.pattern)?)));
        let fields = fields.collect::<Result<Vec<_>>>()?;
        Ok(list(&mut self.tree.pat_fields, fields))
    }

    fn pat(&mut self, pat: &thir::Pat<'tcx>) -> Result<PatId> {
        let kind = match &pat.kind {
            thir::PatKind::Missing | thir::PatKind::Wild => PatKind::Wild,
            thir::PatKind::Never => PatKind::Never,
            thir::PatKind::Binding { name, mode, var, ty, subpattern, is_primary, .. } => {
                let by_reference = match mode.0 {
                    hir::ByRef::No => None,
                    hir::ByRef::Yes(hir::Pinnedness::Not, mutability) => {
                        Some(if mutability.is_mut() { Borrowing::Unique } else { Borrowing::Shared })
                    }
                    hir::ByRef::Yes(hir::Pinnedness::Pinned, _) => return left_out("a pinned borrow"),
                };
                let is_written_by_reference = match self.tcx.hir_node(var.0) {
                    hir::Node::Pat(hir::Pat { kind: hir::PatKind::Binding(mode, ..), .. }) => {
                        matches!(mode.0, hir::ByRef::Yes(..))
                    }
                    _ => return left_out("a variable that no pattern declares"),
                };
                let var = self.var(var.0);
                self.tree.names[var.index()] = name.as_u32();
                PatKind::Bind {
                    var,
                    ty: self.table.number(*ty),
                    is_mutable: mode.1.is_mut(),
                    by_reference,
                    is_written_by_reference,
                    is_first: *is_primary,
                    inner: subpattern.as_ref().map(|inner| self.pat(inner)).transpose()?,
                }
            }
            thir::PatKind::Variant { variant_index, subpatterns, .. } => {
                PatKind::Variant(variant_index.as_u32(), self.pat_fields(subpatterns)?)
            }
            thir::PatKind::Leaf { subpatterns } => PatKind::Fields(self.pat_fields(subpatterns)?),
            thir::PatKind::Deref { pin: hir::Pinnedness::Not, subpattern } => {
                // rustc gives a dereference that nobody wrote the place of what is inside.
                PatKind::Deref { inner: self.pat(subpattern)?, is_written: pat.span != subpattern.span }
            }
            thir::PatKind::Deref { .. } => return left_out("a pinned borrow"),
            thir::PatKind::DerefPattern { .. } => return left_out("a pattern behind `Deref`"),
            thir::PatKind::Constant { value } => self.known(value.ty, value.valtree),
            thir::PatKind::Range(range) => self.range(range),
            thir::PatKind::Slice { prefix, slice, suffix } | thir::PatKind::Array { prefix, slice, suffix } => {
                PatKind::Slice {
                    before: self.pats(prefix)?,
                    middle: match slice {
                        None => None,
                        Some(slice) if matches!(slice.kind, thir::PatKind::Wild) && slice.extra.is_none() => Some(None),
                        Some(slice) => Some(Some(self.pat(slice)?)),
                    },
                    after: self.pats(suffix)?,
                    whole: self.known_elements(pat, prefix.len()),
                }
            }
            thir::PatKind::Or { pats } => PatKind::Or(self.pats(pats)?),
            thir::PatKind::Guard { .. } => return left_out("a guard inside of a pattern"),
            thir::PatKind::Error(_) => return left_out("a wrong pattern"),
        };
        let ascriptions = pat.extra.iter().flat_map(|extra| &extra.ascriptions);
        let written: Vec<_> = ascriptions
            .map(|ascription| Written {
                ty: self.table.written(&ascription.annotation.user_ty, ascription.annotation.inferred_ty),
                variance: variance(ascription.variance),
            })
            .collect();
        let written = list(&mut self.tree.written, written);
        let id = PatId(self.tree.pats.len() as u32);
        self.tree.pats.push(Pat { kind, ty: self.table.number(pat.ty), written });
        self.origins.places.push(pat.span);
        self.origins.pats.insert(pat, id);
        Ok(id)
    }

    fn valtree(&mut self, ty: Ty<'tcx>, valtree: ty::ValTree<'tcx>) -> Constant {
        self.table.constant(mir::Const::from_ty_value(self.tcx, ty::Value { ty, valtree }))
    }

    /// A reference to a value that has no size.
    fn reference(&mut self, ty: Ty<'tcx>, valtree: ty::ValTree<'tcx>) -> Constant {
        self.valtree(Ty::new_imm_ref(self.tcx, self.tcx.lifetimes.re_erased, ty), valtree)
    }

    fn know(&mut self, constant: Constant, bits: u128, order: u128) -> KnownId {
        self.tree.knowns.push(Known { constant, bits, order });
        KnownId(self.tree.knowns.len() as u32 - 1)
    }

    fn known(&mut self, ty: Ty<'tcx>, valtree: ty::ValTree<'tcx>) -> PatKind {
        if ty.is_str() {
            let constant = self.reference(ty, valtree);
            return PatKind::Constant(Compare::Str, self.know(constant, 0, 0));
        }
        let compare = match ty.kind() {
            ty::Bool => Compare::Bool,
            ty::Char | ty::Int(_) | ty::Uint(_) => Compare::Integer,
            ty::Float(_) => Compare::Float,
            _ => Compare::Other,
        };
        let bits = if compare == Compare::Other { 0 } else { valtree.to_leaf().to_bits_unchecked() };
        let constant = self.valtree(ty, valtree);
        PatKind::Constant(compare, self.know(constant, bits, self.order(ty, bits)))
    }

    /// See `aggregate_const_value` in `compiler/rustc_mir_build/src/builder/matches/match_pair.rs`.
    fn known_elements(&mut self, pat: &thir::Pat<'tcx>, len: usize) -> Option<KnownId> {
        const LEAST: usize = 4;
        let tcx = self.tcx;
        let value = pat.extra.as_deref()?.expanded_const_value?;
        let element = pat.ty.builtin_index()?;
        let is_constant =
            tcx.is_const_fn(self.def.to_def_id()) || !tcx.hir_body_owner_kind(self.def).is_fn_or_closure();
        let has_items = tcx.lang_items().raw_eq().is_some() && tcx.lang_items().compare_bytes().is_some();
        let is_number = matches!(element.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_));
        if len < LEAST || is_constant || !has_items || !is_number {
            return None;
        }
        let bytes = len as u128 * u128::from(element.primitive_size(tcx).bytes());
        let constant = self.reference(value.ty, value.valtree);
        Some(self.know(constant, len as u128, bytes))
    }

    fn range(&mut self, range: &thir::PatRange<'tcx>) -> PatKind {
        let [least, most] = self.least_and_most(range.ty);
        let mut end = |end: PatRangeBoundary<'tcx>| match end {
            PatRangeBoundary::NegInfinity => (None, least),
            PatRangeBoundary::PosInfinity => (None, most),
            PatRangeBoundary::Finite(valtree) => {
                let bits = valtree.to_leaf().to_bits_unchecked();
                (Some(self.valtree(range.ty, valtree)), self.order(range.ty, bits))
            }
        };
        let [low, high] = [end(range.lo), end(range.hi)];
        self.tree.intervals.push(Interval {
            ends: [low.0, high.0],
            order: [low.1, high.1],
            is_closed: range.end == hir::RangeEnd::Included,
            is_everything: range.is_full_range(self.tcx) == Some(true),
        });
        PatKind::Range(IntervalId(self.tree.intervals.len() as u32 - 1))
    }

    /// Numbers for the values of a type that are in the same order.
    fn order(&self, ty: Ty<'tcx>, bits: u128) -> u128 {
        match ty.kind() {
            ty::Int(_) => bits ^ 1 << (ty.primitive_size(self.tcx).bits() - 1),
            ty::Float(_) => {
                let sign = 1 << (ty.primitive_size(self.tcx).bits() - 1);
                let zero = 1 << 127;
                if bits & sign == 0 { zero + bits } else { zero - (bits & !sign) }
            }
            _ => bits,
        }
    }

    /// The order of the first and of the last value of a type.
    fn least_and_most(&self, ty: Ty<'tcx>) -> [u128; 2] {
        let size = ty.primitive_size(self.tcx);
        match ty.kind() {
            ty::Char => [0, char::MAX as u128],
            // Nothing is beyond infinity, except for what is no number, and that is in no range.
            ty::Float(float) => {
                let infinity = match float {
                    ty::FloatTy::F16 => 0x7C00,
                    ty::FloatTy::F32 => f32::INFINITY.to_bits().into(),
                    ty::FloatTy::F64 => f64::INFINITY.to_bits().into(),
                    ty::FloatTy::F128 => 0x7FFF << 112,
                };
                let sign = 1 << (size.bits() - 1);
                [self.order(ty, infinity | sign), self.order(ty, infinity)]
            }
            _ => [0, size.unsigned_int_max()],
        }
    }
}
