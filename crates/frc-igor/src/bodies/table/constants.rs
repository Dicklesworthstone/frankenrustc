//! What Custody asks about constants when it gives those that a body borrows a body of their own. Custody itself finds out
//! what the value of a constant has in it, once it has built the body of the constant. rustc answers for constants of other
//! crates.

use frc_cortex::nature::Nature;
use frc_custody::body::{self, Constant};
use frc_custody::build::Types;
use frc_custody::build::flaws::Flaw;
use frc_custody::build::promote::{Calls, Constants, Integer, Purpose};
use rustc_data_structures::fx::{FxHashSet, FxIndexSet};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{AnonConst, ConstContext, Expr, ExprKind};
use rustc_middle::hir::nested_filter::OnlyBodies;
use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};
use rustc_middle::mir::{self, CastKind};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeVisitableExt, TypeckResults};

use super::{Answer, KNOWN, Table, cast};

/// What a body is for.
pub fn purpose(tcx: TyCtxt<'_>, def: LocalDefId) -> Purpose {
    match tcx.hir_body_const_context(def) {
        Some(ConstContext::Static(_)) => Purpose::Static,
        Some(ConstContext::Const { allow_const_fn_promotion: true }) => Purpose::Constant,
        _ => Purpose::Function,
    }
}

/// Whether other bodies can use what this one computes by its name, or it is `const { … }`.
pub fn is_constant(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    matches!(tcx.hir_body_const_context(def), Some(ConstContext::Const { .. }))
}

/// Whether rustc lowers and computes a constant together with the type around it, before it checks any body. It must not be
/// asked for its types earlier. A `const { … }` and the value of a variant are not like that.
pub fn is_in_a_type(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    use ty::AnonConstKind::{NonTypeSystemAnon, NonTypeSystemInline};
    let root = tcx.typeck_root_def_id_local(def);
    tcx.def_kind(root) == DefKind::AnonConst
        && !matches!(tcx.anon_const_kind(root), NonTypeSystemAnon | NonTypeSystemInline)
}

/// All constants of the crate that are not in a type, each after those that its value mentions. A compiler would build them
/// when somebody asks.
pub fn constants_in_order(tcx: TyCtxt<'_>) -> FxIndexSet<LocalDefId> {
    let mut is_seen = FxHashSet::default();
    let is_ours = |&def: &LocalDefId| is_constant(tcx, def) && !is_in_a_type(tcx, def);
    let mut waiting: Vec<_> = tcx.hir_body_owners().filter(is_ours).map(|def| (def, false)).collect();
    let all: FxHashSet<_> = waiting.iter().map(|&(def, _)| def).collect();
    waiting.reverse();
    let mut sorted = FxIndexSet::default();
    while let Some((def, has_all)) = waiting.pop() {
        if has_all {
            sorted.insert(def);
        } else if is_seen.insert(def) {
            waiting.push((def, true));
            let mut mentioned = Mentioned { tcx, types: tcx.typeck(def), found: Vec::new() };
            mentioned.visit_body(tcx.hir_body_owned_by(def));
            waiting.extend(mentioned.found.into_iter().rev().filter(|def| all.contains(def)).map(|def| (def, false)));
        }
    }
    sorted
}

/// Finds the constants that a body mentions.
struct Mentioned<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: &'tcx TypeckResults<'tcx>,
    found: Vec<LocalDefId>,
}

impl<'tcx> Visitor<'tcx> for Mentioned<'tcx> {
    type NestedFilter = OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        match expr.kind {
            ExprKind::ConstBlock(block) => self.found.push(block.def_id),
            ExprKind::Path(ref path) => {
                let of = self.types.qpath_res(path, expr.hir_id);
                self.found.extend(of.opt_def_id().and_then(|def| def.as_local()));
            }
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }

    /// The length of an array has types of its own, and nothing of it is in the value.
    fn visit_anon_const(&mut self, _: &'tcx AnonConst) {}
}

impl<'tcx> Table<'tcx> {
    /// Custody has found out what the value of a constant has in it.
    pub fn learn(&mut self, constant: LocalDefId, flaws: [bool; 2]) {
        self.flaws.insert(constant.to_def_id(), flaws);
    }

    #[cold]
    fn find_whether_it_has_cells(&mut self, ty: body::Ty) -> bool {
        let of = self.type_of(ty);
        let is_cell = of.ty_adt_def().is_some_and(|adt| adt.is_unsafe_cell());
        let may_have_cells = !self.sees_no_cells && !of.is_trivially_freeze();
        let has_cells = may_have_cells
            && (is_cell || {
                let is_frozen = self.look_into(ty).and_then(|()| self.ask(ty, Nature::is_frozen));
                !is_frozen.unwrap_or_else(|why| self.ask_rustc(why, |table| of.is_freeze(table.tcx, table.env)))
            });
        self.entry_mut(ty).has_cells = Answer { is_so: has_cells, given_in: self.given_in(ty) };
        has_cells
    }
}

impl<'tcx> Constants for Table<'tcx> {
    fn constant_type(&mut self, constant: Constant) -> body::Ty {
        let ty = self.constant_of(constant).ty();
        self.number(ty)
    }

    fn unique_reference(&mut self, ty: body::Ty) -> body::Ty {
        let find = |tcx: TyCtxt<'tcx>, ty| Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, ty);
        self.related(ty, |entry| &mut entry.unique_reference, find)
    }

    fn can_have(&mut self, ty: body::Ty, flaw: Flaw) -> bool {
        match flaw {
            Flaw::Drop if self.env == self.outer_env => self.needs_drop(ty),
            Flaw::Drop => self.ask_rustc(KNOWN, |table| table.type_of(ty).needs_drop(table.tcx, table.env)),
            Flaw::Cell => self.known(self.entry(ty).has_cells).unwrap_or_else(|| self.find_whether_it_has_cells(ty)),
        }
    }

    fn is_hidden(&mut self, ty: body::Ty) -> bool {
        self.type_of(ty).has_opaque_types()
    }

    fn hides(&mut self, ty: body::Ty, flaw: Flaw) -> bool {
        let Some(adt) = self.type_of(ty).ty_adt_def() else { return false };
        let has_itself = match flaw {
            Flaw::Drop => adt.has_dtor(self.tcx),
            Flaw::Cell => adt.is_unsafe_cell(),
        };
        adt.is_union() || has_itself
    }

    fn is_union(&mut self, ty: body::Ty) -> bool {
        self.type_of(ty).is_union()
    }

    fn is_address(&mut self, ty: body::Ty) -> bool {
        matches!(self.type_of(ty).kind(), ty::RawPtr(..) | ty::FnPtr(..))
    }

    fn constant_has(&mut self, constant: Constant, flaw: Flaw) -> bool {
        // What the value has in it says more than its type, but nobody looks into the constants of a trait.
        if let mir::Const::Unevaluated(item, _) = self.constant_of(constant)
            && self.tcx.trait_of_assoc(item.def).is_none()
        {
            let flaws = match self.flaws.get(&item.def) {
                Some(&flaws) => flaws,
                None => {
                    let is_foreign = !item.def.is_local();
                    let why = if is_foreign { "a constant of another crate" } else { "a constant that comes later" };
                    let flaws = self.ask_rustc(why, |table| table.tcx.mir_const_qualif(item.def));
                    let flaws = [flaws.needs_drop, flaws.has_mut_interior && !self.sees_no_cells];
                    self.flaws.insert(item.def, flaws);
                    flaws
                }
            };
            if !flaws[usize::from(flaw == Flaw::Cell)] {
                return false;
            }
        }
        let ty = self.constant_type(constant);
        self.can_have(ty, flaw)
    }

    fn static_behind(&mut self, constant: Constant) -> Option<bool> {
        let Some(Scalar::Ptr(pointer, _)) = self.constant_of(constant).try_to_scalar() else { return None };
        let GlobalAlloc::Static(def) = self.tcx.global_alloc(pointer.provenance.alloc_id()) else { return None };
        Some(!self.tcx.is_thread_local_static(def) && !self.tcx.is_foreign_item(def))
    }

    fn integer(&mut self, constant: Constant) -> Option<Integer> {
        let of = self.constant_of(constant);
        match of {
            mir::Const::Ty(..) => return None,
            mir::Const::Val(..) => {}
            // To compute a `const { … }`, rustc first checks the borrows of the function around it.
            mir::Const::Unevaluated(item, _) => {
                let is_inner = self.tcx.def_kind(item.def) == DefKind::AnonConst
                    && self.tcx.anon_const_kind(item.def) == ty::AnonConstKind::NonTypeSystemInline;
                if is_inner {
                    return None;
                }
            }
        }
        let why = "the value of a constant";
        let value = self.ask_rustc(why, |table| of.try_eval_scalar_int(table.tcx, table.env))?;
        Some(Integer { bits: value.to_bits_unchecked(), width: value.size().bits() as u32 })
    }

    fn calls(&mut self, callee: body::Ty) -> Calls {
        match self.type_of(callee).kind() {
            ty::FnDef(def, _) if self.tcx.is_promotable_const_fn(def) => Calls::Always,
            ty::FnDef(def, _) if self.tcx.is_const_fn(def) => Calls::InConstants,
            _ => Calls::Never,
        }
    }

    fn exposes(&mut self, kind: u8) -> bool {
        kind == cast(CastKind::PointerExposeProvenance)
    }
}
