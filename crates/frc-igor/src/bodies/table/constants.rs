//! What Custody asks about constants when it gives those that a body borrows a body of their own. rustc answers, because
//! Cortex does not know yet whether a value can change behind a shared reference, nor what the value of a constant has in
//! it.

use frc_custody::body::{self, Constant};
use frc_custody::build::Types;
use frc_custody::build::promote::{Calls, Constants, Flaw, Integer, Purpose};
use rustc_hir::ConstContext;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};
use rustc_middle::mir::{self, CastKind};
use rustc_middle::ty::{self, Ty, TyCtxt};

use super::{Answer, KNOWN, Table, cast};

/// What a body is for.
pub fn purpose(tcx: TyCtxt<'_>, def: LocalDefId) -> Purpose {
    match tcx.hir_body_const_context(def) {
        Some(ConstContext::Static(_)) => Purpose::Static,
        Some(ConstContext::Const { allow_const_fn_promotion: true }) => Purpose::Constant,
        _ => Purpose::Function,
    }
}

impl<'tcx> Table<'tcx> {
    #[cold]
    fn find_whether_it_has_cells(&mut self, ty: body::Ty) -> bool {
        let of = self.type_of(ty);
        let is_cell = of.ty_adt_def().is_some_and(|adt| adt.is_unsafe_cell());
        let why = "whether a value can change behind a shared reference";
        let has_cells = !self.sees_no_cells
            && !of.is_trivially_freeze()
            && (is_cell || self.ask_rustc(why, |table| !of.is_freeze(table.tcx, table.env)));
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
                    let why = "what the value of a constant has in it";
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
