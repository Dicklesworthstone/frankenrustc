//! Types and constants by number, and what Custody's builder asks about them. rustc's queries know the answers, and each
//! is asked for once: per crate if it is the same everywhere, otherwise per body.

use std::time::Instant;

use frc_custody::body::{self, Constant, Pointer};
use frc_custody::build::{Common, Length, Limits, Number, Shift, Type, Types};
use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::{FxHashMap, FxIndexSet};
use rustc_hir::def_id::{DefId, LocalDefId, LocalModId};
use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::{self, CastKind, ConstValue};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::inhabitedness::InhabitedPredicate;
use rustc_middle::ty::util::IntTypeExt;
use rustc_middle::ty::{self, CanonicalUserType, GenericArg, Ty, TyCtxt, TypeVisitableExt};
use rustc_span::{DUMMY_SP, Symbol, sym};

/// No type.
const NONE: u32 = u32::MAX;
/// The answer is the same in every body.
const ALWAYS: u32 = u32::MAX;

/// What rustc said, and in which body. No body has the number 0.
#[derive(Clone, Copy, Default)]
struct Answer {
    is_so: bool,
    given_in: u32,
}

struct Entry<'tcx> {
    ty: Ty<'tcx>,
    /// It mentions parameters or types that only some bodies can look into.
    depends_on_body: bool,
    /// It can implement `Copy`, or not, as a whole. For the others that follows from what they consist of.
    is_nominal: bool,
    itself: Option<Type>,
    needs_drop: Answer,
    is_copy: Answer,
    can_exist: Answer,
    reference: u32,
    pointer: u32,
    flagged: u32,
    behind: u32,
    element: u32,
    discriminant: u32,
    length: Option<Option<Length>>,
    limits: Option<Limits>,
    discriminants: Vec<u128>,
}

/// One for a crate.
pub struct Table<'tcx> {
    tcx: TyCtxt<'tcx>,
    /// Types as rustc has them. Several can be the same without their regions.
    numbers: FxHashMap<Ty<'tcx>, u32>,
    types: Vec<Entry<'tcx>>,
    constants: FxIndexSet<mir::Const<'tcx>>,
    /// Types that the program wrote, each with what was inferred for it.
    written: FxIndexSet<(CanonicalUserType<'tcx>, Ty<'tcx>)>,
    shifts: FxHashMap<(u32, u32), Shift>,
    sizes: FxHashMap<u64, Constant>,
    array_equal: FxHashMap<u32, Constant>,
    str_equal: Option<Constant>,
    compare_bytes: Option<Constant>,
    common: Option<Common>,
    body: u32,
    env: ty::TypingEnv<'tcx>,
    module: Option<LocalModId>,
    asked: Asked,
}

/// How often rustc's trait solver and its queries about types had to answer, and how long that took.
#[derive(Clone, Copy, Default)]
pub struct Asked {
    pub questions: u64,
    pub nanoseconds: u64,
}

/// The kind of a cast for Custody. Whether the program wrote `as` is not part of it.
pub fn cast(kind: CastKind) -> u8 {
    match kind {
        CastKind::PointerExposeProvenance => 0,
        CastKind::PointerWithExposedProvenance => 1,
        CastKind::IntToInt => 2,
        CastKind::FloatToInt => 3,
        CastKind::FloatToFloat => 4,
        CastKind::IntToFloat => 5,
        CastKind::PtrToPtr => 6,
        CastKind::FnPtrToPtr => 7,
        CastKind::PointerCoercion(coercion, _) => pointer(coercion),
        CastKind::Transmute => 16,
        _ => 17,
    }
}

/// The same for a coercion of a pointer.
pub fn pointer(coercion: PointerCoercion) -> u8 {
    match coercion {
        PointerCoercion::ReifyFnPointer(safety) => 8 + u8::from(safety.is_unsafe()),
        PointerCoercion::ClosureFnPointer(safety) => 10 + u8::from(safety.is_unsafe()),
        PointerCoercion::UnsafeFnPointer => 12,
        PointerCoercion::MutToConstPointer => 13,
        PointerCoercion::ArrayToPointer => 14,
        PointerCoercion::Unsize => 15,
    }
}

impl<'tcx> Table<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Table {
            tcx,
            numbers: FxHashMap::default(),
            types: Vec::new(),
            constants: FxIndexSet::default(),
            written: FxIndexSet::default(),
            shifts: FxHashMap::default(),
            sizes: FxHashMap::default(),
            array_equal: FxHashMap::default(),
            str_equal: None,
            compare_bytes: None,
            common: None,
            body: 0,
            env: ty::TypingEnv::fully_monomorphized(),
            module: None,
            asked: Asked::default(),
        }
    }

    /// What was asked since the last call.
    pub fn take_asked(&mut self) -> Asked {
        std::mem::take(&mut self.asked)
    }

    /// The thread is not interrupted often enough to need the exact clock here, which would take longer than an answer.
    fn answered(&mut self, since: Instant) {
        self.asked.questions += 1;
        self.asked.nanoseconds += since.elapsed().as_nanos() as u64;
    }

    /// The next questions are about another body.
    pub fn enter(&mut self, def: LocalDefId) {
        self.body += 1;
        self.env = ty::TypingEnv::post_typeck_through_borrowck_for_mir_build(self.tcx, def);
        self.module = Some(self.tcx.parent_module_from_def_id(def));
    }

    pub fn len(&self) -> usize {
        self.types.len()
    }

    pub fn number(&mut self, ty: Ty<'tcx>) -> body::Ty {
        if let Some(&number) = self.numbers.get(&ty) {
            return body::Ty(number);
        }
        let erased = self.tcx.erase_and_anonymize_regions(ty);
        let number = match self.numbers.get(&erased) {
            Some(&number) => number,
            None => {
                let number = self.types.len() as u32;
                self.types.push(Entry {
                    ty: erased,
                    depends_on_body: erased.has_param() || erased.has_aliases(),
                    is_nominal: matches!(erased.kind(), ty::Adt(..) | ty::Closure(..) | ty::Param(_) | ty::Alias(..)),
                    itself: None,
                    needs_drop: Answer::default(),
                    is_copy: Answer::default(),
                    can_exist: Answer::default(),
                    reference: NONE,
                    pointer: NONE,
                    flagged: NONE,
                    behind: NONE,
                    element: NONE,
                    discriminant: NONE,
                    length: None,
                    limits: None,
                    discriminants: Vec::new(),
                });
                self.numbers.insert(erased, number);
                number
            }
        };
        self.numbers.insert(ty, number);
        body::Ty(number)
    }

    pub fn type_of(&self, ty: body::Ty) -> Ty<'tcx> {
        self.entry(ty).ty
    }

    pub fn constant(&mut self, constant: mir::Const<'tcx>) -> Constant {
        let erased = self.tcx.erase_and_anonymize_regions(constant);
        Constant(self.constants.insert_full(erased).0 as u32)
    }

    pub fn constant_of(&self, constant: Constant) -> mir::Const<'tcx> {
        self.constants[constant.0 as usize]
    }

    pub fn written(&mut self, written: &CanonicalUserType<'tcx>, inferred: Ty<'tcx>) -> u32 {
        let inferred = self.tcx.erase_and_anonymize_regions(inferred);
        self.written.insert_full((*written, inferred)).0 as u32
    }

    pub fn written_of(&self, written: u32) -> &(CanonicalUserType<'tcx>, Ty<'tcx>) {
        &self.written[written as usize]
    }

    #[inline]
    fn entry(&self, ty: body::Ty) -> &Entry<'tcx> {
        &self.types[ty.0 as usize]
    }

    #[inline]
    fn entry_mut(&mut self, ty: body::Ty) -> &mut Entry<'tcx> {
        &mut self.types[ty.0 as usize]
    }

    fn bits(&mut self, bits: u128, ty: Ty<'tcx>) -> Constant {
        let size = ty.primitive_size(self.tcx);
        self.constant(mir::Const::Val(ConstValue::Scalar(Scalar::from_uint(bits, size)), ty))
    }

    fn function(&mut self, item: DefId, args: &[GenericArg<'tcx>]) -> Constant {
        let ty = self.tcx.type_of(item).instantiate(self.tcx, args).skip_norm_wip();
        self.constant(mir::Const::zero_sized(ty))
    }

    /// What rustc has said and what still counts in this body.
    #[inline]
    fn known(&self, answer: Answer) -> Option<bool> {
        (answer.given_in == ALWAYS || answer.given_in == self.body).then_some(answer.is_so)
    }

    /// An answer that is about this body only if the type depends on it.
    fn answer(&self, ty: body::Ty, is_so: bool) -> Answer {
        Answer { is_so, given_in: if self.entry(ty).depends_on_body { self.body } else { ALWAYS } }
    }

    /// `needs_drop_raw` passes over whatever is `Copy`, so one of the two answers can save the other question.
    #[cold]
    fn find_whether_it_needs_drop(&mut self, ty: body::Ty) -> bool {
        let entry = self.entry(ty);
        let needs_drop = if entry.is_nominal && self.known(entry.is_copy) == Some(true) {
            false
        } else {
            let start = Instant::now();
            let needs_drop = entry.ty.needs_drop(self.tcx, self.env);
            self.answered(start);
            needs_drop
        };
        self.entry_mut(ty).needs_drop = self.answer(ty, needs_drop);
        needs_drop
    }

    #[cold]
    fn find_whether_it_is_copy(&mut self, ty: body::Ty) -> bool {
        let entry = self.entry(ty);
        let is_copy = if entry.is_nominal && self.known(entry.needs_drop) == Some(true) {
            false
        } else {
            let start = Instant::now();
            let is_copy = self.tcx.type_is_copy_modulo_regions(self.env, entry.ty);
            self.answered(start);
            is_copy
        };
        self.entry_mut(ty).is_copy = self.answer(ty, is_copy);
        is_copy
    }

    #[cold]
    fn find_itself(&mut self, ty: body::Ty) -> Type {
        let of = self.type_of(ty);
        let itself = Type {
            is_opaque: of.is_opaque(),
            has_variants: match of.kind() {
                ty::Adt(adt, _) => adt.is_enum() && (adt.variants().len() > 1 || adt.is_variant_list_non_exhaustive()),
                _ => false,
            },
            number: match of.kind() {
                ty::Int(_) => Number::Signed,
                ty::Uint(_) => Number::Unsigned,
                _ => Number::Other,
            },
            pointer: match of.kind() {
                ty::Ref(_, _, ty::Mutability::Not) => Some(Pointer::Shared),
                ty::Ref(_, _, ty::Mutability::Mut) => Some(Pointer::Unique),
                ty::RawPtr(_, ty::Mutability::Not) => Some(Pointer::RawConst),
                ty::RawPtr(_, ty::Mutability::Mut) => Some(Pointer::RawMut),
                _ => of.is_box().then_some(Pointer::Box),
            },
        };
        self.entry_mut(ty).itself = Some(itself);
        itself
    }

    #[cold]
    fn find_whether_it_can_exist(&mut self, ty: body::Ty) -> bool {
        let start = Instant::now();
        let (tcx, body) = (self.tcx, self.body);
        let (can_exist, given_in) = match self.type_of(ty).inhabited_predicate(tcx) {
            InhabitedPredicate::True => (true, ALWAYS),
            InhabitedPredicate::False => (false, ALWAYS),
            // It depends on parameters, or on whether this module can see a private field.
            other => (other.apply(tcx, self.env, self.module.expect("a body is entered")), body),
        };
        self.entry_mut(ty).can_exist = Answer { is_so: can_exist, given_in };
        self.answered(start);
        can_exist
    }

    /// Another type that belongs to this one. It is looked up once.
    #[inline]
    fn related(
        &mut self,
        ty: body::Ty,
        slot: for<'e> fn(&'e mut Entry<'tcx>) -> &'e mut u32,
        find: impl FnOnce(TyCtxt<'tcx>, Ty<'tcx>) -> Ty<'tcx>,
    ) -> body::Ty {
        let known = *slot(self.entry_mut(ty));
        if known != NONE {
            return body::Ty(known);
        }
        let found = find(self.tcx, self.type_of(ty));
        let found = self.number(found);
        *slot(self.entry_mut(ty)) = found.0;
        found
    }
}

impl<'tcx> Types for Table<'tcx> {
    #[inline]
    fn of(&mut self, ty: body::Ty) -> Type {
        self.entry(ty).itself.unwrap_or_else(|| self.find_itself(ty))
    }

    #[inline]
    fn needs_drop(&mut self, ty: body::Ty) -> bool {
        self.known(self.entry(ty).needs_drop).unwrap_or_else(|| self.find_whether_it_needs_drop(ty))
    }

    #[inline]
    fn is_copy(&mut self, ty: body::Ty) -> bool {
        self.known(self.entry(ty).is_copy).unwrap_or_else(|| self.find_whether_it_is_copy(ty))
    }

    fn common(&mut self) -> Common {
        if let Some(common) = self.common {
            return common;
        }
        let tcx = self.tcx;
        let types = &tcx.types;
        let common = Common {
            unit: self.number(types.unit),
            never: self.number(types.never),
            bool: self.number(types.bool),
            usize: self.number(types.usize),
            i32: self.number(types.i32),
            byte_pointer: self.number(Ty::new_imm_ptr(tcx, types.u8)),
            unit_value: self.constant(mir::Const::zero_sized(types.unit)),
            yes: self.constant(mir::Const::from_bool(tcx, true)),
            no: self.constant(mir::Const::from_bool(tcx, false)),
            int_to_int: cast(CastKind::IntToInt),
            pointer_to_pointer: cast(CastKind::PtrToPtr),
            transmute: cast(CastKind::Transmute),
            unsize: pointer(PointerCoercion::Unsize),
        };
        self.common = Some(common);
        common
    }

    #[inline]
    fn reference(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.reference, |tcx, ty| Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ty))
    }

    #[inline]
    fn pointer(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.pointer, Ty::new_imm_ptr)
    }

    #[inline]
    fn flagged(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.flagged, |tcx, ty| Ty::new_tup(tcx, &[ty, tcx.types.bool]))
    }

    #[inline]
    fn behind(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.behind, |_, ty| ty.builtin_deref(true).expect("it points to something"))
    }

    #[inline]
    fn element(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.element, |_, ty| ty.builtin_index().expect("it has elements"))
    }

    fn unlimited(&mut self, ty: body::Ty) -> Option<body::Ty> {
        let ty::Pat(number, _) = self.type_of(ty).kind() else { return None };
        Some(self.number(number))
    }

    fn length(&mut self, ty: body::Ty) -> Option<Length> {
        if let Some(length) = self.entry(ty).length {
            return length;
        }
        let length = match self.type_of(ty).kind() {
            ty::Array(_, len) => {
                let constant = self.constant(mir::Const::Ty(self.tcx.types.usize, len));
                Some(Length { constant, number: len.try_to_target_usize(self.tcx) })
            }
            _ => None,
        };
        self.entry_mut(ty).length = Some(length);
        length
    }

    fn limits(&mut self, ty: body::Ty) -> Limits {
        if let Some(limits) = self.entry(ty).limits {
            return limits;
        }
        let of = self.type_of(ty);
        let zero = self.bits(0, of);
        let mut limits = Limits { zero, minus_one: zero, least: zero };
        if matches!(of.kind(), ty::Int(_)) {
            let size = of.primitive_size(self.tcx);
            limits.minus_one = self.bits(size.unsigned_int_max(), of);
            limits.least = self.bits(1 << (size.bits() - 1), of);
        }
        self.entry_mut(ty).limits = Some(limits);
        limits
    }

    fn shift(&mut self, value: body::Ty, amount: body::Ty) -> Shift {
        if let Some(&shift) = self.shifts.get(&(value.0, amount.0)) {
            return shift;
        }
        let of = self.type_of(amount);
        let unsigned = match of.kind() {
            ty::Int(int) => Some(Ty::new_uint(self.tcx, int.to_unsigned())),
            _ => None,
        };
        let bits = self.type_of(value).primitive_size(self.tcx).bits();
        let shift = Shift {
            unsigned: unsigned.map(|unsigned| self.number(unsigned)),
            bits: self.bits(bits.into(), unsigned.unwrap_or(of)),
        };
        self.shifts.insert((value.0, amount.0), shift);
        shift
    }

    fn usize(&mut self, number: u64) -> Constant {
        if let Some(&constant) = self.sizes.get(&number) {
            return constant;
        }
        let constant = self.constant(mir::Const::from_usize(self.tcx, number));
        self.sizes.insert(number, constant);
        constant
    }

    #[inline]
    fn discriminant(&mut self, ty: body::Ty) -> body::Ty {
        let find = |tcx, ty: Ty<'tcx>| {
            let adt = ty.ty_adt_def().expect("only enums have a discriminant");
            adt.repr().discr_type().to_ty(tcx)
        };
        self.related(ty, |entry| &mut entry.discriminant, find)
    }

    fn discriminant_of(&mut self, ty: body::Ty, variant: u32) -> u128 {
        if self.entry(ty).discriminants.is_empty() {
            let adt = self.type_of(ty).ty_adt_def().expect("only enums have a discriminant");
            let all = adt.discriminants(self.tcx).map(|(_, discriminant)| discriminant.val).collect();
            self.entry_mut(ty).discriminants = all;
        }
        self.entry(ty).discriminants[variant as usize]
    }

    #[inline]
    fn can_exist(&mut self, ty: body::Ty) -> bool {
        self.known(self.entry(ty).can_exist).unwrap_or_else(|| self.find_whether_it_can_exist(ty))
    }

    fn str_equal(&mut self) -> Constant {
        if let Some(constant) = self.str_equal {
            return constant;
        }
        let tcx = self.tcx;
        let method = method(tcx, tcx.require_lang_item(LangItem::PartialEq, DUMMY_SP), sym::eq);
        let str = tcx.types.str_;
        let constant = self.function(method, &[str.into(), str.into()]);
        self.str_equal = Some(constant);
        constant
    }

    fn array_equal(&mut self, ty: body::Ty) -> Constant {
        if let Some(&constant) = self.array_equal.get(&ty.0) {
            return constant;
        }
        let item = self.tcx.require_lang_item(LangItem::RawEq, DUMMY_SP);
        let of = self.type_of(ty);
        let constant = self.function(item, &[of.into()]);
        self.array_equal.insert(ty.0, constant);
        constant
    }

    fn compare_bytes(&mut self) -> Constant {
        if let Some(constant) = self.compare_bytes {
            return constant;
        }
        let item = self.tcx.require_lang_item(LangItem::CompareBytes, DUMMY_SP);
        let constant = self.function(item, &[]);
        self.compare_bytes = Some(constant);
        constant
    }
}

fn method(tcx: TyCtxt<'_>, item: DefId, name: Symbol) -> DefId {
    let mut found = tcx.associated_items(item).filter_by_name_unhygienic(name);
    found.find(|item| item.is_fn()).expect("the trait has this method").def_id
}
