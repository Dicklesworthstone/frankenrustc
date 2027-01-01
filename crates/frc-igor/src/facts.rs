//! What Cortex's checker has to know about items, taken from rustc's tables. For spike K7 (plan §26.3), see
//! [`crate::types`].

use std::cell::RefCell;
use std::collections::HashMap;

use frc_base::{Interner, Term, Terms};
use frc_cortex::facts::{
    Adt, Bounds, Clause, DynRules, DynShape, Fast, Field, Generics, Impl, Impls, Known, Loader, Lookup, Member,
    MemberKind, ParamKind, Signature, Skips, Trait, TypeHead, Variant,
};
use frc_cortex::infer::Checks;
use frc_cortex::types::{Def, Kind, Name, OTHER_VALUES, Types};
use rustc_abi::ExternAbi;
use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::FxIndexSet;
use rustc_hir::Safety;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::middle::stability::EvalResult;
use rustc_middle::ty::elaborate::{elaborate, supertrait_def_ids};
use rustc_middle::ty::fast_reject::SimplifiedType;
use rustc_middle::ty::{self, CallerBoundsIterator, SizedTraitKind, Ty, TyCtxt, TypeVisitableExt, Upcast};
use rustc_span::{DUMMY_SP, Symbol};

/// Hands out the numbers that the checker knows items by, and converts types.
pub struct Items<'tcx, 's> {
    pub tcx: TyCtxt<'tcx>,
    types: RefCell<Types<'s>>,
    numbers: RefCell<Numbers<'tcx>>,
}

#[derive(Default)]
struct Numbers<'tcx> {
    items: FxIndexSet<Item<'tcx>>,
    names: FxIndexSet<Symbol>,
    values: FxIndexSet<ty::Const<'tcx>>,
    shapes: FxIndexSet<DynShape>,
    lookups: FxIndexSet<(Symbol, Vec<DefId>)>,
}

#[derive(PartialEq, Eq, Hash)]
enum Item<'tcx> {
    Def(DefId),
    /// A type that the checker does not take apart, such as a coroutine.
    Whole(Ty<'tcx>),
    Pattern(ty::Pattern<'tcx>),
}

/// What an associated type is that rustc has not marked as normalized.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Aliases {
    Open,
    /// The place has only normalized types.
    Rigid,
}

fn number(index: usize) -> u32 {
    u32::try_from(index).expect("fewer than four billion items")
}

/// Whether rustc has more to say about implementations of a trait than about those of others, except for `Copy` and `Drop`.
fn has_rules(tcx: TyCtxt<'_>, of: DefId) -> bool {
    const RULES: [LangItem; 11] = [
        LangItem::AsyncDrop,
        LangItem::CoercePointeeValidated,
        LangItem::CoerceShared,
        LangItem::CoerceUnsized,
        LangItem::ConstParamTy,
        LangItem::DispatchFromDyn,
        LangItem::Fn,
        LangItem::FnMut,
        LangItem::FnOnce,
        LangItem::Freeze,
        LangItem::Reborrow,
    ];
    let facts = tcx.trait_def(of);
    facts.deny_explicit_impl
        // Nothing that an implementation has may depend on which one it is.
        || facts.is_marker && !tcx.associated_item_def_ids(of).is_empty()
        || matches!(facts.impl_restriction, ty::RestrictionKind::Restricted(..))
        || tcx.as_lang_item(of).is_some_and(|one| RULES.contains(&one))
}

pub fn known(tcx: TyCtxt<'_>, one: Known) -> Option<DefId> {
    let item = |item| tcx.lang_items().get(item);
    // The only associated type of an operator's trait.
    let output =
        |of| tcx.associated_items(item(of)?).in_definition_order().find(|one| one.is_type()).map(|of| of.def_id);
    match one {
        Known::Sized => item(LangItem::Sized),
        Known::MetaSized => item(LangItem::MetaSized),
        Known::PointeeSized => item(LangItem::PointeeSized),
        Known::Copy => item(LangItem::Copy),
        Known::Clone => item(LangItem::Clone),
        Known::Send => item(LangItem::Send),
        Known::Sync => item(LangItem::Sync),
        Known::Unpin => item(LangItem::Unpin),
        Known::Drop => item(LangItem::Drop),
        Known::Destruct => item(LangItem::Destruct),
        Known::Tuple => item(LangItem::Tuple),
        Known::FnPtrTrait => item(LangItem::FnPtrTrait),
        Known::Pointee => item(LangItem::PointeeTrait),
        Known::Metadata => item(LangItem::Metadata),
        Known::DiscriminantKind => item(LangItem::DiscriminantKind),
        Known::Discriminant => item(LangItem::Discriminant),
        Known::Unsize => item(LangItem::Unsize),
        Known::CoerceUnsized => item(LangItem::CoerceUnsized),
        Known::Fn => item(LangItem::Fn),
        Known::FnMut => item(LangItem::FnMut),
        Known::FnOnce => item(LangItem::FnOnce),
        Known::FnOnceOutput => item(LangItem::FnOnceOutput),
        Known::Deref => item(LangItem::Deref),
        Known::DerefTarget => item(LangItem::DerefTarget),
        Known::DerefMut => item(LangItem::DerefMut),
        Known::Index => item(LangItem::Index),
        Known::IndexOutput => output(LangItem::Index),
        Known::IndexMut => item(LangItem::IndexMut),
        Known::Add => item(LangItem::Add),
        Known::Sub => item(LangItem::Sub),
        Known::Mul => item(LangItem::Mul),
        Known::Div => item(LangItem::Div),
        Known::Rem => item(LangItem::Rem),
        Known::BitXor => item(LangItem::BitXor),
        Known::BitAnd => item(LangItem::BitAnd),
        Known::BitOr => item(LangItem::BitOr),
        Known::Shl => item(LangItem::Shl),
        Known::Shr => item(LangItem::Shr),
        Known::AddOutput => output(LangItem::Add),
        Known::SubOutput => output(LangItem::Sub),
        Known::MulOutput => output(LangItem::Mul),
        Known::DivOutput => output(LangItem::Div),
        Known::RemOutput => output(LangItem::Rem),
        Known::BitXorOutput => output(LangItem::BitXor),
        Known::BitAndOutput => output(LangItem::BitAnd),
        Known::BitOrOutput => output(LangItem::BitOr),
        Known::ShlOutput => output(LangItem::Shl),
        Known::ShrOutput => output(LangItem::Shr),
        Known::AddAssign => item(LangItem::AddAssign),
        Known::SubAssign => item(LangItem::SubAssign),
        Known::MulAssign => item(LangItem::MulAssign),
        Known::DivAssign => item(LangItem::DivAssign),
        Known::RemAssign => item(LangItem::RemAssign),
        Known::BitXorAssign => item(LangItem::BitXorAssign),
        Known::BitAndAssign => item(LangItem::BitAndAssign),
        Known::BitOrAssign => item(LangItem::BitOrAssign),
        Known::ShlAssign => item(LangItem::ShlAssign),
        Known::ShrAssign => item(LangItem::ShrAssign),
        Known::PartialEq => item(LangItem::PartialEq),
        Known::PartialOrd => item(LangItem::PartialOrd),
        Known::Neg => item(LangItem::Neg),
        Known::NegOutput => output(LangItem::Neg),
        Known::Not => item(LangItem::Not),
        Known::NotOutput => output(LangItem::Not),
        Known::CStr => item(LangItem::CStr),
        Known::Future => item(LangItem::Future),
        Known::FutureOutput => item(LangItem::FutureOutput),
        Known::DynMetadata => item(LangItem::DynMetadata),
        Known::LegacyReceiver => item(LangItem::LegacyReceiver),
        Known::ManuallyDrop => item(LangItem::ManuallyDrop),
        Known::Freeze => item(LangItem::Freeze),
        Known::From => item(LangItem::From),
    }
}

impl<'tcx, 's> Items<'tcx, 's> {
    pub fn new(tcx: TyCtxt<'tcx>, terms: &'s Terms) -> Self {
        Items { tcx, types: RefCell::new(Types::new(Interner::new(terms))), numbers: RefCell::default() }
    }

    pub fn def(&self, item: DefId) -> Def {
        Def(number(self.numbers.borrow_mut().items.insert_full(Item::Def(item)).0))
    }

    /// The other direction. Fails for types that count as a whole.
    pub fn def_id(&self, item: Def) -> DefId {
        let Item::Def(item) = self.numbers.borrow().items[item.0 as usize] else {
            unreachable!("only `def` hands out numbers of type `Def`");
        };
        item
    }

    pub fn name(&self, name: Symbol) -> Name {
        Name(number(self.numbers.borrow_mut().names.insert_full(name).0))
    }

    /// The order of the traits means nothing.
    pub fn lookup(&self, name: Symbol, mut traits: Vec<DefId>) -> Lookup {
        traits.sort_unstable_by_key(|of| (of.krate.as_u32(), of.index.as_u32()));
        traits.dedup();
        Lookup(number(self.numbers.borrow_mut().lookups.insert_full((name, traits)).0))
    }

    /// Works with the types themselves, for terms that rustc has no type for.
    pub fn with_types<T>(&self, act: impl FnOnce(&mut Types<'s>) -> T) -> T {
        act(&mut self.types.borrow_mut())
    }

    fn make(&self, kind: Kind, data: u32, args: &[Term]) -> Term {
        self.with_types(|types| types.make(kind, data, args))
    }

    fn leaf(&self, kind: Kind, data: u32) -> Term {
        self.with_types(|types| types.leaf(kind, data))
    }

    pub fn ty(&self, ty: Ty<'tcx>, aliases: Aliases) -> Term {
        let of = |ty| self.ty(ty, aliases);
        let width = |bits: Option<u64>| bits.map_or(0, |bits| (bits / 8) as u32);
        match ty.kind() {
            ty::Bool => self.leaf(Kind::Bool, 0),
            ty::Char => self.leaf(Kind::Char, 0),
            ty::Str => self.leaf(Kind::Str, 0),
            ty::Never => self.leaf(Kind::Never, 0),
            ty::Int(int) => self.leaf(Kind::Int, width(int.bit_width())),
            ty::Uint(int) => self.leaf(Kind::Uint, width(int.bit_width())),
            ty::Float(float) => self.leaf(Kind::Float, width(Some(float.bit_width()))),
            ty::Adt(adt, args) => self.make(Kind::Adt, self.def(adt.did()).0, &self.args(args, aliases)),
            ty::Foreign(def) => self.leaf(Kind::Foreign, self.def(def).0),
            ty::Pat(on, pattern) => {
                let number = number(self.numbers.borrow_mut().items.insert_full(Item::Pattern(pattern)).0);
                self.make(Kind::Pattern, number, &[of(on)])
            }
            ty::FnDef(def, args) => self.make(Kind::FnDef, self.def(def).0, &self.args(args.skip_binder(), aliases)),
            ty::Ref(_, to, mutability) => self.make(Kind::Ref, mutability.is_mut().into(), &[of(to)]),
            ty::RawPtr(to, mutability) => self.make(Kind::Ptr, mutability.is_mut().into(), &[of(to)]),
            ty::Slice(element) => self.make(Kind::Slice, 0, &[of(element)]),
            ty::Array(element, count) => self.make(Kind::Array, 0, &[of(element), self.constant(count)]),
            ty::Tuple(parts) => self.make(Kind::Tuple, 0, &parts.iter().map(of).collect::<Vec<_>>()),
            ty::FnPtr(tys, header) => {
                let all: Vec<_> = tys.skip_binder().inputs_and_output.iter().map(of).collect();
                self.make(Kind::FnPtr, sort(header.abi(), header.c_variadic(), header.safety()), &all)
            }
            ty::Closure(def, args) => {
                let signature = args.as_closure().sig().skip_binder();
                let ty::Tuple(inputs) = signature.inputs()[0].kind() else { return self.whole(ty) };
                let all: Vec<_> = inputs.iter().chain([signature.output()]).map(of).collect();
                let pointer = self.make(Kind::FnPtr, 0, &all);
                self.make(Kind::Closure, self.def(def).0, &[pointer])
            }
            ty::Coroutine(def, args) if self.tcx.coroutine_is_async(def) => {
                self.make(Kind::Coroutine, self.def(def).0, &[of(args.as_coroutine().return_ty())])
            }
            ty::Dynamic(bounds, _) => self.dynamic(bounds, aliases),
            ty::Param(param) => self.leaf(Kind::Param, param.index),
            ty::Alias(rigid, alias) => match alias.kind {
                ty::AliasTyKind::Projection { def_id } => {
                    if aliases == Aliases::Rigid && !ty.has_param() && !ty.has_escaping_bound_vars() {
                        let (env, value) = (ty::TypingEnv::fully_monomorphized(), ty::Unnormalized::new_wip(ty));
                        match self.tcx.try_normalize_erasing_regions(env, value) {
                            Ok(known) if known != ty => return self.ty(known, aliases),
                            _ => {}
                        }
                    }
                    let is_rigid = rigid == ty::IsRigid::Yes || aliases == Aliases::Rigid;
                    let kind = if is_rigid { Kind::Rigid } else { Kind::Alias };
                    self.make(kind, self.def(def_id).0, &self.args(alias.args, aliases))
                }
                ty::AliasTyKind::Opaque { def_id } => {
                    self.make(Kind::Opaque, self.def(def_id).0, &self.args(alias.args, aliases))
                }
                ty::AliasTyKind::Free { def_id } => {
                    of(self.tcx.type_of(def_id).instantiate(self.tcx, alias.args).skip_norm_wip())
                }
                ty::AliasTyKind::Inherent { .. } => self.whole(ty),
            },
            _ => self.whole(ty),
        }
    }

    fn whole(&self, ty: Ty<'tcx>) -> Term {
        let ty = self.tcx.erase_and_anonymize_regions(ty);
        let number = number(self.numbers.borrow_mut().items.insert_full(Item::Whole(ty)).0);
        self.leaf(Kind::Foreign, number)
    }

    pub fn args(&self, args: ty::GenericArgs<'tcx>, aliases: Aliases) -> Vec<Term> {
        args.iter()
            .map(|arg| match arg.kind() {
                ty::GenericArgKind::Lifetime(_) => self.leaf(Kind::Erased, 0),
                ty::GenericArgKind::Type(ty) => self.ty(ty, aliases),
                ty::GenericArgKind::Const(value) => self.constant(value),
            })
            .collect()
    }

    pub fn constant(&self, value: ty::Const<'tcx>) -> Term {
        if let ty::ConstKind::Param(param) = value.kind() {
            return self.leaf(Kind::Param, param.index);
        }
        let env = ty::TypingEnv::fully_monomorphized();
        let value = self.tcx.erase_and_anonymize_regions(value);
        let value = match value.kind() {
            ty::ConstKind::Alias(..) if !ty::TypeVisitableExt::has_param(&value) => {
                let value = ty::Unnormalized::new_wip(value);
                self.tcx.try_normalize_erasing_regions(env, value).unwrap_or(value.skip_norm_wip())
            }
            _ => value,
        };
        if let ty::ConstKind::Value(known) = value.kind()
            && known.ty.is_integral()
            && let Some(leaf) = known.try_to_leaf()
            && let Some(small) = u32::try_from(leaf.to_bits_unchecked()).ok().filter(|&small| small < OTHER_VALUES)
        {
            return self.leaf(Kind::Value, small);
        }
        let number = number(self.numbers.borrow_mut().values.insert_full(value).0);
        self.leaf(Kind::Value, OTHER_VALUES + number)
    }

    fn dynamic(&self, bounds: &ty::List<ty::PolyExistentialPredicate<'tcx>>, aliases: Aliases) -> Term {
        let mut args = Vec::new();
        let mut types = Vec::new();
        let mut shape = DynShape { principal: None, args: 0, types: Vec::new(), autos: Vec::new() };
        for bound in bounds {
            match bound.skip_binder() {
                ty::ExistentialPredicate::Trait(of) => {
                    shape.principal = Some(self.def(of.def_id));
                    args = self.args(of.args, aliases);
                    shape.args = args.len();
                }
                ty::ExistentialPredicate::Projection(of) => {
                    types.push((self.def(of.def_id), self.term(of.term, aliases)));
                }
                ty::ExistentialPredicate::AutoTrait(of) => shape.autos.push(self.def(of)),
            }
        }
        types.sort_by_key(|one| one.0);
        shape.autos.sort_unstable();
        shape.types.extend(types.iter().map(|one| one.0));
        args.extend(types.into_iter().map(|one| one.1));
        let number = self.shape_number(shape);
        self.make(Kind::Dyn, number, &args)
    }

    pub fn shape_number(&self, shape: DynShape) -> u32 {
        number(self.numbers.borrow_mut().shapes.insert_full(shape).0)
    }

    fn term(&self, term: ty::Term<'tcx>, aliases: Aliases) -> Term {
        match term.kind() {
            ty::TermKind::Ty(ty) => self.ty(ty, aliases),
            ty::TermKind::Const(value) => self.constant(value),
        }
    }

    pub fn trait_ref(&self, of: ty::TraitRef<'tcx>, aliases: Aliases) -> Term {
        self.make(Kind::Trait, self.def(of.def_id).0, &self.args(of.args, aliases))
    }

    /// Clauses about lifetimes and constants are left out.
    pub fn clause(&self, clause: ty::Clause<'tcx>, aliases: Aliases) -> Option<Clause> {
        self.clause_kind(clause.kind().skip_binder(), aliases)
    }

    fn clause_kind(&self, clause: ty::ClauseKind<'tcx>, aliases: Aliases) -> Option<Clause> {
        match clause {
            ty::ClauseKind::Trait(of) if of.polarity == ty::ClausePolarity::Positive => {
                Some(Clause::Trait(self.trait_ref(of.trait_ref, aliases)))
            }
            ty::ClauseKind::Projection(of) => match of.projection_term.kind {
                ty::AliasTermKind::ProjectionTy { def_id } => {
                    let args = self.args(of.projection_term.args, aliases);
                    let alias = self.make(Kind::Alias, self.def(def_id).0, &args);
                    Some(Clause::Projection(alias, self.term(of.term, aliases)))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Everything that is known to hold inside of an item. Clauses without parameters are left out, because the impl that
    /// makes them true says more. Derive macros write such clauses.
    pub fn environment(&self, item: DefId) -> Vec<Clause> {
        self.in_scope(item, true)
    }

    /// The clauses that [`Self::environment`] leaves out.
    pub fn last_resort(&self, item: DefId) -> Vec<Clause> {
        self.in_scope(item, false)
    }

    fn in_scope(&self, item: DefId, with_params: bool) -> Vec<Clause> {
        let clauses = self.tcx.param_env(item).caller_bounds().all_clauses(self.tcx);
        let clauses = clauses.iter().map(|clause| clause.skip_binder());
        let wanted = clauses.filter(|clause| clause.has_param() == with_params);
        wanted.filter_map(|clause| self.clause_kind(clause, Aliases::Rigid)).collect()
    }

    /// The implementations of a trait, without those that are not wanted.
    pub fn impls_from(&self, of: Def, wanted: impl Fn(DefId) -> bool) -> Impls {
        let mut impls = Impls::default();
        for of in self.tcx.all_impls(self.def_id(of)).filter(|&of| wanted(of)) {
            let ty = self.ty(self.tcx.type_of(of).instantiate_identity().skip_norm_wip(), Aliases::Open);
            let head = self.with_types(|types| types.head(ty));
            impls.add(head, self.def(of));
        }
        impls
    }

    fn visible_in(&self, item: DefId) -> Option<Def> {
        match self.tcx.visibility(item) {
            ty::Visibility::Public => None,
            ty::Visibility::Restricted(module) => Some(self.def(module.to_def_id())),
        }
    }

    fn members(&self, of: DefId, wanted: Option<Symbol>) -> Vec<(Symbol, Member)> {
        let items = self.tcx.associated_items(of).in_definition_order();
        let mut found = Vec::new();
        for item in items {
            let kind = match item.kind {
                ty::AssocKind::Fn { has_self: true, .. } => MemberKind::Method,
                ty::AssocKind::Fn { .. } => MemberKind::Function,
                ty::AssocKind::Const { .. } => MemberKind::Const,
                ty::AssocKind::Type { .. } => continue,
            };
            let Some(name) = item.opt_name().filter(|&name| wanted.is_none_or(|wanted| wanted == name)) else {
                continue;
            };
            let stability = self.tcx.eval_stability(item.def_id, None, DUMMY_SP, None);
            let member = Member {
                def: self.def(item.def_id),
                of: self.def(of),
                kind,
                visible_in: self.visible_in(item.def_id),
                is_unstable: matches!(stability, EvalResult::Deny { .. }),
            };
            found.push((name, member));
        }
        found
    }

    /// The type that an impl takes over from its trait. It is nearly always the hidden one of a method that is declared as
    /// `-> impl Trait` and has a body there. The parameters of the type itself come after those of the impl.
    fn default_type(&self, header: ty::TraitRef<'tcx>, of: DefId, item: DefId) -> Option<Ty<'tcx>> {
        let tcx = self.tcx;
        let from = tcx.trait_def(header.def_id).ancestors(tcx, of).ok()?.leaf_def(tcx, item)?;
        if !from.defining_node.is_from_trait() || !from.is_final() {
            return None;
        }
        let (declared, params) = (header.args.len() as u32, tcx.generics_of(of).count() as u32);
        let args = ty::GenericArgs::for_item(tcx, item, |param, _| match header.args.get(param.index as usize) {
            Some(given) => given,
            None => {
                let index = param.index - declared + params;
                tcx.mk_param_from_def(&ty::GenericParamDef { index, ..param.clone() })
            }
        });
        Some(tcx.type_of(item).instantiate(tcx, args).skip_norm_wip())
    }

    /// For messages.
    pub fn show(&self, types: &Types<'_>, term: Term) -> String {
        let view = types.view(term);
        let args: Vec<_> = view.args().map(|arg| self.show(types, arg)).collect();
        let item = || match &self.numbers.borrow().items[view.data() as usize] {
            Item::Def(def) => self.tcx.def_path_str(*def),
            Item::Whole(ty) => ty.to_string(),
            Item::Pattern(pattern) => format!("{pattern:?}"),
        };
        let bits = |letter: char| match view.data() {
            0 => format!("{letter}size"),
            bytes => format!("{letter}{}", bytes * 8),
        };
        let mutable = if view.data() == 1 { "mut " } else { "" };
        match Kind::of(&view) {
            Kind::Int => bits('i'),
            Kind::Uint => bits('u'),
            Kind::Float => bits('f'),
            Kind::Param => format!("#{}", view.data()),
            Kind::Value if view.data() < OTHER_VALUES => view.data().to_string(),
            Kind::Value => format!("{}", self.numbers.borrow().values[(view.data() - OTHER_VALUES) as usize]),
            Kind::Erased => "'_".into(),
            Kind::Hole => "_".into(),
            Kind::Var => format!("?{}", view.data()),
            Kind::Ref => format!("&{mutable}{}", args[0]),
            Kind::Ptr => format!("*{mutable}{}", args[0]),
            Kind::Tuple => format!("({})", args.join(", ")),
            Kind::Slice => format!("[{}]", args[0]),
            Kind::Array => format!("[{}; {}]", args[0], args[1]),
            Kind::Dyn => format!("dyn{}<{}>", view.data(), args.join(", ")),
            Kind::Adt if args.is_empty() => item(),
            Kind::Adt => format!("{}<{}>", item(), args.join(", ")),
            kind @ (Kind::Foreign
            | Kind::Pattern
            | Kind::FnDef
            | Kind::Alias
            | Kind::Rigid
            | Kind::Opaque
            | Kind::Closure
            | Kind::Coroutine
            | Kind::Trait) => {
                format!("{kind:?} {}<{}>", item(), args.join(", "))
            }
            kind if args.is_empty() => format!("{kind:?}"),
            kind => format!("{kind:?}{}<{}>", view.data(), args.join(", ")),
        }
    }
}

/// The first bit is for unsafe functions, the second one for variadic ones. The others tell the ABI, zero for Rust's.
pub fn sort(abi: ExternAbi, is_variadic: bool, safety: Safety) -> u32 {
    let abi = match abi {
        ExternAbi::Rust => 0,
        // Its name as a number.
        other => 1 + (other.as_str().bytes().fold(7u32, |sum, byte| sum.wrapping_mul(31) ^ u32::from(byte)) >> 3),
    };
    abi << 2 | u32::from(is_variadic) << 1 | u32::from(safety.is_unsafe())
}

impl Loader for Items<'_, '_> {
    fn generics(&self, item: Def) -> Generics {
        let generics = self.tcx.generics_of(self.def_id(item));
        let params = (0..generics.count()).map(|n| match generics.param_at(n, self.tcx).kind {
            ty::GenericParamDefKind::Lifetime => ParamKind::Region,
            ty::GenericParamDefKind::Type { .. } => ParamKind::Type,
            ty::GenericParamDefKind::Const { .. } => ParamKind::Const,
        });
        Generics {
            parent: generics.parent.map(|parent| self.def(parent)),
            outer: generics.parent_count,
            params: params.collect(),
        }
    }

    fn clauses(&self, item: Def) -> Vec<Clause> {
        let clauses = self.tcx.clauses_of(self.def_id(item)).instantiate_identity(self.tcx);
        clauses.into_iter().filter_map(|(clause, _)| self.clause(clause.skip_norm_wip(), Aliases::Open)).collect()
    }

    fn signature(&self, function: Def) -> Signature {
        let signature = self.tcx.fn_sig(self.def_id(function)).instantiate_identity().skip_norm_wip().skip_binder();
        let all: Vec<_> = signature.inputs_and_output.iter().map(|ty| self.ty(ty, Aliases::Open)).collect();
        let (&output, inputs) = all.split_last().expect("a signature has an output");
        let tcx = self.tcx;
        let def = self.def_id(function);
        let is_intrinsic = tcx.intrinsic(def).is_some();
        let has_body = match tcx.def_kind(def) {
            DefKind::Ctor(..) => false,
            _ if tcx.is_foreign_item(def) || is_intrinsic => false,
            _ => tcx.trait_of_assoc(def).is_none() || tcx.defaultness(def).has_value(),
        };
        let parts = signature.inputs_and_output.iter().zip(&all);
        let unsized_parts = parts
            .filter(|(ty, _)| !has_body && !ty.has_trivial_sizedness(tcx, SizedTraitKind::Sized))
            .map(|(_, &part)| part);
        Signature {
            inputs: inputs.to_vec(),
            output,
            pointer: self.make(Kind::FnPtr, sort(signature.abi(), signature.c_variadic(), signature.safety()), &all),
            is_variadic: signature.c_variadic(),
            unsized_parts: unsized_parts.collect(),
            needs_features: !tcx.codegen_fn_attrs(def).target_features.is_empty(),
            is_intrinsic,
        }
    }

    fn type_of(&self, item: Def) -> Term {
        self.ty(self.tcx.type_of(self.def_id(item)).instantiate_identity().skip_norm_wip(), Aliases::Open)
    }

    fn adt(&self, adt: Def) -> Adt {
        let tcx = self.tcx;
        let adt = tcx.adt_def(self.def_id(adt));
        let field = |field: &ty::FieldDef| Field {
            name: self.name(field.name),
            ty: self.ty(tcx.type_of(field.did).instantiate_identity().skip_norm_wip(), Aliases::Open),
            visible_in: self.visible_in(field.did),
        };
        let itself = tcx.type_of(adt.did()).instantiate_identity().skip_norm_wip();
        let constraint = adt.sizedness_constraint(tcx, ty::SizedTraitKind::Sized);
        Adt {
            variants: adt
                .variants()
                .iter()
                .map(|of| Variant {
                    fields: of.fields.iter().map(field).collect(),
                    may_grow: of.field_list_has_applicable_non_exhaustive(),
                })
                .collect(),
            is_enum: adt.is_enum(),
            is_union: adt.is_union(),
            may_grow: adt.variant_list_has_applicable_non_exhaustive(),
            is_box: adt.is_box(),
            is_phantom: adt.is_phantom_data(),
            is_fundamental: adt.is_fundamental(),
            discriminant: self.ty(itself.discriminant_ty(tcx), Aliases::Open),
            is_number: adt.is_enum()
                && adt.is_payloadfree()
                && !adt.has_dtor(tcx)
                && !adt.variants().iter().any(ty::VariantDef::field_list_has_applicable_non_exhaustive),
            sized_if: constraint.map(|ty| self.ty(ty.instantiate_identity().skip_norm_wip(), Aliases::Open)),
            inside: if adt.did().is_local() {
                None
            } else {
                tcx.params_in_repr(adt.did()).iter().try_fold(0, |all, param| Some(all | 1u64.checked_shl(param)?))
            },
        }
    }

    fn a_trait(&self, of: Def) -> Trait {
        let tcx = self.tcx;
        let of = self.def_id(of);
        let itself: ty::Clause<'_> = ty::TraitRef::identity(tcx, of).upcast(tcx);
        let supers = elaborate(tcx, [itself]).skip(1);
        let facts = tcx.trait_def(of);
        let is_builtin = facts.deny_explicit_impl
            || tcx.async_fn_trait_kind_from_def_id(of).is_some()
            || tcx.is_lang_item(of, LangItem::TrivialClone);
        Trait {
            members: self.members(of, None).into_iter().map(|(name, member)| (self.name(name), member)).collect(),
            supers: supers.filter_map(|clause| self.clause(clause, Aliases::Open)).collect(),
            known: None,
            is_auto: tcx.trait_is_auto(of),
            is_alias: tcx.trait_is_alias(of),
            is_marker: facts.is_marker,
            is_fundamental: facts.is_fundamental,
            has_rules: has_rules(tcx, of),
            is_builtin,
            skips: Skips {
                arrays: facts.skip_array_during_method_dispatch,
                boxed_slices: facts.skip_boxed_slice_during_method_dispatch,
            },
        }
    }

    fn implementation(&self, of: Def) -> Impl {
        let tcx = self.tcx;
        let of = self.def_id(of);
        let trait_ref = tcx.impl_opt_trait_ref(of).map(|of| of.instantiate_identity().skip_norm_wip());
        let types = tcx.associated_items(of).in_definition_order().filter(|item| item.is_type());
        let types = types.filter_map(|item| {
            let ty = tcx.type_of(item.def_id).instantiate_identity().skip_norm_wip();
            Some((self.def(item.trait_item_def_id()?), self.ty(ty, Aliases::Open)))
        });
        let mut types: HashMap<_, _, Fast> = types.collect();
        if let Some(header) = trait_ref {
            let declared = tcx.associated_items(header.def_id).in_definition_order().filter(|item| item.is_type());
            for item in declared.filter(|item| item.defaultness(tcx).has_value()) {
                let one = self.def(item.def_id);
                if !types.contains_key(&one)
                    && let Some(ty) = self.default_type(header, of, item.def_id)
                {
                    types.insert(one, self.ty(ty, Aliases::Open));
                }
            }
        }
        Impl {
            trait_ref: trait_ref.map(|of| self.trait_ref(of, Aliases::Open)),
            self_type: self.ty(tcx.type_of(of).instantiate_identity().skip_norm_wip(), Aliases::Open),
            is_negative: trait_ref.is_some() && tcx.impl_polarity(of) == ty::ImplPolarity::Negative,
            types,
        }
    }

    fn impls(&self, of: Def) -> Impls {
        self.impls_from(of, |_| true)
    }

    fn inherent(&self, head: TypeHead) -> HashMap<Name, Vec<Member>, Fast> {
        let tcx = self.tcx;
        let mutability = if head.data == 1 { ty::Mutability::Mut } else { ty::Mutability::Not };
        let (item, simple) = match head.kind {
            Kind::Adt | Kind::Foreign => {
                if let Item::Whole(_) = self.numbers.borrow().items[head.data as usize] {
                    return HashMap::default();
                }
                let def = self.def_id(Def(head.data));
                (
                    Some(def),
                    if head.kind == Kind::Adt { SimplifiedType::Adt(def) } else { SimplifiedType::Foreign(def) },
                )
            }
            Kind::Dyn => {
                let principal = self.numbers.borrow().shapes[head.data as usize].principal;
                match principal.map(|of| self.def_id(of)) {
                    Some(principal) => (Some(principal), SimplifiedType::Trait(principal)),
                    None => (None, SimplifiedType::MarkerTraitObject),
                }
            }
            Kind::Bool => (None, SimplifiedType::Bool),
            Kind::Char => (None, SimplifiedType::Char),
            Kind::Str => (None, SimplifiedType::Str),
            Kind::Never => (None, SimplifiedType::Never),
            Kind::Slice => (None, SimplifiedType::Slice),
            Kind::Array => (None, SimplifiedType::Array),
            Kind::Ref => (None, SimplifiedType::Ref(mutability)),
            Kind::Ptr => (None, SimplifiedType::Ptr(mutability)),
            Kind::Int => (
                None,
                SimplifiedType::Int(match head.data {
                    0 => ty::IntTy::Isize,
                    1 => ty::IntTy::I8,
                    2 => ty::IntTy::I16,
                    4 => ty::IntTy::I32,
                    8 => ty::IntTy::I64,
                    _ => ty::IntTy::I128,
                }),
            ),
            Kind::Uint => (
                None,
                SimplifiedType::Uint(match head.data {
                    0 => ty::UintTy::Usize,
                    1 => ty::UintTy::U8,
                    2 => ty::UintTy::U16,
                    4 => ty::UintTy::U32,
                    8 => ty::UintTy::U64,
                    _ => ty::UintTy::U128,
                }),
            ),
            Kind::Float => (
                None,
                SimplifiedType::Float(match head.data {
                    2 => ty::FloatTy::F16,
                    4 => ty::FloatTy::F32,
                    8 => ty::FloatTy::F64,
                    _ => ty::FloatTy::F128,
                }),
            ),
            _ => return HashMap::default(),
        };
        let mut found: HashMap<Name, Vec<Member>, Fast> = HashMap::default();
        let own = item.map_or(&[][..], |item| tcx.inherent_impls(item));
        for &of in own.iter().chain(tcx.incoherent_impls(simple)) {
            for (name, member) in self.members(of, None) {
                let all = found.entry(self.name(name)).or_default();
                if !all.contains(&member) {
                    all.push(member);
                }
            }
        }
        found
    }

    fn in_scope(&self, lookup: Lookup) -> Vec<Member> {
        let (name, traits) = self.numbers.borrow().lookups[lookup.0 as usize].clone();
        let mut found: Vec<Member> = Vec::new();
        for of in traits {
            for (_, member) in self.members(of, Some(name)) {
                if !found.contains(&member) {
                    found.push(member);
                }
            }
        }
        found
    }

    fn bounds(&self, item: Def) -> Bounds {
        let bounds = self.tcx.item_bounds(self.def_id(item)).instantiate_identity().skip_norm_wip();
        // They are asked for only where the type itself is known to be rigid.
        let args = self.args(ty::GenericArgs::identity_for_item(self.tcx, self.def_id(item)), Aliases::Open);
        let itself = self.make(Kind::Alias, item.0, &args);
        let rigid = self.make(Kind::Rigid, item.0, &args);
        let mut found = Vec::new();
        for bound in bounds.iter().filter_map(|bound| self.clause(bound, Aliases::Open)) {
            found.push(self.with_types(|types| match bound {
                Clause::Trait(of) => Clause::Trait(types.exchange(of, itself, rigid)),
                Clause::Projection(of, to) => {
                    Clause::Projection(types.exchange(of, itself, rigid), types.exchange(to, itself, rigid))
                }
            }));
        }
        self.with_types(|types| Bounds::new(types, item, found))
    }

    fn shape(&self, dynamic: u32) -> DynShape {
        self.numbers.borrow().shapes[dynamic as usize].clone()
    }

    fn const_types(&self, item: Def) -> Vec<Term> {
        let own = &self.tcx.generics_of(self.def_id(item)).own_params;
        let own = own.iter().filter(|param| matches!(param.kind, ty::GenericParamDefKind::Const { .. }));
        own.map(|param| {
            let ty = self.tcx.type_of(param.def_id).instantiate_identity().skip_norm_wip();
            self.ty(ty, Aliases::Open)
        })
        .collect()
    }

    fn dyn_rules(&self, of: Def) -> Checks<DynRules> {
        let tcx = self.tcx;
        let of = self.def_id(of);
        let all = supertrait_def_ids(tcx, of).flat_map(|of| tcx.associated_items(of).in_definition_order());
        let types = all.filter(|item| {
            item.is_type()
                && !tcx.generics_require_sized_self(item.def_id)
                && tcx.generics_of(item.def_id).own_params.is_empty()
        });
        let types = types.map(|item| self.def(item.def_id)).collect();
        Ok(DynRules { is_allowed: tcx.is_dyn_compatible(of), types })
    }

    fn is_local(&self, item: Def) -> bool {
        matches!(self.numbers.borrow().items[item.0 as usize], Item::Def(def) if def.is_local())
    }
}
