//! Reads the items of a crate off rustc's HIR for Cortex, as they are written. For spike K10, see [`crate::items`].
//!
//! Names are resolved there, and the lifetimes that may be left out have declarations. Nothing else is decided here.

use std::collections::{HashMap, HashSet};

use frc_base::Term;
use frc_cortex::facts::ParamKind;
use frc_cortex::types::Kind;
use frc_cortex::written::{
    AdtSort, Arg, Args, Bound, Bounded, Const, Constraint, Item, ItemId, ItemKind, Lifetime, Many, Member, MemberKind,
    Needed, Param, ParamId, Says, Ty, TyId, Where, Written,
};
use rustc_abi::ExternAbi;
use rustc_ast::{LitKind, TraitObjectSyntax};
use rustc_attr_ir::{ReprAttr, find_attr};
use rustc_hir::def::{CtorKind, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::{self as hir, PrimTy, QPath};
use rustc_middle::mir::interpret::ErrorHandled;
use rustc_middle::ty::trait_def::TraitSpecializationKind;
use rustc_middle::ty::util::IntTypeExt;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::{DUMMY_SP, Span, sym};

use crate::facts::{Aliases, Items, sort};

type Reads<T> = Result<T, &'static str>;

/// The items of a crate with where they came from.
pub struct Read {
    pub written: Written,
    pub items: Vec<LocalDefId>,
}

/// The control that has to be noticed: one input that a function has and one lifetime are read wrongly.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Wrong {
    Type,
    Lifetime,
}

struct Reader<'a, 'tcx, 's> {
    tcx: TyCtxt<'tcx>,
    items: &'a Items<'tcx, 's>,
    written: Written,
    params: HashMap<LocalDefId, ParamId>,
    ids: HashMap<LocalDefId, ItemId>,
    defs: Vec<LocalDefId>,
    /// What is not read here.
    known: HashSet<LocalDefId>,
    /// Whether the bounds of an `impl Trait` in the inputs of a function are being read.
    is_impl_trait: bool,
}

pub fn read(items: &Items<'_, '_>) -> Read {
    rest(items, Written::default(), Vec::new())
}

/// Adds all items that are not there yet. `defs` are those in `written`.
pub fn rest(items: &Items<'_, '_>, written: Written, defs: Vec<LocalDefId>) -> Read {
    let mut reader = Reader {
        tcx: items.tcx,
        items,
        written,
        params: HashMap::new(),
        ids: HashMap::new(),
        known: defs.iter().copied().collect(),
        defs,
        is_impl_trait: false,
    };
    let tcx = items.tcx;
    let all = tcx.hir_crate_items(());
    for id in all.free_items() {
        reader.free(tcx.hir_item(id));
    }
    for id in all.trait_items() {
        reader.trait_item(tcx.hir_trait_item(id));
    }
    for id in all.impl_items() {
        reader.impl_item(tcx.hir_impl_item(id));
    }
    for id in all.foreign_items() {
        reader.foreign_item(tcx.hir_foreign_item(id));
    }
    Read { written: reader.written, items: reader.defs }
}

/// Changes one type or one lifetime of a signature if `FRC_IGOR_WRONG_ITEMS` says so, in the first function of the crate
/// that has one.
pub fn spoil(Read { written, items }: &mut Read) {
    let wrong = match std::env::var("FRC_IGOR_WRONG_ITEMS").as_deref() {
        Ok("type") => Wrong::Type,
        Ok("lifetime") => Wrong::Lifetime,
        _ => return,
    };
    // The order of the items depends on who read them.
    let mut all: Vec<_> = items.iter().zip(&written.items).collect();
    all.sort_by_key(|(def, _)| def.local_def_index);
    let mut inputs = all.into_iter().filter_map(|(_, item)| match item.kind {
        ItemKind::Function { types, .. } => types.places().next().filter(|_| types.places().len() > 1),
        _ => None,
    });
    let input = inputs.find_map(|place| match (wrong, written.ty(written.lists[place])) {
        (Wrong::Type, _) => Some((place, Ty::Ptr(written.lists[place], false))),
        (_, Ty::Ref(Lifetime::Param(_), to, is_mut)) => Some((place, Ty::Ref(Lifetime::Static, to, is_mut))),
        _ => None,
    });
    if let Some((place, ty)) = input {
        written.lists[place] = written.add_type(ty);
    }
}

pub fn primitive(items: &Items<'_, '_>, ty: PrimTy) -> Term {
    let tcx = items.tcx;
    let ty = match ty {
        PrimTy::Int(int) => ty::Ty::new_int(tcx, int),
        PrimTy::Uint(int) => ty::Ty::new_uint(tcx, int),
        PrimTy::Float(float) => ty::Ty::new_float(tcx, float),
        PrimTy::Str => tcx.types.str_,
        PrimTy::Bool => tcx.types.bool,
        PrimTy::Char => tcx.types.char,
    };
    items.ty(ty, Aliases::Open)
}

/// The value of a constant that is an argument or a length.
pub fn anonymous(items: &Items<'_, '_>, of: LocalDefId) -> Const {
    let tcx = items.tcx;
    if tcx.def_kind(tcx.local_parent(of)) == DefKind::TyAlias && never_ends(tcx, of) {
        // rustc asks for its value when somebody uses the alias, and not before.
        return Const::Other("a constant in a type alias that has no value");
    }
    if has_wrong_value(tcx, of) {
        return Const::Other("a constant with an error in it");
    }
    let kind = ty::AliasConstKind::Anon { def_id: of.to_def_id() };
    let value = ty::AliasConst::new(tcx, kind, ty::GenericArgs::identity_for_item(tcx, of));
    if let ty::AnonConstKind::RepeatExprCount = tcx.anon_const_kind(of) {
        // It can use no parameter, although it is where there are some. So it has a value.
        let env = ty::TypingEnv::post_analysis_no_rigid_aliases(tcx, of);
        if let Ok(Ok(value)) = tcx.const_eval_resolve_for_typeck(env, value, DUMMY_SP) {
            return Const::Value(items.constant(ty::Const::new_value(tcx, value, tcx.types.usize)));
        }
    }
    Const::Value(items.constant(ty::Const::new_alias(tcx, ty::IsRigid::No, value)))
}

/// What a trait or an `impl` declares, without what rustc makes of `-> impl Trait`.
pub fn members(items: &Items<'_, '_>, of: DefId) -> Vec<Member> {
    let tcx = items.tcx;
    let all = tcx.associated_items(of).in_definition_order().filter(|item| !item.is_impl_trait_in_trait());
    let one_of = if tcx.is_trait(of) { tcx.trait_def(of).must_implement_one_of.as_deref() } else { None };
    let is_one_of = |item: &ty::AssocItem| one_of.is_some_and(|all| all.iter().any(|name| name.name == item.name()));
    // A default that only programs with some feature may rely on is none for everybody else.
    let may_miss = |item: &ty::AssocItem| {
        item.defaultness(tcx).has_value()
            && !tcx.lookup_default_body_stability(item.def_id).is_some_and(|stability| stability.level.is_unstable())
    };
    let is_impl = |param: &&ty::GenericParamDef| param.kind.is_synthetic();
    let member = |item: &ty::AssocItem| Member {
        name: items.name(item.name()),
        def: items.def(item.def_id),
        kind: match item.kind {
            ty::AssocKind::Fn { has_self: true, .. } => MemberKind::Method,
            ty::AssocKind::Fn { .. } => MemberKind::Function,
            ty::AssocKind::Const { .. } => MemberKind::Const,
            ty::AssocKind::Type { .. } => MemberKind::Type,
        },
        impls: tcx.generics_of(item.def_id).own_params.iter().filter(is_impl).count() as u32,
        needed: match () {
            () if is_one_of(item) => Needed::OneOf,
            () if may_miss(item) => Needed::No,
            () => Needed::Yes,
        },
    };
    all.map(member).collect()
}

/// Whether something is wrong in the body of a constant. That is a matter of bodies, and rustc still rejects the item that
/// has it.
pub fn has_wrong_value(tcx: TyCtxt<'_>, constant: LocalDefId) -> bool {
    tcx.typeck(constant).tainted_by_errors.is_some()
        || !matches!(tcx.def_kind(constant), DefKind::Static { .. })
            && matches!(tcx.const_eval_poly(constant.to_def_id()), Err(ErrorHandled::Reported(..)))
}

/// Whether a constant cannot have a value, such as `panic!()` or `{ loop {} }`.
fn never_ends(tcx: TyCtxt<'_>, constant: LocalDefId) -> bool {
    let mut value = tcx.hir_body_owned_by(constant).value;
    while let hir::ExprKind::Block(&hir::Block { expr: Some(last), .. }, _) | hir::ExprKind::DropTemps(last) =
        value.kind
    {
        value = last;
    }
    tcx.typeck(constant).expr_ty_opt(value).is_some_and(|ty| ty.is_never())
}

/// Whether the hints for the layout of a type, or its discriminants, need rules that Cortex does not have.
fn has_strange_layout(tcx: TyCtxt<'_>, adt: LocalDefId) -> bool {
    let adt = tcx.adt_def(adt);
    let repr = adt.repr();
    let is_packed = |hint: &&(ReprAttr, Span)| matches!(hint.0, ReprAttr::ReprPacked(_));
    let packed = find_attr!(tcx, adt.did(), Repr { reprs, .. } => reprs.iter().filter(is_packed).count());
    if packed.unwrap_or(0) > usize::from(repr.align.is_none()) {
        return true;
    }
    if !adt.is_enum() || repr.int.is_some() && !adt.variants().is_empty() {
        return false;
    }
    let is_said = |variant: &ty::VariantDef| matches!(variant.discr, ty::VariantDiscr::Explicit(_));
    let has_fields = |variant: &ty::VariantDef| variant.ctor_kind() != Some(CtorKind::Const);
    repr.int.is_some() || adt.variants().iter().any(is_said) && adt.variants().iter().any(has_fields)
}

/// What Cortex does not check about an item, although it can read it.
pub fn unchecked(tcx: TyCtxt<'_>, item: LocalDefId) -> Option<&'static str> {
    let parent = tcx.opt_local_parent(item).filter(|_| tcx.def_kind(item).is_assoc());
    let block = parent.unwrap_or(item).to_def_id();
    if !matches!(tcx.def_kind(block), DefKind::Impl { .. }) {
        return None;
    }
    if tcx.constness(block) != hir::Constness::NotConst {
        return Some("a `const` implementation");
    }
    let of = tcx.impl_opt_trait_id(block)?;
    // Some traits may be implemented only by code that `core` itself makes, such as `derive`.
    let span = tcx.def_span(block);
    let is_ours = tcx.trait_def(of).specialization_kind != TraitSpecializationKind::AlwaysApplicable
        || span.allows_unstable(sym::specialization)
        || span.allows_unstable(sym::min_specialization);
    (!is_ours).then_some("a trait that only `derive` may implement")
}

impl<'tcx> Reader<'_, 'tcx, '_> {
    fn free(&mut self, item: &'tcx hir::Item<'tcx>) {
        let def = item.owner_id.def_id;
        let none = hir::Generics::empty();
        match item.kind {
            hir::ItemKind::Static(mutability, _, ty, _) => {
                let is_shared = self.is_shared(def, mutability);
                self.add(def, None, none, |this| ItemKind::Static { ty: this.ty(ty), is_shared, is_foreign: false });
            }
            hir::ItemKind::Const(_, generics, ty, _) => {
                self.add(def, None, generics, |this| ItemKind::Const { ty: this.ty(ty), has_value: true });
            }
            hir::ItemKind::TyAlias(_, generics, ty) => {
                self.add(def, None, generics, |this| ItemKind::Alias(this.ty(ty)));
            }
            hir::ItemKind::Fn { sig, generics, has_body, .. } => {
                self.add(def, None, generics, |this| this.function(def, &sig, sig.header.abi, has_body));
            }
            hir::ItemKind::Struct(_, generics, ref data) => self.adt(def, AdtSort::Struct, generics, data.fields()),
            hir::ItemKind::Union(_, generics, ref data) => self.adt(def, AdtSort::Union, generics, data.fields()),
            hir::ItemKind::Enum(_, generics, ref data) => {
                let fields = data.variants.iter().flat_map(|variant| variant.data.fields());
                self.adt(def, AdtSort::Enum, generics, fields);
            }
            hir::ItemKind::Trait { is_auto, safety, generics, bounds, .. } => self.add(def, None, generics, |this| {
                let supers = this.bounds(bounds);
                let members = members(this.items, def.to_def_id());
                let members = this.written.members.add(members);
                let is_auto = is_auto == hir::IsAuto::Yes;
                ItemKind::Trait { supers, members, is_auto, is_unsafe: safety.is_unsafe() }
            }),
            hir::ItemKind::Impl(of) => self.add(def, None, of.generics, |this| {
                let mut ty = this.ty(of.self_ty);
                let members = members(this.items, def.to_def_id());
                let members = this.written.members.add(members);
                let mut of_trait = None;
                let mut is_negative = false;
                let mut is_unsafe = false;
                if let Some(header) = of.of_trait {
                    is_negative = matches!(header.polarity, hir::ImplPolarity::Negative(_));
                    is_unsafe = header.safety.is_unsafe();
                    let path = header.trait_ref.path;
                    let found = path.res.opt_def_id().ok_or("an `impl` for something else");
                    match found.and_then(|of| Ok((this.items.def(of), this.last_args(path, of)?))) {
                        Ok(found) => of_trait = Some(found),
                        Err(why) => ty = this.written.add_type(Ty::Other(why)),
                    }
                }
                ItemKind::Impl { of_trait, ty, members, is_negative, is_unsafe }
            }),
            _ => {}
        }
    }

    fn adt(
        &mut self,
        def: LocalDefId,
        sort: AdtSort,
        generics: &'tcx hir::Generics<'tcx>,
        fields: impl IntoIterator<Item = &'tcx hir::FieldDef<'tcx>>,
    ) {
        let repr = self.tcx.adt_def(def).repr();
        let discriminant = if sort == AdtSort::Enum { repr.discr_type().to_ty(self.tcx) } else { self.tcx.types.u8 };
        let discriminant = self.items.ty(discriminant, Aliases::Open);
        self.add(def, None, generics, |this| {
            let mut fields: Vec<_> = fields.into_iter().map(|field| this.ty(field.ty)).collect();
            if has_strange_layout(this.tcx, def) {
                fields.push(this.written.add_type(Ty::Other("hints for a layout that may exclude each other")));
            }
            let (is_packed, is_transparent) = (repr.packed(), repr.transparent());
            ItemKind::Adt { sort, fields: this.written.lists.add(fields), is_packed, is_transparent, discriminant }
        });
    }

    fn is_shared(&self, def: LocalDefId, mutability: ty::Mutability) -> bool {
        mutability.is_not() && !self.tcx.is_thread_local_static(def.to_def_id())
    }

    fn trait_item(&mut self, item: &'tcx hir::TraitItem<'tcx>) {
        let def = item.owner_id.def_id;
        let parent = self.ids.get(&self.tcx.local_parent(def)).copied();
        self.add(def, parent, item.generics, |this| match item.kind {
            hir::TraitItemKind::Const(ty, value) => ItemKind::Const { ty: this.ty(ty), has_value: value.is_some() },
            hir::TraitItemKind::Fn(sig, body) => {
                this.function(def, &sig, sig.header.abi, matches!(body, hir::TraitFn::Provided(_)))
            }
            hir::TraitItemKind::Type(bounds, default) => {
                let default = default.map(|ty| this.ty(ty));
                ItemKind::AssocType { bounds: this.bounds(bounds), default }
            }
        });
    }

    fn impl_item(&mut self, item: &'tcx hir::ImplItem<'tcx>) {
        let def = item.owner_id.def_id;
        let parent = self.ids.get(&self.tcx.local_parent(def)).copied();
        self.add(def, parent, item.generics, |this| match item.kind {
            hir::ImplItemKind::Const(ty, _) => ItemKind::Const { ty: this.ty(ty), has_value: true },
            hir::ImplItemKind::Type(ty) => ItemKind::Alias(this.ty(ty)),
            hir::ImplItemKind::Fn(sig, _) => this.function(def, &sig, sig.header.abi, true),
        });
    }

    fn foreign_item(&mut self, item: &'tcx hir::ForeignItem<'tcx>) {
        let def = item.owner_id.def_id;
        match item.kind {
            hir::ForeignItemKind::Fn(sig, _, generics) => self.add(def, None, generics, |this| {
                let abi = this.tcx.hir_get_foreign_abi(item.hir_id());
                this.function(def, &sig, abi, false)
            }),
            hir::ForeignItemKind::Static(ty, mutability, _) => {
                let is_shared = self.is_shared(def, mutability);
                self.add(def, None, hir::Generics::empty(), |this| ItemKind::Static {
                    ty: this.ty(ty),
                    is_shared,
                    is_foreign: true,
                });
            }
            hir::ForeignItemKind::Type => {}
        }
    }

    fn add(
        &mut self,
        def: LocalDefId,
        parent: Option<ItemId>,
        generics: &'tcx hir::Generics<'tcx>,
        kind: impl FnOnce(&mut Self) -> ItemKind,
    ) {
        if self.known.contains(&def) {
            return;
        }
        let own = self.items.def(def.to_def_id());
        let is_trait = self.tcx.def_kind(def) == DefKind::Trait;
        // First the declarations alone, so that types can mention them.
        let mut params = Vec::with_capacity(generics.params.len() + usize::from(is_trait));
        if is_trait {
            params.push(Param { def: own, kind: ParamKind::Type, default: None, ty: None, is_impl: false });
        }
        params.extend(generics.params.iter().map(|param| self.declared(param)));
        let params = self.written.params.add(params);
        let mut places = params.places();
        if is_trait {
            let place = places.next().expect("`Self` was just added");
            self.params.insert(def, ParamId(place));
        }
        for (param, place) in generics.params.iter().zip(places.clone()) {
            self.params.insert(param.def_id, ParamId(place));
        }
        for (param, place) in generics.params.iter().zip(places) {
            let (default, ty) = match param.kind {
                hir::GenericParamKind::Lifetime { .. } => continue,
                hir::GenericParamKind::Type { default, .. } => (default.map(|ty| Arg::Type(self.ty(ty))), None),
                hir::GenericParamKind::Const { ty, default, .. } => {
                    let default = default.map(|value| Arg::Const(self.constant(value, Some(param.def_id.to_def_id()))));
                    (default, Some(self.ty(ty)))
                }
            };
            let declared = &mut self.written.params[place];
            declared.default = default;
            declared.ty = ty;
        }
        let wheres: Vec<_> = generics.predicates.iter().map(|one| self.one_where(one)).collect();
        let wheres = self.written.wheres.add(wheres);
        let kind = kind(self);
        let name = self.tcx.opt_item_name(def.to_def_id()).map(|name| self.items.name(name));
        let id = self.written.add_item(Item { def: own, name, parent, params, wheres, kind });
        self.ids.insert(def, id);
        self.defs.push(def);
    }

    fn declared(&self, param: &hir::GenericParam<'_>) -> Param {
        let kind = match param.kind {
            hir::GenericParamKind::Lifetime { .. } => ParamKind::Region,
            hir::GenericParamKind::Type { .. } => ParamKind::Type,
            hir::GenericParamKind::Const { .. } => ParamKind::Const,
        };
        let is_impl = matches!(param.kind, hir::GenericParamKind::Type { synthetic: true, .. });
        Param { def: self.items.def(param.def_id.to_def_id()), kind, default: None, ty: None, is_impl }
    }

    /// The lifetimes of `for<'a>`.
    fn binder(&mut self, params: &[hir::GenericParam<'_>]) -> Many<Param> {
        let all: Vec<_> = params.iter().map(|param| self.declared(param)).collect();
        let all = self.written.params.add(all);
        self.params.extend(params.iter().map(|param| param.def_id).zip(all.places().map(ParamId)));
        all
    }

    fn one_where(&mut self, one: &'tcx hir::WherePredicate<'tcx>) -> Where {
        match one.kind {
            hir::WherePredicateKind::BoundPredicate(one) => {
                let binds = self.binder(one.bound_generic_params);
                let of = Bounded::Type(self.ty(one.bounded_ty));
                self.is_impl_trait = one.origin == hir::PredicateOrigin::ImplTrait;
                let bounds = self.bounds(one.bounds);
                self.is_impl_trait = false;
                Where { of, bounds, binds }
            }
            hir::WherePredicateKind::RegionPredicate(one) => {
                let of = Bounded::Lifetime(self.lifetime(one.lifetime).unwrap_or(Lifetime::Default));
                Where { of, bounds: self.bounds(one.bounds), binds: Many::NONE }
            }
        }
    }

    fn function(&mut self, def: LocalDefId, sig: &hir::FnSig<'tcx>, abi: ExternAbi, has_body: bool) -> ItemKind {
        let mut all = self.signature(sig.decl);
        if abi == ExternAbi::RustCall {
            all.push(self.written.add_type(Ty::Other("the `rust-call` ABI")));
        }
        ItemKind::Function {
            types: self.written.lists.add(all),
            sort: sort(abi, sig.decl.c_variadic(), sig.header.safety()),
            has_body,
            is_method: self.tcx.opt_associated_item(def.to_def_id()).is_some_and(|item| item.is_method()),
        }
    }

    /// The inputs, then the output.
    fn signature(&mut self, decl: &hir::FnDecl<'tcx>) -> Vec<TyId> {
        let mut all: Vec<_> = decl.inputs.iter().map(|ty| self.ty(ty)).collect();
        all.push(match decl.output {
            hir::FnRetTy::Return(ty) => self.ty(ty),
            hir::FnRetTy::DefaultReturn(_) => self.written.add_type(Ty::Tuple(Many::NONE)),
        });
        all
    }

    fn ty(&mut self, ty: &hir::Ty<'tcx>) -> TyId {
        let ty = self.read_ty(ty).unwrap_or_else(Ty::Other);
        self.written.add_type(ty)
    }

    fn read_ty(&mut self, ty: &hir::Ty<'tcx>) -> Reads<Ty> {
        Ok(match ty.kind {
            hir::TyKind::Slice(of) => Ty::Slice(self.ty(of)),
            hir::TyKind::Array(of, count) => {
                let count = self.constant(count, None);
                Ty::Array(self.ty(of), count)
            }
            hir::TyKind::Ptr(to, mutability) => Ty::Ptr(self.ty(to), mutability.is_mut()),
            hir::TyKind::Ref(lifetime, to, mutability) => {
                let lifetime = self.lifetime(lifetime)?;
                Ty::Ref(lifetime, self.ty(to), mutability.is_mut())
            }
            hir::TyKind::FnPtr(of) => {
                let binds = self.binder(of.generic_params);
                let all = self.signature(of.decl);
                Ty::FnPtr(self.written.lists.add(all), sort(of.abi, of.decl.c_variadic(), of.safety), binds)
            }
            hir::TyKind::Never => Ty::Leaf(self.items.with_types(|types| types.common.never)),
            hir::TyKind::Tup(parts) => {
                let parts: Vec<_> = parts.iter().map(|part| self.ty(part)).collect();
                Ty::Tuple(self.written.lists.add(parts))
            }
            hir::TyKind::TraitObject(_, lifetime)
                if lifetime.tag() == TraitObjectSyntax::None && ty.span.edition().at_least_rust_2021() =>
            {
                return Err("a trait in the place of a type");
            }
            hir::TyKind::TraitObject(bounds, lifetime) => {
                let bounds: Vec<_> = bounds.iter().map(|bound| self.poly(bound)).collect();
                let bounds = self.written.bounds.add(bounds);
                Ty::Dyn(bounds, self.lifetime(lifetime.pointer())?)
            }
            hir::TyKind::Path(QPath::TypeRelative(of, segment)) => {
                let of = self.ty(of);
                Ty::Shorthand { of, item: self.items.name(segment.ident.name), args: self.args(segment, None)? }
            }
            hir::TyKind::Path(QPath::Resolved(of, path)) => self.path(of, path)?,
            hir::TyKind::OpaqueDef(_) => return Err("a hidden type"),
            hir::TyKind::Infer(()) => return Err("a type that is left out"),
            hir::TyKind::Pat(..) => return Err("a pattern type"),
            _ => return Err("another written type"),
        })
    }

    fn path(&mut self, of: Option<&'tcx hir::Ty<'tcx>>, path: &'tcx hir::Path<'tcx>) -> Reads<Ty> {
        let tcx = self.tcx;
        Ok(match path.res {
            Res::PrimTy(ty) => Ty::Leaf(primitive(self.items, ty)),
            Res::Def(DefKind::Struct | DefKind::Enum | DefKind::Union, def) => {
                Ty::Adt(self.items.def(def), self.last_args(path, def)?)
            }
            Res::Def(DefKind::TyAlias, def) => Ty::Alias(self.items.def(def), self.last_args(path, def)?),
            Res::Def(DefKind::ForeignTy, def) => {
                let def = self.items.def(def).0;
                Ty::Leaf(self.items.with_types(|types| types.leaf(Kind::Foreign, def)))
            }
            Res::Def(DefKind::TyParam, def) | Res::SelfTyParam { trait_: def } => Ty::Param(self.param(def)?),
            Res::SelfTyAlias { alias_to, .. } => Ty::SelfType(self.items.def(alias_to)),
            Res::Def(DefKind::AssocTy, def) => {
                let of = self.ty(of.ok_or("an associated type of nothing")?);
                let of_trait = tcx.parent(def);
                let [.., segment, _] = path.segments else { return Err("an associated type without a trait") };
                let trait_args = self.args(segment, Some(of_trait))?;
                let args = self.last_args(path, def)?;
                Ty::Projection { of, of_trait: self.items.def(of_trait), trait_args, item: self.items.def(def), args }
            }
            _ => return Err("another path"),
        })
    }

    fn param(&self, def: DefId) -> Reads<ParamId> {
        let known = def.as_local().and_then(|def| self.params.get(&def));
        known.copied().ok_or("a parameter that nobody declared")
    }

    fn lifetime(&self, lifetime: &hir::Lifetime) -> Reads<Lifetime> {
        match lifetime.kind {
            hir::LifetimeKind::Static => Ok(Lifetime::Static),
            hir::LifetimeKind::Param(def) if self.is_impl_trait && self.is_unstable(lifetime, def) => {
                Err("a lifetime without a name in `impl Trait`")
            }
            hir::LifetimeKind::Param(def) => self.param(def.to_def_id()).map(Lifetime::Param),
            hir::LifetimeKind::ImplicitObjectLifetimeDefault => Ok(Lifetime::Default),
            hir::LifetimeKind::Infer | hir::LifetimeKind::Error(_) => Err("a lifetime that is left out"),
        }
    }

    /// Whether a lifetime in `impl Trait` is one that the function has because somebody left out a name. For the rule,
    /// see `rustc_hir_analysis/src/collect/resolve_bound_vars.rs`.
    fn is_unstable(&self, lifetime: &hir::Lifetime, param: LocalDefId) -> bool {
        let tcx = self.tcx;
        let is_elided =
            |all: &hir::Generics<'_>| all.params.iter().any(|one| one.def_id == param && one.is_elided_lifetime());
        tcx.hir_get_generics(tcx.local_parent(param)).is_some_and(is_elided)
            && !tcx.asyncness(lifetime.hir_id.owner.def_id).is_async()
            && !tcx.features().anonymous_lifetime_in_impl_trait()
    }

    fn last_args(&mut self, path: &'tcx hir::Path<'tcx>, of: DefId) -> Reads<Args> {
        path.segments.last().map_or(Ok(Args::NONE), |segment| self.args(segment, Some(of)))
    }

    fn args(&mut self, segment: &'tcx hir::PathSegment<'tcx>, of: Option<DefId>) -> Reads<Args> {
        segment.args.map_or(Ok(Args::NONE), |args| self.read_args(args, of))
    }

    /// `of` is the item that has the parameters, if that is known.
    fn read_args(&mut self, args: &'tcx hir::GenericArgs<'tcx>, of: Option<DefId>) -> Reads<Args> {
        if args.parenthesized == hir::GenericArgsParentheses::ReturnTypeNotation {
            return Err("the type that a function returns");
        }
        let tcx = self.tcx;
        let params = of.filter(|_| args.args.iter().any(|arg| matches!(arg, hir::GenericArg::Const(_))));
        let params = params.map(|of| {
            let generics = tcx.generics_of(of);
            &generics.own_params[usize::from(generics.has_own_self())..]
        });
        let mut list = Vec::with_capacity(args.args.len());
        for (n, arg) in args.args.iter().enumerate() {
            list.push(match arg {
                hir::GenericArg::Lifetime(one) => Arg::Lifetime(self.lifetime(one)?),
                hir::GenericArg::Type(ty) => Arg::Type(self.ty(ty.as_unambig_ty())),
                hir::GenericArg::Const(value) => {
                    let param = params.and_then(|params| params.get(n)).map(|param| param.def_id);
                    Arg::Const(self.constant(value.as_unambig_ct(), param))
                }
                hir::GenericArg::Infer(_) => return Err("an argument that is left out"),
            });
        }
        let mut constraints = Vec::with_capacity(args.constraints.len());
        for one in args.constraints {
            constraints.push(Constraint {
                item: self.items.name(one.ident.name),
                args: self.read_args(one.gen_args, None)?,
                says: match one.kind {
                    hir::AssocItemConstraintKind::Equality { term: hir::Term::Ty(ty) } => Says::Is(self.ty(ty)),
                    hir::AssocItemConstraintKind::Equality { term: hir::Term::Const(_) } => {
                        Says::Other("an associated constant that is given")
                    }
                    hir::AssocItemConstraintKind::Bound { bounds } => Says::Has(self.bounds(bounds)),
                },
            });
        }
        let (list, constraints) = (self.written.args.add(list), self.written.constraints.add(constraints));
        Ok(Args { list, constraints, is_open: false })
    }

    fn bounds(&mut self, bounds: hir::GenericBounds<'tcx>) -> Many<Bound> {
        let mut all = Vec::with_capacity(bounds.len());
        for bound in bounds {
            all.push(match bound {
                hir::GenericBound::Trait(bound) => self.poly(bound),
                hir::GenericBound::Outlives(one) => self.lifetime(one).map_or_else(Bound::Other, Bound::Outlives),
                hir::GenericBound::Use(..) => continue,
            });
        }
        self.written.bounds.add(all)
    }

    fn poly(&mut self, bound: &hir::PolyTraitRef<'tcx>) -> Bound {
        let binds = self.binder(bound.bound_generic_params);
        let path = bound.trait_ref.path;
        let Res::Def(DefKind::Trait, of) = path.res else { return Bound::Other("an alias of traits") };
        if let hir::BoundConstness::Always(_) = bound.modifiers.constness {
            return Bound::Other("a `const` bound");
        }
        let def = self.items.def(of);
        match bound.modifiers.polarity {
            hir::BoundPolarity::Maybe(_) => Bound::Maybe(def),
            hir::BoundPolarity::Negative(_) => Bound::Other("a negative bound"),
            hir::BoundPolarity::Positive => {
                self.last_args(path, of).map_or_else(Bound::Other, |args| Bound::Trait(def, args, binds))
            }
        }
    }

    /// `param` is the one that the constant is for. Lengths have none.
    fn constant(&self, value: &hir::ConstArg<'tcx>, param: Option<DefId>) -> Const {
        let tcx = self.tcx;
        match value.kind {
            hir::ConstArgKind::Path(QPath::Resolved(None, path)) => match path.res {
                Res::Def(DefKind::ConstParam, def) => self.param(def).map_or_else(Const::Other, Const::Param),
                _ => Const::Other("a constant that is an argument"),
            },
            hir::ConstArgKind::Literal { lit: LitKind::Int(value, _), negated: false } => {
                let ty = param.map_or(tcx.types.usize, |param| tcx.type_of(param).skip_binder());
                let env = ty::TypingEnv::fully_monomorphized();
                Const::Value(self.items.constant(ty::Const::from_bits(tcx, value.get(), env, ty)))
            }
            hir::ConstArgKind::Literal { lit: LitKind::Bool(value), .. } => {
                Const::Value(self.items.constant(ty::Const::from_bool(tcx, value)))
            }
            hir::ConstArgKind::Anon(of) => anonymous(self.items, of.def_id),
            _ => Const::Other("a constant that is an argument"),
        }
    }
}
