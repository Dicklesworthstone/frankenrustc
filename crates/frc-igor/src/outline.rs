//! Collects the outline of a crate with Cortex, and compares it with rustc's. For spike K10, see [`crate::items`].

use std::cell::{Cell, OnceCell};
use std::collections::HashMap;
use std::fmt::Write;
use std::time::Instant;

use frc_base::{Interner, Term, Terms};
use frc_cortex::collect::{
    Abroad, Clauses, Collector, Fact, Fields, Function, OUTSIDE, ObjectDefault, Outline, Param, Part, Region, Sizes,
    Supers, Whole,
};
use frc_cortex::exact::Exact;
use frc_cortex::facts::{
    Adt, Bounds, Clause, DynRules, DynShape, Fast, Generics, Impl, Impls, Known, Loader, Lookup, Member, ParamKind,
    Signature, Trait, TypeHead, World,
};
use frc_cortex::home::Home;
use frc_cortex::infer::{Checks, Stop};
use frc_cortex::types::{Def, Name, Types};
use frc_cortex::variance::Use;
use frc_cortex::wellformed::Checker;
use frc_cortex::written::{Item, ItemId, ItemKind};
use rustc_attr_ir::find_attr;
use rustc_data_structures::fx::{FxHashSet, FxIndexMap};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::middle::resolve_bound_vars::ObjectLifetimeDefault;
use rustc_middle::ty::elaborate::elaborate;
use rustc_middle::ty::{self, Ty, TyCtxt, Upcast};
use rustc_span::Symbol;

use crate::clock;
use crate::facts::{Aliases, Items, known};
use crate::lower::binder_depth;
use crate::read::{self, How};
use crate::resolve;
use crate::written::{self, Read};

/// Tells Cortex about other crates, and how long that took. rustc's time for the same is not counted either.
pub struct Elsewhere<'a, 'tcx, 's> {
    items: &'a Items<'tcx, 's>,
    /// In nanoseconds.
    pub spent: Cell<u64>,
}

impl<'a, 'tcx, 's> Elsewhere<'a, 'tcx, 's> {
    /// An outline without any item yet. There is none in a crate without `Sized`.
    pub fn outline(items: &'a Items<'tcx, 's>) -> Option<Outline<Self>> {
        let trait_of = |one| known(items.tcx, one).map(|def| items.def(def));
        let sized = trait_of(Known::Sized)?;
        let sizes =
            Sizes { sized, meta_sized: trait_of(Known::MetaSized)?, pointee_sized: trait_of(Known::PointeeSized)? };
        Some(Outline::new(Elsewhere { items, spent: Cell::new(0) }, sizes))
    }

    fn clocked<T>(&self, act: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let result = act();
        self.spent.set(self.spent.get() + start.elapsed().as_nanos() as u64);
        result
    }
}

impl Abroad for Elsewhere<'_, '_, '_> {
    fn params(&self, item: Def) -> Vec<Param> {
        self.clocked(|| params(self.items, self.items.def_id(item)))
    }

    fn whole(&self, item: Def) -> Whole {
        self.clocked(|| type_of(self.items, self.items.def_id(item)))
    }

    fn supers(&self, of: Def) -> Supers {
        self.clocked(|| supers(self.items, self.items.def_id(of)))
    }

    fn dynamic(&self, shape: DynShape) -> u32 {
        self.items.shape_number(shape)
    }

    fn rules(&self, item: Def) -> Clauses {
        self.clocked(|| {
            let (tcx, mut pool) = (self.items.tcx, Pool::new(self.items));
            let all = tcx.clauses_of(self.items.def_id(item)).instantiate_identity(tcx);
            let list = all.into_iter().filter_map(|(clause, _)| pool.fact(clause.skip_norm_wip())).collect();
            Clauses::new(list, pool.regions)
        })
    }

    fn declared(&self, item: Def) -> Clauses {
        self.clocked(|| declared(self.items, self.items.def_id(item)))
    }

    fn function(&self, function: Def) -> Function {
        self.clocked(|| signature(self.items, self.items.def_id(function)))
    }

    fn fields(&self, adt: Def) -> Fields {
        self.clocked(|| {
            let (tcx, mut pool) = (self.items.tcx, Pool::new(self.items));
            let all = tcx.adt_def(self.items.def_id(adt)).all_fields();
            let list = all.map(|field| {
                let ty = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
                pool.part(self.items.ty(ty, Aliases::Open), |pool| pool.ty(ty))
            });
            let list = list.collect();
            Fields::new(list, pool.regions)
        })
    }

    fn uses(&self, adt: Def) -> Vec<Use> {
        self.clocked(|| {
            let all = self.items.tcx.variances_of(self.items.def_id(adt)).iter().map(|one| match one {
                ty::Bivariant => Use::NONE,
                ty::Covariant => Use::SAME,
                ty::Contravariant => Use::REVERSED,
                ty::Invariant => Use::EQUAL,
            });
            all.collect()
        })
    }

    fn header(&self, of: Def) -> Option<Whole> {
        self.clocked(|| header(self.items, self.items.def_id(of)))
    }

    fn values(&self, of: Def) -> Vec<(Def, Whole)> {
        self.clocked(|| {
            let all = self.items.tcx.associated_items(self.items.def_id(of)).in_definition_order();
            let types = all.filter(|item| item.is_type());
            types
                .filter_map(|item| Some((self.items.def(item.trait_item_def_id()?), type_of(self.items, item.def_id))))
                .collect()
        })
    }
}

/// The same for the checks of items. Cortex adds the implementations of this crate itself.
impl Loader for Elsewhere<'_, '_, '_> {
    fn generics(&self, item: Def) -> Generics {
        self.clocked(|| self.items.generics(item))
    }

    fn clauses(&self, item: Def) -> Vec<Clause> {
        self.clocked(|| self.items.clauses(item))
    }

    fn signature(&self, function: Def) -> Signature {
        self.clocked(|| self.items.signature(function))
    }

    fn type_of(&self, item: Def) -> Term {
        self.clocked(|| self.items.type_of(item))
    }

    fn adt(&self, adt: Def) -> Adt {
        self.clocked(|| self.items.adt(adt))
    }

    fn a_trait(&self, of: Def) -> Trait {
        self.clocked(|| self.items.a_trait(of))
    }

    fn implementation(&self, of: Def) -> Impl {
        self.clocked(|| self.items.implementation(of))
    }

    fn impls(&self, of: Def) -> Impls {
        self.clocked(|| self.items.impls_from(of, |one| !one.is_local()))
    }

    fn inherent(&self, head: TypeHead) -> HashMap<Name, Vec<Member>, Fast> {
        self.clocked(|| self.items.inherent(head))
    }

    fn in_scope(&self, lookup: Lookup) -> Vec<Member> {
        self.clocked(|| self.items.in_scope(lookup))
    }

    fn bounds(&self, item: Def) -> Bounds {
        self.clocked(|| self.items.bounds(item))
    }

    fn shape(&self, dynamic: u32) -> DynShape {
        self.items.shape(dynamic)
    }

    fn const_types(&self, item: Def) -> Vec<Term> {
        self.clocked(|| self.items.const_types(item))
    }

    fn dyn_rules(&self, of: Def) -> Checks<DynRules> {
        self.clocked(|| self.items.dyn_rules(of))
    }

    fn is_local(&self, item: Def) -> bool {
        self.items.is_local(item)
    }
}

fn params(items: &Items<'_, '_>, item: DefId) -> Vec<Param> {
    let generics = items.tcx.generics_of(item);
    let own_self = usize::from(generics.has_own_self());
    let param = |param: &ty::GenericParamDef| {
        let (kind, has_default) = match param.kind {
            ty::GenericParamDefKind::Lifetime => (ParamKind::Region, false),
            ty::GenericParamDefKind::Type { has_default, .. } => (ParamKind::Type, has_default),
            ty::GenericParamDefKind::Const { has_default, .. } => (ParamKind::Const, has_default),
        };
        let object = match kind {
            ParamKind::Type => match items.tcx.object_lifetime_default(param.def_id) {
                ObjectLifetimeDefault::Empty | ObjectLifetimeDefault::Static => ObjectDefault::Static,
                ObjectLifetimeDefault::Ambiguous => ObjectDefault::Ambiguous,
                ObjectLifetimeDefault::Param(of) => {
                    let place = generics.own_params[own_self..].iter().position(|one| one.def_id == of);
                    place.map_or(ObjectDefault::Ambiguous, |place| ObjectDefault::Arg(place as u32))
                }
            },
            _ => ObjectDefault::Static,
        };
        Param { def: items.def(param.def_id), kind, has_default, is_impl: param.kind.is_synthetic(), object }
    };
    generics.own_params.iter().map(param).collect()
}

fn supers(items: &Items<'_, '_>, of: DefId) -> Supers {
    let tcx = items.tcx;
    let itself: ty::Clause<'_> = ty::TraitRef::identity(tcx, of).upcast(tcx);
    let mut pool = Pool::new(items);
    // The first one is the trait itself.
    let list: Vec<_> = elaborate(tcx, [itself]).skip(1).filter_map(|clause| pool.fact(clause)).collect();
    let self_param = items.ty(tcx.types.self_param, Aliases::Open);
    let outlives = list.iter().filter_map(|fact| match *fact {
        Fact::Outlives(part, region) if part.term == self_param => Some(region),
        _ => None,
    });
    Supers {
        members: written::members(items, of),
        outlives: outlives.collect(),
        clauses: Clauses::new(list, pool.regions),
        is_auto: tcx.trait_is_auto(of),
        is_unsafe: tcx.trait_def(of).safety.is_unsafe(),
        fits_dyn: Some(tcx.is_dyn_compatible(of)),
    }
}

fn type_of(items: &Items<'_, '_>, item: DefId) -> Whole {
    let tcx = items.tcx;
    if let DefKind::ConstParam = tcx.def_kind(item) {
        let value = tcx.const_param_default(item).instantiate_identity().skip_norm_wip();
        return Whole { term: items.constant(value), regions: Vec::new() };
    }
    whole(items, tcx.type_of(item).instantiate_identity().skip_norm_wip())
}

fn whole<'tcx>(items: &Items<'tcx, '_>, ty: Ty<'tcx>) -> Whole {
    let mut pool = Pool::new(items);
    pool.ty(ty);
    Whole { term: items.ty(ty, Aliases::Open), regions: pool.regions }
}

fn signature(items: &Items<'_, '_>, function: DefId) -> Function {
    let signature = items.tcx.fn_sig(function).instantiate_identity().skip_norm_wip();
    let late = signature.bound_vars().iter().map(|one| match one {
        ty::BoundVariableKind::Region(ty::BoundRegionKind::Named(def)) => items.def(def),
        other => unreachable!("{other:?} is a parameter of a function"),
    });
    // The lifetimes that the function declares are not those of a type.
    let mut pool = Pool::new(items);
    signature.skip_binder().inputs_and_output.iter().for_each(|ty| pool.ty(ty));
    let term = items.ty(Ty::new_fn_ptr(items.tcx, signature), Aliases::Open);
    Function { late: late.collect(), pointer: Whole { term, regions: pool.regions } }
}

/// The trait that an `impl` is for.
fn header(items: &Items<'_, '_>, of: DefId) -> Option<Whole> {
    let of = items.tcx.impl_opt_trait_ref(of)?.instantiate_identity().skip_norm_wip();
    let mut pool = Pool::new(items);
    pool.args(of.args);
    Some(Whole { term: items.trait_ref(of, Aliases::Open), regions: pool.regions })
}

/// The bounds of an associated type.
fn declared(items: &Items<'_, '_>, item: DefId) -> Clauses {
    let mut pool = Pool::new(items);
    let all = items.tcx.explicit_item_bounds(item).skip_binder();
    let list = all.iter().filter_map(|&(clause, _)| pool.fact(clause)).collect();
    Clauses::new(list, pool.regions)
}

/// Lifetimes in the order that [`Whole`] describes.
struct Pool<'a, 'tcx, 's> {
    items: &'a Items<'tcx, 's>,
    regions: Vec<Region>,
    /// How many function pointers and `dyn` types are around the current place.
    depth: u16,
}

impl<'a, 'tcx, 's> Pool<'a, 'tcx, 's> {
    fn new(items: &'a Items<'tcx, 's>) -> Self {
        Pool { items, regions: Vec::new(), depth: 0 }
    }

    fn region(&self, region: ty::Region<'tcx>) -> Region {
        match region.kind() {
            ty::ReStatic => Region::Static,
            ty::ReEarlyParam(param) => Region::Param(param.index),
            ty::ReBound(up, ty::BoundRegion { kind: ty::BoundRegionKind::Named(def), .. }) => {
                let up = u16::try_from(binder_depth(up)).ok().filter(|&up| up < self.depth);
                Region::Bound(self.items.def(def), up.unwrap_or(OUTSIDE))
            }
            // Its item is rejected, so it does not matter that this is equal to another one.
            ty::ReError(_) => Region::Static,
            other => unreachable!("{other:?} in the outline of an item"),
        }
    }

    fn args(&mut self, args: ty::GenericArgs<'tcx>) {
        for arg in args {
            match arg.kind() {
                ty::GenericArgKind::Lifetime(region) => self.regions.push(self.region(region)),
                ty::GenericArgKind::Type(ty) => self.ty(ty),
                ty::GenericArgKind::Const(_) => {}
            }
        }
    }

    fn ty(&mut self, ty: Ty<'tcx>) {
        match ty.kind() {
            ty::Ref(region, to, _) => {
                self.regions.push(self.region(region));
                self.ty(to);
            }
            ty::Adt(_, args) => self.args(args),
            ty::RawPtr(of, _) | ty::Slice(of) | ty::Array(of, _) | ty::Pat(of, _) => self.ty(of),
            ty::Tuple(parts) => parts.iter().for_each(|part| self.ty(part)),
            ty::FnPtr(tys, _) => {
                self.depth += 1;
                tys.skip_binder().inputs_and_output.iter().for_each(|ty| self.ty(ty));
                self.depth -= 1;
            }
            ty::Dynamic(bounds, region) => {
                // For rustc, the lifetime of the type itself is not inside of it.
                let own = match self.region(region) {
                    Region::Bound(def, up) if up != OUTSIDE => Region::Bound(def, up + 1),
                    other => other,
                };
                self.depth += 1;
                let mut types = Vec::new();
                for bound in bounds {
                    match bound.skip_binder() {
                        ty::ExistentialPredicate::Trait(of) => self.args(of.args),
                        ty::ExistentialPredicate::Projection(of) => types.push((self.items.def(of.def_id), of.term)),
                        ty::ExistentialPredicate::AutoTrait(_) => {}
                    }
                }
                types.sort_by_key(|one| one.0);
                types.into_iter().filter_map(|one| one.1.as_type()).for_each(|ty| self.ty(ty));
                self.depth -= 1;
                self.regions.push(own);
            }
            ty::Alias(_, alias) => match alias.kind {
                ty::AliasTyKind::Projection { .. } | ty::AliasTyKind::Opaque { .. } => self.args(alias.args),
                ty::AliasTyKind::Free { def_id } => {
                    let tcx = self.items.tcx;
                    self.ty(tcx.type_of(def_id).instantiate(tcx, alias.args).skip_norm_wip());
                }
                ty::AliasTyKind::Inherent { .. } => {}
            },
            _ => {}
        }
    }

    fn part(&mut self, term: Term, add: impl FnOnce(&mut Self)) -> Part {
        let start = self.regions.len();
        add(self);
        Part::new(term, start, self.regions.len())
    }

    /// Nothing for a clause that Cortex does not have. Those are only for features.
    fn fact(&mut self, clause: ty::Clause<'tcx>) -> Option<Fact> {
        let items = self.items;
        Some(match clause.kind().skip_binder() {
            ty::ClauseKind::Trait(of) if of.polarity == ty::ClausePolarity::Positive => {
                let term = items.trait_ref(of.trait_ref, Aliases::Open);
                Fact::Trait(self.part(term, |this| this.args(of.trait_ref.args)))
            }
            ty::ClauseKind::Projection(of) => {
                let to = of.term.as_type()?;
                let alias = of.projection_term.expect_ty();
                let alias = Ty::new_alias(items.tcx, ty::IsRigid::No, alias);
                let of = self.part(items.ty(alias, Aliases::Open), |this| this.ty(alias));
                Fact::Projection(of, self.part(items.ty(to, Aliases::Open), |this| this.ty(to)))
            }
            ty::ClauseKind::TypeOutlives(ty::OutlivesClause(of, region)) => {
                let of = self.part(items.ty(of, Aliases::Open), |this| this.ty(of));
                Fact::Outlives(of, self.region(region))
            }
            ty::ClauseKind::RegionOutlives(ty::OutlivesClause(one, other)) => {
                Fact::Longer(self.region(one), self.region(other))
            }
            ty::ClauseKind::WellFormed(term) => {
                let ty = term.as_type()?;
                Fact::WellFormed(self.part(items.ty(ty, Aliases::Open), |this| this.ty(ty)))
            }
            ty::ClauseKind::ConstArgHasType(value, ty) => {
                let ty::ConstKind::Param(param) = value.kind() else { return None };
                Fact::ConstType(param.index, items.ty(ty, Aliases::Open))
            }
            _ => return None,
        })
    }
}

/// What one side says about something, ready to be compared.
type Said = Vec<(String, Whole)>;

struct Comparison<'a, 'tcx, 's> {
    items: &'a Items<'tcx, 's>,
    types: &'a Types<'s>,
}

impl Comparison<'_, '_, '_> {
    fn show(&self, whole: &Whole) -> String {
        format!("{} {:?}", self.items.show(self.types, whole.term), whole.regions)
    }

    fn whole(&self, what: &str, ours: Option<&Whole>, theirs: &Whole) -> Result<(), String> {
        match ours {
            Some(ours) if ours == theirs => Ok(()),
            Some(ours) => Err(format!("{what}: {} instead of {}", self.show(ours), self.show(theirs))),
            None => Err(format!("{what}: nothing")),
        }
    }

    /// Each fact with its lifetimes, as terms that can be compared.
    fn said(&self, clauses: &Clauses, facts: &[Fact]) -> Said {
        let whole = |part: Part| Whole { term: part.term, regions: clauses.regions(part).to_vec() };
        let unit = self.types.common.unit;
        let all = facts.iter().flat_map(|fact| match *fact {
            Fact::Trait(of) => vec![("trait".to_owned(), whole(of))],
            Fact::Projection(of, to) => {
                let (of, mut to) = (whole(of), whole(to));
                // Both together are one statement.
                to.regions.extend(&of.regions);
                vec![(format!("{:?} is", of.term), to)]
            }
            Fact::Outlives(of, region) => vec![(format!("outlives {region:?}"), whole(of))],
            Fact::Longer(one, other) => {
                vec![("longer".to_owned(), Whole { term: unit, regions: vec![one, other] })]
            }
            Fact::WellFormed(of) => vec![("well-formed".to_owned(), whole(of))],
            Fact::ConstType(number, ty) => vec![(format!("#{number} has"), Whole { term: ty, regions: Vec::new() })],
        });
        all.collect()
    }

    /// The order does not matter, and neither does how often something is said.
    fn clauses(&self, what: &str, ours: &Said, theirs: &Said) -> Result<(), String> {
        let missing = theirs.iter().find(|one| !ours.contains(one));
        let extra = ours.iter().find(|one| !theirs.contains(one));
        let show = |one: Option<&(String, Whole)>| one.map(|(sort, whole)| format!("{sort} {}", self.show(whole)));
        match (show(missing), show(extra)) {
            (None, None) => Ok(()),
            (missing, extra) => Err(format!("{what}: missing {missing:?}, extra {extra:?}")),
        }
    }

    fn item<A: Abroad>(&self, outline: &Outline<A>, item: LocalDefId) -> Result<(), String> {
        let (items, tcx) = (self.items, self.items.tcx);
        let def = items.def(item.to_def_id());
        let expected = Loader::generics(items, def);
        let generics = outline.generics(def).ok_or("generics: nothing")?;
        if (generics.parent, generics.outer, &generics.params) != (expected.parent, expected.outer, &expected.params) {
            return Err(format!("generics: {generics:?} instead of {expected:?}"));
        }

        let kind = tcx.def_kind(item);
        let mut pool = Pool::new(items);
        let mut facts: Vec<_> =
            tcx.explicit_clauses_of(item).clauses.iter().filter_map(|&(clause, _)| pool.fact(clause)).collect();
        if kind == DefKind::Trait {
            facts.extend(pool.fact(ty::TraitRef::identity(tcx, item.to_def_id()).upcast(tcx)));
        }
        let expected = Clauses::new(facts, pool.regions);
        let ours = outline.clauses(def).ok_or("clauses: nothing")?;
        self.clauses("clauses", &self.said(ours, &ours.list), &self.said(&expected, &expected.list))?;

        for param in tcx.generics_of(item).own_params.iter().filter(|param| param.kind.is_ty_or_const()) {
            if param.default_value(tcx).is_some() {
                self.whole("default", outline.whole(items.def(param.def_id)), &type_of(items, param.def_id))?;
            }
        }
        match kind {
            DefKind::Fn | DefKind::AssocFn => {
                let ours = outline.function(def).ok_or("signature: nothing")?;
                let expected = signature(items, item.to_def_id());
                self.whole("signature", Some(&ours.pointer), &expected.pointer)?;
                if ours.late != expected.late {
                    return Err(format!("late lifetimes: {:?} instead of {:?}", ours.late, expected.late));
                }
            }
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                let ours = outline.fields(def).ok_or("fields: nothing")?;
                let fields = tcx.adt_def(item).all_fields().map(|field| type_of(items, field.did));
                let fields: Vec<_> = fields.collect();
                if fields.len() != ours.list.len() {
                    return Err("another number of fields".to_owned());
                }
                for (&ours_part, expected) in ours.list.iter().zip(&fields) {
                    let ours = Whole { term: ours_part.term, regions: ours.regions(ours_part).to_vec() };
                    self.whole("field", Some(&ours), expected)?;
                }
            }
            DefKind::Trait => {
                let ours = outline.supers(def).ok_or("supertraits: nothing")?;
                let expected = supers(items, item.to_def_id());
                let list = self.said(&ours.clauses, &ours.clauses.list);
                self.clauses("supertraits", &list, &self.said(&expected.clauses, &expected.clauses.list))?;
                if ours.members != expected.members {
                    return Err("another list of members".to_owned());
                }
            }
            DefKind::Impl { .. } => {
                self.whole("self type", outline.whole(def), &type_of(items, item.to_def_id()))?;
                let ours = outline.header(def).ok_or("header: nothing")?;
                match (ours, header(items, item.to_def_id())) {
                    (None, None) => {}
                    (ours, Some(expected)) => self.whole("header", ours.as_ref(), &expected)?,
                    (Some(_), None) => return Err("a trait that nobody wrote".to_owned()),
                }
            }
            DefKind::AssocTy if outline.bounds(def).is_some() => {
                let ours = outline.bounds(def).expect("it was just there");
                let expected = declared(items, item.to_def_id());
                self.clauses("bounds", &self.said(ours, &ours.list), &self.said(&expected, &expected.list))?;
            }
            _ => self.whole("type", outline.whole(def), &type_of(items, item.to_def_id()))?,
        }
        Ok(())
    }
}

/// What Cortex found, and what it cost.
#[derive(Default)]
pub struct Found {
    /// How the items were read, if that was from Scalpel's tree.
    pub how: Option<How>,
    /// Signatures, generics, clauses and bounds against rustc's.
    pub signatures: Step,
    /// Whether items are well formed. For those that Cortex cannot accept, rustc would have to decide.
    pub checks: Step,
}

#[derive(Default)]
pub struct Step {
    pub items: usize,
    /// How many of them have the same result as in rustc.
    pub equal: usize,
    /// CPU time in nanoseconds with nothing known, and again with everything that stays from the first time. Each is one
    /// run, as for rustc.
    pub times: [u64; 2],
    /// Why items were left out or differ, with examples.
    pub reasons: FxIndexMap<String, Vec<String>>,
}

impl Step {
    fn add(&mut self, tcx: TyCtxt<'_>, item: LocalDefId, result: Result<(), String>) {
        self.items += 1;
        let Err(why) = result else {
            self.equal += 1;
            return;
        };
        let (sort, _) = why.split_once(": ").filter(|(sort, _)| *sort != "left out").unwrap_or((&why, ""));
        let place = tcx.sess.source_map().span_to_diagnostic_string(tcx.def_span(item));
        let example = format!("{} at {place}: {why}", tcx.def_path_str(item));
        self.reasons.entry(sort.to_owned()).or_default().push(example);
    }
}

/// Whether rustc has rejected an item for the value of a constant, which it finds when it checks the item.
fn has_wrong_body(tcx: TyCtxt<'_>, item: LocalDefId) -> bool {
    let has_body = |item: LocalDefId| tcx.hir_maybe_body_owned_by(item).is_some();
    match tcx.def_kind(item) {
        DefKind::Const | DefKind::AssocConst | DefKind::Static { .. } => {
            has_body(item) && written::has_wrong_value(tcx, item)
        }
        DefKind::Enum => tcx.adt_def(item).variants().iter().any(|variant| match variant.discr {
            ty::VariantDiscr::Explicit(value) => {
                value.as_local().is_some_and(|value| written::has_wrong_value(tcx, value))
            }
            ty::VariantDiscr::Relative(_) => false,
        }),
        _ => false,
    }
}

/// The first of [`FEATURES`] that the crate uses, unless the settings say that this does not count.
pub fn unknown_feature(tcx: TyCtxt<'_>) -> Option<&'static str> {
    let feature = FEATURES.into_iter().find(|name| tcx.features().enabled(Symbol::intern(name)));
    feature.filter(|_| std::env::var_os("FRC_IGOR_ALL_FEATURES").is_none())
}

/// Features that change which items and associated types are right. rustc decides about crates that use one of them.
const FEATURES: [&str; 47] = [
    "adt_const_params",
    "arbitrary_self_types",
    "arbitrary_self_types_pointers",
    "associated_type_defaults",
    "async_drop",
    "auto_traits",
    "checked_type_aliases",
    "const_param_ty_unchecked",
    "const_trait_impl",
    "dropck_eyepatch",
    "extern_item_default_impls",
    "field_projections",
    "freeze_impls",
    "fundamental",
    "gca_adts",
    "gca_const_items",
    "gca_macroless_args",
    "gca_macroless_items",
    "gca_min_const_items",
    "generic_const_exprs",
    "generic_const_items",
    "generic_const_parameter_types",
    "impl_restriction",
    "impl_trait_in_assoc_type",
    "inherent_associated_types",
    "marker_trait_attr",
    "min_adt_const_params",
    "min_specialization",
    "negative_impls",
    "no_core",
    "non_lifetime_binders",
    "pin_ergonomics",
    "reborrow",
    "repr_simd",
    "rustc_attrs",
    "sized_hierarchy",
    "specialization",
    "splat",
    "supertrait_item_shadowing",
    "trait_alias",
    "transparent_unions",
    "trivial_bounds",
    "type_alias_impl_trait",
    "unsafe_fields",
    "unsized_const_params",
    "unsized_fn_params",
    "with_negative_coherence",
];

/// `rejected` are the items with errors. Without it rustc has not looked at the items yet, so there is nothing to compare,
/// and what is found are the verdicts of Cortex.
pub fn collect(tcx: TyCtxt<'_>, rejected: Option<&FxHashSet<LocalDefId>>) -> Found {
    let mut found = Found::default();
    let terms = Terms::new(None);
    let items = Items::new(tcx, &terms);
    let (mut read, how) = match resolve::kept() {
        Some(kept) => {
            let (read, how) = read::items(&items, &kept);
            (read, Some(how))
        }
        None => (written::read(&items), None),
    };
    written::spoil(&mut read);
    let Read { written, items: defs } = read;
    if let Some(how) = &how {
        how.faults.iter().for_each(|fault| {
            found.signatures.reasons.entry("another tree".to_owned()).or_default().push(fault.clone())
        });
    }
    found.how = how;
    let Some(mut outline) = Elsewhere::outline(&items) else {
        found.signatures.reasons.insert("a crate without `Sized`".to_owned(), vec![String::new()]);
        return found;
    };
    let ids: Vec<_> = (0..written.items.len() as u32).map(ItemId).collect();
    let mut failed = Vec::with_capacity(ids.len());
    for full in [false, true] {
        if full {
            for item in &written.items {
                outline.forget(item.def);
                written.params[item.params].iter().for_each(|param| outline.forget(param.def));
            }
        }
        outline.abroad.spent.set(0);
        failed.clear();
        let ((), time, share) = clock::with_share(|| {
            let mut collector = Collector::new(&written, &outline, Interner::new(&terms));
            failed.extend(ids.iter().map(|&id| collector.collect(id).err()));
        });
        found.signatures.times[usize::from(full)] = ((time - outline.abroad.spent.get()) as f64 * share) as u64;
    }

    let types = Types::new(Interner::new(&terms));
    let comparison = Comparison { items: &items, types: &types };
    for (&item, failed) in defs.iter().zip(&failed) {
        let result = match *failed {
            Some(why) => Err(format!("left out: {why}")),
            None if rejected.is_none() => Ok(()),
            None => comparison.item(&outline, item),
        };
        found.signatures.add(tcx, item, result);
    }
    let feature = unknown_feature(tcx);
    if rejected.is_none() && (feature.is_some() || failed.iter().any(Option::is_some)) {
        // rustc gets such a crate. Checking the others here would ask it about what is missing, and that may end it.
        if let Some(feature) = feature {
            found.checks.reasons.insert(format!("left out: the feature `{feature}`"), vec![String::new()]);
        }
        return found;
    }

    let all_known: Vec<_> = Known::ALL.iter().map(|&one| known(tcx, one).map(|def| items.def(def))).collect();
    // As for bodies.
    let depth = 2 * tcx.recursion_limit().0;
    let (world, exact) = (OnceCell::new(), OnceCell::new());
    let mut checker = None;
    let mut results = Vec::with_capacity(ids.len());
    for time in &mut found.checks.times {
        outline.abroad.spent.set(0);
        results.clear();
        let ((), all, share) = clock::with_share(|| {
            // These two make a term now and then, for a fact that somebody asks for the first time.
            let few = || Interner::with_cache(&terms, 256);
            let world = world.get_or_init(|| {
                let home = Home::new(&written, &outline, few());
                World::new(home, depth, |_, one| all_known[one as usize])
            });
            let exact = exact.get_or_init(|| {
                let exact = Exact::new(world, &written, &outline, few());
                World::new(exact, depth, |_, one| all_known[one as usize])
            });
            let checker = checker.get_or_insert_with(|| Checker::new(&written, &outline, world, exact, &terms));
            results.extend(ids.iter().map(|&id| checker.check(id).map_err(|stop| (stop, checker.refused()))));
        });
        *time = ((all - outline.abroad.spent.get()) as f64 * share) as u64;
    }
    let say = |(stop, refused): (Stop, Option<Term>)| {
        let what = refused.map_or_else(String::new, |term| items.show(&types, term));
        match stop {
            Stop::Mismatch(why) => format!("refused, {why}: {what}"),
            Stop::Unknown(why) => format!("unknown, {why}: {what}"),
            Stop::Unsupported(why) => format!("unsupported, {why}: {what}"),
        }
    };
    let Some(rejected) = rejected else {
        defs.iter().zip(results).for_each(|(&item, result)| found.checks.add(tcx, item, result.map_err(say)));
        return found;
    };
    for (&item, failed) in defs.iter().zip(&mut failed) {
        *failed = failed.or_else(|| written::unchecked(tcx, item));
    }
    // rustc reports what is wrong with an item of an `impl` when it checks the `impl`, and rejects all implementations of a
    // trait if one is wrong.
    let is_refused = |place: usize| results[place].is_err() || failed[place].is_some();
    let refused = || (0..ids.len()).filter(|&place| is_refused(place)).map(|place| &written.items[place]);
    let around: FxHashSet<_> = refused().filter_map(|item| item.parent).map(|parent| parent.0 as usize).collect();
    let of_trait = |item: &Item| match item.kind {
        ItemKind::Impl { of_trait, .. } => Some(of_trait.map(|(of, _)| of)),
        _ => None,
    };
    let traits: FxHashSet<_> = refused().filter_map(of_trait).collect();
    // Otherwise a program with an error in it would get through.
    let is_caught = (0..ids.len()).any(|place| is_refused(place) && rejected.contains(&defs[place]));
    for (place, (&item, result)) in defs.iter().zip(&results).enumerate() {
        let is_right = !rejected.contains(&item);
        // What is inside an `impl` of a trait is rejected with it, and so is what is inside the trait.
        let parent =
            written.items[place].parent.map(|parent| written.item(parent)).and_then(|parent| match parent.kind {
                ItemKind::Trait { .. } => Some(Some(parent.def)),
                _ => of_trait(parent),
            });
        let of = of_trait(&written.items[place]).or(parent.filter(Option::is_some));
        let is_known = || around.contains(&place) || of.is_some_and(|of| traits.contains(&of));
        let result = match (result, failed[place]) {
            (_, Some(why)) => Err(format!("left out: {why}")),
            _ if let Some(feature) = feature => Err(format!("left out: the feature `{feature}`")),
            (Ok(()), None) if is_right || is_known() => Ok(()),
            (Ok(()), None) if has_wrong_body(tcx, item) => Err("left out: a constant with an error in it".to_owned()),
            (Ok(()), None) if find_attr!(tcx, item, TargetFeature { .. }) => {
                Err("left out: names of features of the target".to_owned())
            }
            (Ok(()), None) if is_caught => Err("accepted, and not by rustc".to_owned()),
            (Ok(()), None) => Err("accepted, and not by rustc, as everything in the crate".to_owned()),
            // rustc decides about it, and so it is rejected for the right reason.
            (Err(_), None) if !is_right => Ok(()),
            (&Err(why), None) => Err(say(why)),
        };
        found.checks.add(tcx, item, result);
    }
    found
}

impl Found {
    /// If the items come from Scalpel, a line that says how many do, how many come from rustc, and how many nanoseconds that
    /// took. Then for each step one line with its numbers, and up to twenty examples for each reason. The first one of a reason has
    /// their number.
    pub fn write(&self, out: &mut String) {
        if let Some(How { counts: [ours, theirs], time, .. }) = &self.how {
            let _ = writeln!(out, "Scalpel: items\t{ours}\t{theirs}\t{time}");
        }
        for (name, step) in [("signatures", &self.signatures), ("checks", &self.checks)] {
            let [empty, full] = step.times;
            let _ = writeln!(out, "Cortex: {name}\t{}\t{}\t{empty}\t{full}", step.items, step.equal);
            for (why, examples) in &step.reasons {
                for (n, example) in examples.iter().enumerate().take(20) {
                    let count = if n == 0 { examples.len() } else { 0 };
                    let _ = writeln!(out, "?\t{count}\t{name}: {why}\t{}", example.replace(['\t', '\n'], " "));
                }
            }
        }
    }
}
