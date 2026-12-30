//! Checks items without their bodies: whether every type in them satisfies what its definition asks for, and whether an
//! `impl` has what its trait asks for (plan §11, and spike K10 in §26.3). [`crate::lifetimes`] looks at the lifetimes of what
//! holds without them.
//!
//! What has to hold follows rustc at 6f5af70d5 (MIT or Apache-2.0): `rustc_hir_analysis/src/check/wfcheck.rs`,
//! `rustc_hir_analysis/src/check/check.rs`, `rustc_hir_analysis/src/check/compare_impl_item.rs`,
//! `rustc_hir_analysis/src/impl_wf_check.rs`, `rustc_trait_selection/src/traits/wf.rs`,
//! `rustc_trait_selection/src/traits/dyn_compatibility.rs` and `rustc_ty_utils/src/representability.rs`.
//!
//! An item is accepted, or rustc decides about it. rustc leaves out what mentions the lifetimes of a `for<'a>`, and this
//! does not, so it may ask for more.

use std::collections::HashMap;

use frc_base::{Flags, Interner, Term, Terms};

use crate::coherence::Coherence;
use crate::collect::{Abroad, Fact, Outline, Part, Region, Whole, is_identity};
use crate::dynamic::is_type_of;
use crate::exact::Exact;
use crate::facts::{Clause, Fast, Known, Loader, ParamKind, World};
use crate::home::{Home, add_with_supers, clause, each};
use crate::infer::{Checks, Infer, Stop};
use crate::lifetimes::Lifetimes;
use crate::solve::Answer;
use crate::types::{ALIAS, Def, Kind, Types};
use crate::written::{AdtSort, ItemId, ItemKind, Many, Member, MemberKind, Needed, Written};

pub struct Checker<'w, 's, A> {
    infer: Infer<'w, 's, Home<'w, 's, A>>,
    coherence: Coherence<'w, 's, A>,
    lifetimes: Lifetimes<'w, 's, A>,
    written: &'w Written,
    outline: &'w Outline<A>,
    /// By item.
    environments: Vec<Option<&'w [Clause]>>,
    /// Where the types of the constants come from that its types mention.
    constants: Option<ItemId>,
    /// For structs, enums and unions of this crate, see [`crate::facts::Adt::inside`].
    inside: HashMap<Def, Checks<u64>, Fast>,
}

pub(crate) const NO_OUTLINE: Stop = Stop::Unsupported("an item without an outline");
const MANY_PARAMS: Stop = Stop::Unsupported("a type with more than 64 parameters");

impl<'w, 's, A: Abroad + Loader> Checker<'w, 's, A> {
    /// The outlines of all items are there already. `exact` has the same facts as `world`, with lifetimes.
    pub fn new(
        written: &'w Written,
        outline: &'w Outline<A>,
        world: &'w World<Home<'w, 's, A>>,
        exact: &'w World<Exact<'w, 's, A>>,
        terms: &'s Terms,
    ) -> Self {
        Checker {
            infer: Infer::new(world, Interner::new(terms)),
            coherence: Coherence::new(written, outline, world, terms),
            lifetimes: Lifetimes::new(written, outline, exact, terms),
            written,
            outline,
            environments: vec![None; written.items.len()],
            constants: None,
            inside: HashMap::default(),
        }
    }

    pub fn types(&self) -> &Types<'s> {
        &self.infer.types
    }

    /// For messages: what did not hold in the last item that was not accepted.
    pub fn refused(&self) -> Option<Term> {
        self.infer.refused.last().copied()
    }

    /// Whether an item is well formed. An error that is no mismatch means that this cannot decide it.
    pub fn check(&mut self, id: ItemId) -> Checks<()> {
        self.infer.refused.clear();
        self.infer.within = Some(self.written.item(id).def);
        let result = self.enter(id).and_then(|()| self.item(id)).and_then(|()| self.compare(id));
        let result = result.and_then(|()| self.close());
        let result = result.and_then(|()| self.lifetimes.check(&mut self.infer.types.terms));
        if result.is_err() {
            self.infer.next_body(self.infer.environment);
        }
        result
    }

    /// Makes the clauses of the item those that hold. What is known stays if they are the same as before.
    fn enter(&mut self, id: ItemId) -> Checks<()> {
        let environment = self.environment(id)?;
        let is_new = !std::ptr::eq(environment, self.infer.environment);
        let constants = self.around_constants(id)?;
        if is_new || constants != self.constants {
            self.infer.fine[1].clear();
            self.constants = constants;
        }
        if is_new {
            self.infer.next_body(environment);
        }
        self.lifetimes.enter(id, is_new, self.infer.is_special);
        self.infer.steps = 0;
        Ok(())
    }

    /// The item itself or the one around it, whichever declares the last parameters that are constants. Their types are not
    /// among the clauses.
    fn around_constants(&self, id: ItemId) -> Checks<Option<ItemId>> {
        let mut around = Some(id);
        while let Some(id) = around {
            let item = self.written.item(id);
            let own = self.outline.clauses(item.def).ok_or(NO_OUTLINE)?;
            if own.list.iter().any(|fact| matches!(fact, Fact::ConstType(..))) {
                break;
            }
            around = item.parent;
        }
        Ok(around)
    }

    fn environment(&mut self, id: ItemId) -> Checks<&'w [Clause]> {
        if let Some(known) = self.environments[id.0 as usize] {
            return Ok(known);
        }
        let item = self.written.item(id);
        let own = self.outline.clauses(item.def).ok_or(NO_OUTLINE)?;
        let is_new = own.list.iter().any(|fact| matches!(fact, Fact::Trait(_) | Fact::Projection(..)));
        let found = match item.parent {
            Some(parent) if !is_new => self.environment(parent)?,
            _ => self.close_over(self.infer.world.clauses(item.def))?,
        };
        self.environments[id.0 as usize] = Some(found);
        Ok(found)
    }

    fn close_over(&mut self, clauses: &[Clause]) -> Checks<&'w [Clause]> {
        self.infer.close_over(clauses)
    }

    /// Whatever still waits has to hold now.
    fn close(&mut self) -> Checks<()> {
        match self.infer.finish()? {
            Answer::Yes => Ok(()),
            Answer::No => Err(Stop::Mismatch("a clause does not hold")),
            Answer::Maybe => Err(Stop::Unknown("a clause stays open")),
        }
    }

    fn normal(&mut self, ty: Term) -> Checks<Term> {
        self.infer.normal(ty)
    }

    /// The type as written has to be normalized and well formed.
    fn normal_and_well(&mut self, ty: Term) -> Checks<Term> {
        let ty = self.normal(ty)?;
        self.infer.well(ty)?;
        Ok(ty)
    }

    fn item(&mut self, id: ItemId) -> Checks<()> {
        let (written, outline) = (self.written, self.outline);
        let item = written.item(id);
        if written.params[item.params].iter().any(|param| param.kind == ParamKind::Const) {
            for fact in &outline.clauses(item.def).ok_or(NO_OUTLINE)?.list {
                if let Fact::ConstType(_, ty) = *fact
                    && !matches!(self.infer.types.kind(ty), Kind::Int | Kind::Uint | Kind::Bool | Kind::Char)
                {
                    return Err(Stop::Unsupported("a constant parameter of another type"));
                }
            }
        }
        match item.kind {
            ItemKind::Function { has_body, is_method, .. } => {
                let pointer = outline.function(item.def).ok_or(NO_OUTLINE)?.pointer.term;
                let mut all = self.infer.types.args(pointer);
                for ty in &mut all {
                    *ty = self.normal_and_well(*ty)?;
                }
                if has_body {
                    self.infer.sized(*all.last().expect("a signature has an output"))?;
                }
                if is_method {
                    self.receiver(id, all[0])?;
                }
                self.clauses(id)
            }
            ItemKind::Adt { sort, is_packed, is_transparent, .. } => {
                self.inside(item.def)?;
                let fields = outline.fields(item.def).ok_or(NO_OUTLINE)?;
                let has_size = |field: &&Part| !self.is_nothing(field.term);
                if is_transparent && (sort == AdtSort::Enum || fields.list.iter().filter(has_size).count() > 1) {
                    return Err(Stop::Unsupported("a transparent type that may have several fields with a size"));
                }
                let sized = fields.list.len().saturating_sub(usize::from(sort == AdtSort::Struct));
                for (n, field) in fields.list.iter().enumerate() {
                    let ty = self.normal_and_well(field.term)?;
                    if n < sized {
                        self.infer.sized(ty)?;
                    } else if is_packed && self.infer.sized(ty).is_err() {
                        return Err(Stop::Unsupported("a packed type without a known size"));
                    }
                    if sort == AdtSort::Union {
                        self.without_drop(ty)?;
                    }
                }
                self.clauses(id)
            }
            ItemKind::Trait { .. } => self.clauses(id),
            ItemKind::Impl { is_negative: true, .. } => Err(Stop::Unsupported("a negative `impl`")),
            ItemKind::Impl { members, .. } => {
                let about = match outline.header(item.def).ok_or(NO_OUTLINE)? {
                    Some(header) => {
                        self.header(header.term, members)?;
                        self.asks_for_itself(item.def, header.term)?;
                        self.copy_or_drop(item.def, header)?;
                        header.term
                    }
                    None => {
                        let ty = outline.whole(item.def).ok_or(NO_OUTLINE)?.term;
                        self.normal_and_well(ty)?;
                        ty
                    }
                };
                if !item.params.places().is_empty() {
                    self.constrained(item.def, about)?;
                }
                self.coherence.check(id, &mut self.infer.types.terms)?;
                self.clauses(id)
            }
            ItemKind::Const { has_value, .. } => {
                let ty = self.normal_and_well(outline.whole(item.def).ok_or(NO_OUTLINE)?.term)?;
                if has_value {
                    self.infer.sized(ty)?;
                }
                self.clauses(id)
            }
            ItemKind::Static { is_shared, is_foreign, .. } => {
                let ty = self.normal_and_well(outline.whole(item.def).ok_or(NO_OUTLINE)?.term)?;
                self.infer.sized(ty)?;
                if is_shared && !is_foreign { self.infer.hold_known(Known::Sync, ty) } else { Ok(()) }
            }
            ItemKind::Alias(_) if item.parent.is_some() => {
                self.normal_and_well(outline.whole(item.def).ok_or(NO_OUTLINE)?.term).map(|_| ())
            }
            ItemKind::Alias(_) => {
                let ty = outline.whole(item.def).ok_or(NO_OUTLINE)?.term;
                // Whether what is written there is well formed counts only where the alias is used.
                self.says_all(ty)?;
                let mut used = Vec::new();
                params_of(&self.infer.types, ty, &mut used);
                let params = &outline.generics(item.def).ok_or(NO_OUTLINE)?.params;
                let is_unused = |(&kind, number)| kind == ParamKind::Type && !used.contains(&number);
                if params.iter().zip(0..).any(is_unused) {
                    return Err(Stop::Mismatch("a parameter that an alias does not use"));
                }
                Ok(())
            }
            ItemKind::AssocType { default, .. } => {
                let bounds = outline.bounds(item.def).ok_or(NO_OUTLINE)?;
                bounds.list.iter().try_for_each(|fact| self.fact(fact))?;
                if default.is_some() {
                    let ty = outline.whole(item.def).ok_or(NO_OUTLINE)?.term;
                    self.normal_and_well(ty)?;
                    let generics = outline.generics(item.def).ok_or(NO_OUTLINE)?;
                    let identity = self.infer.types.identity(&generics.params);
                    self.bounds(item.def, &identity, ty, &identity)?;
                }
                Ok(())
            }
        }
    }

    /// The parameters whose values lie inside of a value of this type, which must not have itself inside. E0072.
    fn inside(&mut self, adt: Def) -> Checks<u64> {
        if self.written.find(adt).is_none() {
            return self.infer.world.adt(adt).inside.ok_or(MANY_PARAMS);
        }
        if let Some(&known) = self.inside.get(&adt) {
            return known;
        }
        // Whoever asks before there is an answer is one of its fields.
        self.inside.insert(adt, Err(Stop::Mismatch("a type inside of itself")));
        // Without an outline, rustc gets the type and so the whole crate.
        let mut fields = self.outline.fields(adt).into_iter().flat_map(|fields| &fields.list);
        let result = fields.try_fold(0, |all, one| Ok(all | self.held(one.term)?));
        self.inside.insert(adt, result);
        result
    }

    /// The same for a type that is written in a field. An associated type is not looked at, whatever it turns out to be.
    fn held(&mut self, ty: Term) -> Checks<u64> {
        let types = &self.infer.types;
        match types.kind(ty) {
            Kind::Param => 1u64.checked_shl(types.data(ty)).ok_or(MANY_PARAMS),
            // Its length does not matter to rustc.
            Kind::Array => self.held(types.arg(ty, 0)),
            Kind::Tuple => types.args(ty).into_iter().try_fold(0, |all, part| Ok(all | self.held(part)?)),
            Kind::Adt => {
                let (mut left, mut all) = (self.inside(types.def(ty))?, 0);
                while left != 0 {
                    let arg = self.infer.types.arg(ty, left.trailing_zeros() as usize);
                    all |= self.held(arg)?;
                    left &= left - 1;
                }
                Ok(all)
            }
            _ => Ok(0),
        }
    }

    /// Whether a type takes no space and has no alignment, as far as that is plain to see.
    fn is_nothing(&self, ty: Term) -> bool {
        let types = &self.infer.types;
        match types.kind(ty) {
            Kind::Adt => self.infer.world.adt(types.def(ty)).is_phantom,
            Kind::Tuple => types.view(ty).args().all(|part| self.is_nothing(part)),
            _ => false,
        }
    }

    /// What counts even where nobody uses the type: each `dyn` type in it says what all associated types are, and constants
    /// have the right types.
    fn says_all(&mut self, ty: Term) -> Checks<()> {
        let types = &self.infer.types;
        let (kind, def, args) = (types.kind(ty), types.def(ty), types.args(ty));
        match kind {
            Kind::Dyn => {
                let shape = self.infer.world.shape(def.0);
                if let Some(principal) = shape.principal
                    && !self.infer.world.dyn_rules(principal)?.types.iter().all(|one| shape.types.contains(one))
                {
                    return Err(Stop::Mismatch("a `dyn` type without all associated types"));
                }
            }
            Kind::Adt | Kind::Alias | Kind::Rigid => self.infer.constants(def, &args)?,
            Kind::Array => self.infer.constant(args[1], self.infer.types.common.usize)?,
            _ => {}
        }
        args.into_iter().try_for_each(|arg| self.says_all(arg))
    }

    /// Whether nothing has to happen when a value of this type goes away, whatever is in it. Fields of a union are like
    /// that.
    fn without_drop(&mut self, ty: Term) -> Checks<()> {
        let types = &self.infer.types;
        match types.kind(ty) {
            Kind::Ref => Ok(()),
            Kind::Adt if self.infer.world.is(types.def(ty), Known::ManuallyDrop) => Ok(()),
            Kind::Array => self.without_drop(types.arg(ty, 0)),
            Kind::Tuple => types.args(ty).into_iter().try_for_each(|part| self.without_drop(part)),
            _ => self.infer.hold_known(Known::Copy, ty),
        }
    }

    /// The trait of an `impl` with its arguments, and what is in it.
    fn header(&mut self, header: Term, members: Many<Member>) -> Checks<()> {
        let world = self.infer.world;
        let of = self.infer.types.def(header);
        let args = self.infer.types.args(header);
        let mut normal = args;
        for arg in &mut normal {
            let ty = self.normal_and_well(*arg)?;
            if self.infer.types.has(*arg, ALIAS) && make_rigid(&mut self.infer.types, *arg) != ty {
                // The `impl` that says what it is may need this one here.
                return Err(Stop::Unsupported("an associated type in the header of an `impl`"));
            }
            *arg = ty;
        }
        self.infer.constants(of, &normal)?;
        for &clause in world.clauses(of) {
            if let Clause::Trait(one) = clause
                && self.infer.types.def(one) == of
                && is_identity(&self.infer.types, one, normal.len())
            {
                // That is this `impl`.
                continue;
            }
            let clause = self.infer.clause(clause, &normal)?;
            self.infer.hold(clause)?;
        }
        // The supertraits of supertraits as well: an `impl` for one of these may rely on this one here.
        for &clause in &world.a_trait(of).supers {
            let clause = self.infer.clause(clause, &normal)?;
            self.infer.hold(clause)?;
        }
        for member in self.outline.any_supers(of).members.iter().filter(|one| one.kind == MemberKind::Type) {
            let generics = world.generics(member.def);
            if generics.outer < generics.params.len() {
                continue;
            }
            // What the trait says about its associated types is asked now, and they are there under these clauses only.
            for clause in self.own_clauses(member.def, of) {
                let (Clause::Trait(about) | Clause::Projection(about, _)) = clause;
                let about = self.infer.types.instantiate(about, &normal);
                if self.mentions_type_of(about, header) {
                    return Err(Stop::Unsupported("an associated type with clauses about itself"));
                }
                let clause = self.infer.clause(clause, &normal)?;
                self.infer.hold(clause)?;
            }
        }
        let (given, wanted) = (&self.written.members[members], &self.outline.any_supers(of).members);
        let mut is_there = vec![false; wanted.len()];
        for one in given {
            let place = wanted.iter().position(|other| is_for(one, other));
            let place = place.ok_or(Stop::Mismatch("the trait does not have such an item"))?;
            if std::mem::replace(&mut is_there[place], true) {
                return Err(Stop::Mismatch("an item appears twice"));
            }
        }
        let is_one = |(one, _): &(&Member, &bool)| one.needed == Needed::OneOf;
        let mut one_of = wanted.iter().zip(&is_there).filter(is_one).peekable();
        let has_one = one_of.peek().is_none() || one_of.any(|(_, &is_there)| is_there);
        if !has_one || wanted.iter().zip(&is_there).any(|(one, &is_there)| one.needed == Needed::Yes && !is_there) {
            return Err(Stop::Mismatch("an item of the trait is missing"));
        }
        Ok(())
    }

    /// An `impl` with clauses about its own associated types may need itself, which rustc has an error for.
    fn asks_for_itself(&self, item: Def, header: Term) -> Checks<()> {
        let mentions = |clause: &Clause| match *clause {
            Clause::Trait(of) => self.mentions_type_of(of, header),
            Clause::Projection(of, to) => self.mentions_type_of(of, header) || self.mentions_type_of(to, header),
        };
        if self.infer.world.clauses(item).iter().any(mentions) {
            return Err(Stop::Unsupported("an `impl` with clauses about its own associated types"));
        }
        Ok(())
    }

    fn mentions_type_of(&self, term: Term, of: Term) -> bool {
        let types = &self.infer.types;
        let view = types.view(term);
        let parent = || self.infer.world.generics(Def(view.data())).parent;
        view.flags().has_any(ALIAS)
            && (Kind::of(&view) == Kind::Alias && is_type_of(types, parent(), term, of)
                || view.args().any(|arg| self.mentions_type_of(arg, of)))
    }

    /// `Copy` and `Drop` ask for more, as in `rustc_hir_analysis/src/coherence/builtin.rs` and
    /// `rustc_hir_analysis/src/check/always_applicable.rs`.
    fn copy_or_drop(&mut self, item: Def, header: &Whole) -> Checks<()> {
        let world = self.infer.world;
        let types = &self.infer.types;
        let of = types.def(header.term);
        let is_copy = world.is(of, Known::Copy);
        if !is_copy && !world.is(of, Known::Drop) {
            return Ok(());
        }
        let me = types.arg(header.term, 0);
        let (adt, args) = (types.def(me), types.args(me));
        if types.kind(me) != Kind::Adt || !world.loader.is_local(adt) {
            return Err(Stop::Mismatch("`Copy` or `Drop` for something that is not a type of this crate"));
        }
        if !is_copy {
            return self.drops_all(item, adt, &args, &header.regions);
        }
        let drops = world.known(Known::Drop).map(|of| world.impls(of));
        if drops.is_some_and(|all| types.head(me).is_some_and(|head| all.by_head.contains_key(&head))) {
            return Err(Stop::Mismatch("`Copy` next to `Drop`"));
        }
        for field in world.adt(adt).variants.iter().flat_map(|variant| &variant.fields) {
            let ty = self.infer.instance(field.ty, &args)?;
            self.infer.hold_known(Known::Copy, ty)?;
        }
        Ok(())
    }

    /// A `Drop` has to be for every instance of its type, because nobody asks whether it is when a value goes away.
    fn drops_all(&mut self, item: Def, adt: Def, args: &[Term], regions: &[Region]) -> Checks<()> {
        const SOME: Stop = Stop::Mismatch("a `Drop` for some instances of a type only");
        let outline = self.outline;
        let types = &mut self.infer.types;
        // The lifetimes by the number of the parameter of the type that they are for.
        let mut places = vec![None; args.len()];
        let mut all = regions.iter();
        for (n, &arg) in args.iter().enumerate() {
            let is_new = match types.kind(arg) {
                Kind::Param => !args[..n].contains(&arg),
                Kind::Erased => {
                    let region = all.next().copied();
                    let is_new = matches!(region, Some(Region::Param(_))) && !places.contains(&region);
                    places[n] = region;
                    is_new
                }
                _ => false,
            };
            if !is_new {
                return Err(SOME);
            }
        }
        let there = |region: &Region| match *region {
            Region::Param(number) => places[number as usize],
            region => Some(region),
        };
        let (own, theirs) = (outline.clauses(item).ok_or(NO_OUTLINE)?, outline.clauses(adt).ok_or(NO_OUTLINE)?);
        let mut given = Vec::new();
        for &clause in self.infer.world.clauses(adt) {
            let clause = each(clause, |term| types.instantiate(term, args));
            add_with_supers(&mut given, clause, types, |of| self.infer.world.a_trait(of).supers.iter().copied());
        }
        let mut same = |ours: Part, other: Part| {
            ours.term == types.instantiate(other.term, args)
                && own.regions(ours).iter().map(|&one| Some(one)).eq(theirs.regions(other).iter().map(there))
        };
        let has_none = |part| own.regions(part).is_empty();
        for fact in &own.list {
            let is_given = match *fact {
                Fact::Trait(of) if has_none(of) => given.contains(&Clause::Trait(of.term)),
                Fact::Projection(of, to) if has_none(of) && has_none(to) => {
                    given.contains(&Clause::Projection(of.term, to.term))
                }
                // The type of a constant is that in the header, which was compared.
                Fact::ConstType(..) => true,
                _ => false,
            };
            let is_there = is_given
                || theirs.list.iter().any(|other| match (*fact, *other) {
                    (Fact::Trait(one), Fact::Trait(other)) => same(one, other),
                    (Fact::Projection(one, to), Fact::Projection(other, other_to)) => {
                        same(one, other) && same(to, other_to)
                    }
                    (Fact::Outlives(one, region), Fact::Outlives(other, other_region)) => {
                        same(one, other) && Some(region) == there(&other_region)
                    }
                    (Fact::Longer(one, than), Fact::Longer(other, other_than)) => {
                        Some(one) == there(&other) && Some(than) == there(&other_than)
                    }
                    _ => false,
                });
            if !is_there {
                return Err(Stop::Unsupported("a `Drop` with clauses that its type may not have"));
            }
        }
        Ok(())
    }

    /// Whether the header of an `impl` tells all of its parameters, or a clause does that says what an associated type
    /// is, as in `rustc_hir_analysis/src/impl_wf_check.rs`.
    fn constrained(&mut self, item: Def, header: Term) -> Checks<()> {
        let types = &self.infer.types;
        let params = &self.outline.generics(item).ok_or(NO_OUTLINE)?.params;
        let mut known = Vec::with_capacity(params.len());
        given_by(types, header, &mut known);
        let is_known = |known: &[u32]| {
            params.iter().zip(0..).all(|(&kind, number)| kind == ParamKind::Region || known.contains(&number))
        };
        while !is_known(&known) {
            let before = known.len();
            for fact in &self.outline.clauses(item).ok_or(NO_OUTLINE)?.list {
                let Fact::Projection(of, to) = *fact else { continue };
                let mut needed = Vec::new();
                params_of(types, of.term, &mut needed);
                if needed.iter().all(|one| known.contains(one)) {
                    given_by(types, to.term, &mut known);
                }
            }
            if known.len() == before {
                return Err(Stop::Mismatch("a parameter that nothing tells"));
            }
        }
        Ok(())
    }

    /// Compares an item of an `impl` with what the trait declares. Whoever knows the trait only may rely on the clauses
    /// there, so those of the `impl` have to follow from them.
    fn compare(&mut self, id: ItemId) -> Checks<()> {
        let (written, outline, world) = (self.written, self.outline, self.infer.world);
        let item = written.item(id);
        let Some(parent) = item.parent else { return Ok(()) };
        let parent = written.item(parent);
        let ItemKind::Impl { of_trait: Some((of, _)), members, .. } = parent.kind else { return Ok(()) };
        let Some(Some(header)) = outline.header(parent.def) else { return Err(NO_OUTLINE) };
        let one = written.members[members].iter().find(|one| one.def == item.def).ok_or(NO_OUTLINE)?;
        let other = outline.any_supers(of).members.iter().find(|other| is_for(one, other));
        let other = other.ok_or(Stop::Mismatch("the trait does not have such an item"))?;
        self.lifetimes.declared = Some(other.def);

        let (ours, theirs) = (world.generics(item.def), world.generics(other.def));
        let own = &ours.params[ours.outer..];
        if *own != theirs.params[theirs.outer..] || one.impls != other.impls {
            return Err(Stop::Mismatch("other parameters than in the trait"));
        }
        let identity = self.infer.types.identity(&ours.params);
        let mut args = self.infer.types.args(header.term);
        args.extend_from_slice(&identity[ours.outer..]);
        if own.contains(&ParamKind::Const) {
            for (&ours, &theirs) in world.const_types(item.def).iter().zip(world.const_types(other.def)) {
                let theirs = self.infer.types.instantiate(theirs, &args);
                self.same(ours, theirs)?;
            }
        }

        if let ItemKind::Alias(_) = item.kind {
            let ty = outline.whole(item.def).ok_or(NO_OUTLINE)?.term;
            self.bounds(other.def, &args, ty, &identity)?;
        }
        let ours = self.own_clauses(item.def, parent.def);
        let mut theirs = self.own_clauses(other.def, of);
        for clause in &mut theirs {
            *clause = each(*clause, |term| self.infer.types.instantiate(term, &args));
        }
        let is_known = ours.iter().all(|clause| theirs.contains(clause));
        if !is_known {
            self.close()?;
            let mut all = world.clauses(parent.def).to_vec();
            all.append(&mut theirs);
            let environment = self.close_over(&all)?;
            self.infer.next_body(environment);
            for clause in ours {
                let clause = self.infer.clause(clause, &identity)?;
                self.infer.hold(clause)?;
            }
        }
        match item.kind {
            ItemKind::Function { .. } => {
                let ours = outline.function(item.def).ok_or(NO_OUTLINE)?.pointer.term;
                let theirs = self.infer.types.instantiate(world.signature(other.def).pointer, &args);
                self.same(ours, theirs)?;
                if !is_known {
                    self.infer.well(ours)?;
                }
                Ok(())
            }
            ItemKind::Const { .. } => {
                let ours = outline.whole(item.def).ok_or(NO_OUTLINE)?.term;
                let theirs = self.infer.types.instantiate(world.type_of(other.def), &args);
                self.same(ours, theirs)
            }
            _ => Ok(()),
        }
    }

    /// The clauses of an item without those of the trait or `impl` around it.
    fn own_clauses(&self, item: Def, outer: Def) -> Vec<Clause> {
        let world = self.infer.world;
        match self.outline.clauses(item) {
            Some(own) => own.list.iter().filter_map(clause).collect(),
            None => world.clauses(item)[world.clauses(outer).len()..].to_vec(),
        }
    }

    /// Whether a type is what an associated type is declared to be. The arguments are those of the associated type, and
    /// `identity` has those of the item where the type is written.
    fn bounds(&mut self, of: Def, args: &[Term], ty: Term, identity: &[Term]) -> Checks<()> {
        let itself = self.infer.types.make(Kind::Rigid, of.0, args);
        for &clause in self.infer.world.bounds(of).all() {
            let types = &mut self.infer.types;
            let clause = each(clause, |term| {
                let term = types.instantiate(term, args);
                types.exchange(term, itself, ty)
            });
            let clause = self.infer.clause(clause, identity)?;
            self.infer.hold(clause)?;
        }
        Ok(())
    }

    fn same(&mut self, one: Term, other: Term) -> Checks<()> {
        if one == other || self.normal(one)? == self.normal(other)? {
            return Ok(());
        }
        self.infer.refused.push(one);
        Err(Stop::Mismatch("another type than in the trait"))
    }

    /// Whether the clauses that an item itself has are well formed. Those of the item around it are checked there.
    fn clauses(&mut self, id: ItemId) -> Checks<()> {
        let (written, outline) = (self.written, self.outline);
        let item = written.item(id);
        let clauses = outline.clauses(item.def).ok_or(NO_OUTLINE)?;
        for fact in &clauses.list {
            self.fact(fact)?;
            // Without parameters it is not something that a caller can make true.
            if let Some(clause) = clause(fact) {
                let types = &self.infer.types;
                let is_open = match clause {
                    Clause::Trait(of) => types.has(of, Flags::PARAM),
                    Clause::Projection(of, to) => types.has(of, Flags::PARAM) || types.has(to, Flags::PARAM),
                };
                if !is_open {
                    let clause = self.infer.clause(clause, &[])?;
                    self.infer.hold(clause)?;
                } else if let Clause::Trait(of) = clause
                    && !types.has(types.arg(of, 0), Flags::PARAM)
                {
                    let args = types.args(of);
                    for &more in &self.infer.world.a_trait(types.def(of)).supers {
                        let more = each(more, |term| self.infer.types.instantiate(term, &args));
                        if let Clause::Trait(of) = more
                            && !self.infer.types.has(of, Flags::PARAM)
                        {
                            let more = self.infer.clause(more, &[])?;
                            self.infer.hold(more)?;
                        }
                    }
                }
            }
        }
        let default = |param: Def| outline.whole(param).map(|whole| whole.term);
        let mut args = None;
        for (place, param) in item.params.places().zip(&written.params[item.params]) {
            let Some(default) = param.default.and_then(|_| default(param.def)) else { continue };
            // One that depends on another parameter may be right for some arguments only.
            if self.infer.types.has(default, Flags::PARAM) {
                continue;
            }
            self.infer.well(default)?;
            let generics = outline.generics(item.def).ok_or(NO_OUTLINE)?;
            let args = args.get_or_insert_with(|| self.infer.types.identity(&generics.params));
            // Lifetimes come first, and all of them have numbers where parameters may have defaults.
            let number = generics.outer + (place - item.params.places().start) as usize;
            args[number] = default;
        }
        if let Some(args) = args {
            for fact in &clauses.list {
                self.defaulted(fact, &args)?;
            }
        }
        Ok(())
    }

    /// A clause about a single parameter has to hold for its default.
    fn defaulted(&mut self, fact: &Fact, args: &[Term]) -> Checks<()> {
        let Some(clause) = clause(fact) else { return Ok(()) };
        let mut params = Vec::new();
        let (Clause::Trait(of) | Clause::Projection(of, _)) = clause;
        params_of(&self.infer.types, of, &mut params);
        if let Clause::Projection(_, to) = clause {
            params_of(&self.infer.types, to, &mut params);
        }
        if params.len() != 1 || self.infer.types.has(args[params[0] as usize], Flags::PARAM) {
            return Ok(());
        }
        let clause = self.infer.clause(clause, args)?;
        self.infer.hold(clause)
    }

    /// Whether what a clause mentions is well formed. The clause itself is not proven.
    fn fact(&mut self, fact: &Fact) -> Checks<()> {
        let world = self.infer.world;
        match *fact {
            Fact::Trait(of) => {
                let def = self.infer.types.def(of.term);
                let args = self.infer.types.args(of.term);
                self.infer.constants(def, &args)?;
                for &clause in world.clauses(def) {
                    if !world.implies(&self.infer.types, def, clause) {
                        self.infer.fits(&[clause], &args)?;
                    }
                }
                args.into_iter().try_for_each(|arg| self.infer.well(arg))
            }
            Fact::Projection(of, to) => {
                self.infer.well(of.term)?;
                self.infer.well(to.term)
            }
            Fact::WellFormed(of)
                if self.infer.types.kind(of.term) == Kind::Adt
                    && world.loader.is_local(self.infer.types.def(of.term)) =>
            {
                Err(Stop::Unsupported("a clause that a type of this crate is well formed"))
            }
            Fact::Outlives(of, _) | Fact::WellFormed(of) => self.infer.well(of.term),
            Fact::Longer(..) | Fact::ConstType(..) => Ok(()),
        }
    }

    /// Whether a method can be called on `self` of this type.
    fn receiver(&mut self, id: ItemId, mut ty: Term) -> Checks<()> {
        let item = self.written.item(id);
        let parent = self.written.item(item.parent.ok_or(Stop::Unsupported("a method on its own"))?);
        let itself = match parent.kind {
            ItemKind::Trait { .. } => self.infer.types.leaf(Kind::Param, 0),
            _ => self.normal(self.outline.whole(parent.def).ok_or(NO_OUTLINE)?.term)?,
        };
        let outer = self.outline.generics(item.def).ok_or(NO_OUTLINE)?.outer as u32;
        for _ in 0..self.infer.world.depth {
            if ty == itself {
                return Ok(());
            }
            let kind = self.infer.types.kind(ty);
            if kind == Kind::Param && self.infer.types.data(ty) >= outer {
                break;
            }
            if kind == Kind::Ref {
                ty = self.infer.types.arg(ty, 0);
                continue;
            }
            self.infer.hold_known(Known::LegacyReceiver, ty)?;
            let target = self.infer.world.known(Known::DerefTarget);
            let target = target.ok_or(Stop::Unsupported("a trait that `core` does not have"))?;
            let inner = self.infer.types.make(Kind::Alias, target.0, &[ty]);
            ty = self.normal(inner)?;
        }
        Err(Stop::Mismatch("a method on something else"))
    }
}

impl<'w, L: Loader> Infer<'w, '_, L> {
    /// Clauses with what they imply, and with their associated types normalized. Those without parameters are left out,
    /// because the `impl` that makes them true says more. Whatever was known about the clauses before is forgotten.
    pub fn close_over(&mut self, clauses: &[Clause]) -> Checks<&'w [Clause]> {
        let world = self.world;
        let mut all = Vec::new();
        for &clause in clauses {
            add_with_supers(&mut all, clause, &mut self.types, |of| world.a_trait(of).supers.iter().copied());
        }
        let types = &self.types;
        all.retain(|&clause| match clause {
            Clause::Trait(of) => {
                let def = types.def(of);
                // These two hold for every type that Cortex has.
                types.has(of, Flags::PARAM) && !world.is(def, Known::MetaSized) && !world.is(def, Known::PointeeSized)
            }
            Clause::Projection(of, _) => types.has(of, Flags::PARAM),
        });
        let is_open = |clause: &Clause| match *clause {
            Clause::Trait(of) => types.has(of, ALIAS),
            Clause::Projection(of, to) => {
                types.has(to, ALIAS) || types.view(of).args().any(|arg| types.has(arg, ALIAS))
            }
        };
        if !all.iter().any(is_open) {
            return Ok(world.keep(all));
        }
        // To normalize one clause takes the others. So it begins with all associated types as they are written, and is
        // done when nothing changes any more.
        let types = &mut self.types;
        let first = all.iter().map(|&clause| match clause {
            Clause::Trait(of) => Clause::Trait(make_rigid(types, of)),
            Clause::Projection(of, to) => {
                let args: Vec<_> = types.args(of).into_iter().map(|arg| make_rigid(types, arg)).collect();
                Clause::Projection(types.make(Kind::Alias, types.data(of), &args), make_rigid(types, to))
            }
        });
        let mut known = world.keep(first.collect());
        for _ in 0..4 {
            self.next_body(known);
            let mut next = Vec::with_capacity(all.len());
            for &clause in &all {
                let clause = match clause {
                    Clause::Trait(of) => Clause::Trait(self.normal(of)?),
                    Clause::Projection(of, to) => {
                        let mut args = self.types.args(of);
                        for arg in &mut args {
                            *arg = self.normal(*arg)?;
                        }
                        let of = self.types.make(Kind::Alias, self.types.data(of), &args);
                        Clause::Projection(of, self.normal(to)?)
                    }
                };
                let clause = self.settle_clause(clause)?;
                if !next.contains(&clause) {
                    next.push(clause);
                }
            }
            if next == known {
                return Ok(known);
            }
            known = world.keep(next);
        }
        Err(Stop::Unsupported("clauses that depend on each other"))
    }
}

/// Whether an item of an `impl` is for this one of the trait.
fn is_for(one: &Member, other: &Member) -> bool {
    one.name == other.name && one.kind == other.kind
}

/// Every associated type as it is written.
fn make_rigid(types: &mut Types<'_>, term: Term) -> Term {
    if !types.has(term, ALIAS) {
        return term;
    }
    let args: Vec<_> = types.args(term).into_iter().map(|arg| make_rigid(types, arg)).collect();
    let kind = if types.kind(term) == Kind::Alias { Kind::Rigid } else { types.kind(term) };
    types.make(kind, types.data(term), &args)
}

/// The numbers of the parameters that whoever knows the type or trait knows too. An associated type does not tell for what
/// it is one.
fn given_by(types: &Types<'_>, term: Term, found: &mut Vec<u32>) {
    let view = types.view(term);
    match Kind::of(&view) {
        Kind::Param if !found.contains(&view.data()) => found.push(view.data()),
        Kind::Param | Kind::Alias | Kind::Rigid => {}
        _ if view.flags().has_any(Flags::PARAM) => view.args().for_each(|arg| given_by(types, arg, found)),
        _ => {}
    }
}

/// The numbers of all parameters that a term mentions, each once.
fn params_of(types: &Types<'_>, term: Term, found: &mut Vec<u32>) {
    let view = types.view(term);
    if Kind::of(&view) == Kind::Param {
        if !found.contains(&view.data()) {
            found.push(view.data());
        }
    } else if view.flags().has_any(Flags::PARAM) {
        view.args().for_each(|arg| params_of(types, arg, found));
    }
}
