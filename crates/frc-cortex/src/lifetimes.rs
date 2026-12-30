//! Whether everything in the outline of an item lives as long as it has to (plan §11, and spike K10 in §26.3).
//!
//! What has to hold follows rustc at 6f5af70d5 (MIT or Apache-2.0): `rustc_trait_selection/src/traits/wf.rs`,
//! `rustc_hir_analysis/src/check/wfcheck.rs`, `rustc_ty_utils/src/implied_bounds.rs`,
//! `rustc_trait_selection/src/traits/query/type_op/implied_outlives_bounds.rs`,
//! `rustc_infer/src/infer/outlives/verify.rs` and `rustc_infer/src/infer/lexical_region_resolve/mod.rs`.
//!
//! The checks of [`crate::wellformed`] come first, so here every clause holds but for its lifetimes. What a type needs of
//! them is found once for all lifetimes that it may have, and for most types that is nothing. So most items take a look into
//! a table for each of their types. Only for the others is it worked out what is known about lifetimes.

mod against;
mod required;

use std::collections::HashMap;
use std::rc::Rc;

use frc_base::{Flags, Interner, Term, Terms};

use crate::collect::{Abroad, Clauses, Fact, Function, OUTSIDE, Outline, Part, Region, Whole};
use crate::exact::{
    Exact, Outside, arguments, components, escapes, exact, identity, lifetime, open, open_all, places, rename,
};
use crate::facts::{Clause, Fast, Known, Limit, Loader, ParamKind, World};
use crate::home::each;
use crate::infer::{Checks, Goal, Infer, Stop};
use crate::solve::Answer;
use crate::types::{ALIAS, Def, Kind, LOOSE, Types};
use crate::variance::Use;
use crate::wellformed::NO_OUTLINE;
use crate::written::{ItemId, ItemKind, Written};

const TOO_SHORT: Stop = Stop::Mismatch("something that may not live long enough");

/// What a type or a clause needs of its lifetimes. Those in its places have the first numbers.
#[derive(Default)]
struct Needs {
    opened: u32,
    /// What its definitions ask for. It holds by itself where somebody else has made sure that the type is well formed.
    own: Vec<Limit>,
    /// The same for the type after its associated types were replaced.
    implied: Vec<Limit>,
    /// What traits have to hold for.
    asked: Vec<Limit>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    /// It is well formed, because the item around this one was checked.
    Given,
    /// Whoever uses the item makes sure that the type is well formed, but not that its clauses hold.
    Assumed,
    Required,
    /// The type of a field.
    Field,
}

/// A type or clause in the outline of an item.
#[derive(Clone, Copy)]
struct Spot<'w> {
    term: Term,
    regions: &'w [Region],
    outside: Outside,
    role: Role,
}

/// What a term needs as far as one can see without the solver.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Glance {
    Nothing,
    /// At most what its definitions ask for.
    Own,
    Unknown,
}

/// What is known and what has to follow from it.
#[derive(Default)]
struct Case {
    given: Vec<Limit>,
    asked: Vec<Limit>,
}

pub(crate) struct Lifetimes<'w, 's, A> {
    infer: Infer<'w, 's, Exact<'w, 's, A>>,
    written: &'w Written,
    outline: &'w Outline<A>,
    /// By item, with lifetimes.
    environments: Vec<Option<&'w [Clause]>>,
    /// By term, for all items and for those with the current clauses.
    needs: [HashMap<Term, Rc<Needs>, Fast>; 2],
    nothing: Rc<Needs>,
    spots: Vec<Spot<'w>>,
    current: ItemId,
    /// What the trait declares, if the current item is in an `impl` of one.
    pub declared: Option<Def>,
    /// Whether the solver has the clauses of the current item.
    is_ready: bool,
    /// Whether a clause of it mentions no parameter.
    is_special: bool,
    /// Lifetimes that stand for any that there may be, each with the number of those that were to be found out before. Those
    /// cannot depend on it.
    any: Vec<(Term, u32)>,
    /// Functions of traits in other crates.
    declarations: HashMap<Def, Rc<Function>, Fast>,
}

impl<'w, 's, A: Abroad + Loader> Lifetimes<'w, 's, A> {
    pub fn new(
        written: &'w Written,
        outline: &'w Outline<A>,
        world: &'w World<Exact<'w, 's, A>>,
        terms: &'s Terms,
    ) -> Self {
        let mut infer = Infer::new(world, Interner::with_cache(terms, 0));
        infer.is_exact = true;
        Lifetimes {
            infer,
            written,
            outline,
            environments: vec![None; written.items.len()],
            needs: Default::default(),
            nothing: Rc::default(),
            spots: Vec::new(),
            current: ItemId(0),
            declared: None,
            is_ready: false,
            is_special: false,
            any: Vec::new(),
            declarations: HashMap::default(),
        }
    }

    /// Starts with an item. What is known about types with parameters stays if the item has the same clauses as the one
    /// before.
    pub fn enter(&mut self, id: ItemId, is_new: bool, is_special: bool) {
        self.current = id;
        self.declared = None;
        self.is_special = is_special;
        if is_new {
            self.needs[1].clear();
            self.is_ready = false;
        }
    }

    /// Whether the item is right about its lifetimes, if it is right about everything else. Meanwhile it uses the cache of
    /// `lender`.
    pub fn check(&mut self, lender: &mut Interner<'s>) -> Checks<()> {
        let mut spots = std::mem::take(&mut self.spots);
        spots.clear();
        self.any.clear();
        lender.trade_cache(&mut self.infer.types.terms);
        let result = self.look_at(&mut spots);
        lender.trade_cache(&mut self.infer.types.terms);
        self.spots = spots;
        if result.is_err() {
            self.needs[1].clear();
            self.is_ready = false;
        }
        result
    }

    fn look_at(&mut self, spots: &mut Vec<Spot<'w>>) -> Checks<()> {
        let whole = self.whole_function()?;
        let (mut is_done, mut is_free) = (true, whole != Glance::Own);
        if whole == Glance::Unknown {
            self.collect(spots)?;
        }
        for &spot in &*spots {
            match self.glance(spot) {
                Glance::Nothing => continue,
                Glance::Own if matches!(spot.role, Role::Given | Role::Assumed) => {
                    is_free = false;
                    continue;
                }
                _ => {}
            }
            let needs = self.needs_of(spot)?;
            is_free &= needs.own.is_empty() && needs.asked.is_empty();
            is_done &= needs.asked.is_empty()
                && match spot.role {
                    Role::Given | Role::Assumed => true,
                    Role::Required => needs.own.is_empty(),
                    Role::Field => needs.own.iter().all(|&limit| self.is_inferred(limit, spot)),
                };
        }
        let asked = self.others()?;
        if !is_done || !asked.is_empty() {
            if whole != Glance::Unknown {
                self.collect(spots)?;
            }
            if let Some(parent) = self.written.item(self.current).parent {
                self.header(parent, Role::Given, spots)?;
            }
            let mut case = self.case(spots, asked)?;
            self.known(&mut case.given)?;
            self.hold(&case.given, case.asked)?;
        }
        if self.declared.is_some() { self.compare(is_free) } else { Ok(()) }
    }

    /// The same as [`Lifetimes::glance`] for all types in a function, if its clauses ask for nothing.
    fn whole_function(&self) -> Checks<Glance> {
        let item = self.written.item(self.current);
        let ItemKind::Function { .. } = item.kind else { return Ok(Glance::Unknown) };
        let clauses = self.outline.clauses(item.def).ok_or(NO_OUTLINE)?;
        if clauses.list.iter().any(|fact| !self.asks_nothing(fact)) {
            return Ok(Glance::Unknown);
        }
        Ok(self.glance_over(self.outline.function(item.def).ok_or(NO_OUTLINE)?.pointer.term))
    }

    /// Looks at a term without its lifetimes. That is enough if no definition in it has a clause.
    fn glance_over(&self, term: Term) -> Glance {
        let (types, world) = (&self.infer.types, self.infer.world);
        let view = types.view(term);
        let kind = Kind::of(&view);
        let mut found = match kind {
            Kind::Adt | Kind::Alias | Kind::Rigid | Kind::Opaque | Kind::Trait => {
                let def = Def(view.data());
                let is_sized =
                    |clause: &Clause| matches!(*clause, Clause::Trait(of) if world.is_about_size(types.def(of)));
                match world.clauses(def).iter().all(is_sized) {
                    true if world.limits(def).is_empty() => Glance::Nothing,
                    true => Glance::Own,
                    false => return Glance::Unknown,
                }
            }
            Kind::Ref | Kind::Dyn => Glance::Own,
            _ => Glance::Nothing,
        };
        for arg in view.args() {
            found = found.max(self.glance_over(arg));
            if found == Glance::Unknown {
                break;
            }
        }
        found
    }

    /// Looks at a term with its own lifetimes. Most clauses that its definitions ask for are among those of the item, word for
    /// word, such as `D: Deserializer<'de>` for `D::Error`. Or they are what the `impl` around it is for, as for `Self::Value`.
    fn glance(&mut self, spot: Spot<'w>) -> Glance {
        let (written, world) = (self.written, self.infer.world);
        let types = &self.infer.types;
        if types.kind(spot.term) == Kind::Param {
            return Glance::Nothing;
        }
        match self.glance_over(spot.term) {
            // Nothing lives longer than what lives forever. A clause may still ask for something for each `'x`.
            Glance::Own
                if spot.regions.iter().all(|&one| one == Region::Static) && !types.has(spot.term, Flags::PARAM) =>
            {
                return Glance::Nothing;
            }
            Glance::Own if !matches!(spot.role, Role::Given | Role::Assumed) => {}
            Glance::Unknown => {}
            found => return found,
        }
        let term = exact(&mut self.infer.types, spot.term, spot.regions, spot.outside);
        let item = written.item(self.current);
        let around = item.parent.map(|parent| written.item(parent));
        let around = around.filter(|around| matches!(around.kind, ItemKind::Impl { .. }));
        let header = around.and_then(|around| world.implementation(around.def).trait_ref);
        self.glance_at(term, world.clauses(item.def), header.map(Clause::Trait))
    }

    fn glance_at(&mut self, term: Term, said: &[Clause], header: Option<Clause>) -> Glance {
        let view = self.infer.types.view(term);
        if view.is_empty() {
            return Glance::Nothing;
        }
        let is_fixed = !view.flags().has_any(Flags::PARAM.with(LOOSE));
        let (kind, def) = (Kind::of(&view), Def(view.data()));
        let args = self.infer.types.args(term);
        let mut found = match kind {
            Kind::Adt | Kind::Alias | Kind::Rigid | Kind::Opaque | Kind::Trait => {
                let world = self.infer.world;
                let types = &mut self.infer.types;
                for &clause in world.clauses(def) {
                    let (Clause::Trait(one) | Clause::Projection(one, _)) = clause;
                    let is_left =
                        world.is_about_size(types.def(one)) || kind == Kind::Trait && world.implies(types, def, clause);
                    if is_left {
                        continue;
                    }
                    let clause = each(clause, |term| types.instantiate(term, &args));
                    if header != Some(clause) && !said.contains(&clause) {
                        return Glance::Unknown;
                    }
                }
                if is_fixed || world.limits(def).is_empty() { Glance::Nothing } else { Glance::Own }
            }
            Kind::Ref | Kind::Dyn if !is_fixed => Glance::Own,
            _ => Glance::Nothing,
        };
        for arg in args {
            found = found.max(self.glance_at(arg, said, header));
            if found == Glance::Unknown {
                break;
            }
        }
        found
    }

    /// Puts together what is given and asked for because of these types, with what is asked for already.
    fn case(&mut self, spots: &[Spot<'w>], asked: Vec<Limit>) -> Checks<Case> {
        // This may use the solver, which then begins to count lifetimes again.
        let needs = spots.iter().map(|&spot| self.needs_of(spot)).collect::<Checks<Vec<_>>>()?;
        self.ready()?;
        let opened = asked.iter().flat_map(|limit| limit.terms()).map(|term| self.opened_in(term)).max();
        self.infer.opened = opened.unwrap_or(0);
        let mut case = Case { given: Vec::new(), asked };
        for (&spot, needs) in spots.iter().zip(needs) {
            let table = self.table(spot);
            self.put(&needs, table, spot.role, &mut case);
        }
        Ok(case)
    }

    /// Adds what a type needs. The table has the lifetimes in its places.
    fn put(&mut self, needs: &Needs, mut table: Vec<Term>, role: Role, case: &mut Case) {
        while table.len() < needs.opened as usize {
            table.push(self.infer.lifetime());
        }
        let types = &mut self.infer.types;
        let mut add = |limits: &[Limit], to: &mut Vec<Limit>| {
            to.extend(limits.iter().map(|limit| limit.each(|term| rename(types, term, &table))));
        };
        match role {
            Role::Given | Role::Assumed => {
                add(&needs.own, &mut case.given);
                add(&needs.implied, &mut case.given);
            }
            Role::Required | Role::Field => add(&needs.own, &mut case.asked),
        }
        if role != Role::Given {
            add(&needs.asked, &mut case.asked);
        }
    }

    /// Whether what a field needs is about a lifetime that is a parameter. Then it became a limit of the definition, but not
    /// if a `dyn` type needs it.
    fn is_inferred(&self, limit: Limit, spot: Spot<'w>) -> bool {
        let Limit::Type(_, than) = limit else { return false };
        let place = self.infer.types.data(than) as usize;
        self.infer.types.kind(than) == Kind::Open
            && !Self::binds(spot)
            && matches!(spot.regions.get(place), Some(Region::Param(_)))
    }

    /// One more than the highest number of a lifetime to be found out.
    fn opened_in(&self, term: Term) -> u32 {
        let view = self.infer.types.view(term);
        if Kind::of(&view) == Kind::Open {
            return view.data() + 1;
        }
        if !view.flags().has_any(LOOSE) {
            return 0;
        }
        view.args().map(|arg| self.opened_in(arg)).max().unwrap_or(0)
    }

    /// The types and clauses of an item that have to be well formed.
    fn collect(&mut self, spots: &mut Vec<Spot<'w>>) -> Checks<()> {
        let (written, outline) = (self.written, self.outline);
        let item = written.item(self.current);
        let whole = |def: Def| outline.whole(def).ok_or(NO_OUTLINE);
        let mut add = |whole: &'w Whole, role| {
            spots.push(Spot { term: whole.term, regions: &whole.regions, outside: Outside::Named, role });
        };
        match item.kind {
            ItemKind::Function { .. } => {
                let known = outline.function(item.def).ok_or(NO_OUTLINE)?;
                self.split(&known.pointer, Role::Assumed, spots);
            }
            ItemKind::Adt { .. } => {
                if self.infer.world.loader.endless.contains(&item.def) {
                    return Err(Stop::Mismatch("lifetime bounds without an end"));
                }
                let fields = outline.fields(item.def).ok_or(NO_OUTLINE)?;
                for &part in &fields.list {
                    let regions = fields.regions(part);
                    spots.push(Spot { term: part.term, regions, outside: Outside::Named, role: Role::Field });
                }
            }
            ItemKind::Trait { .. } => {}
            ItemKind::Impl { .. } => self.header(self.current, Role::Assumed, spots)?,
            ItemKind::Const { .. } => add(whole(item.def)?, Role::Required),
            ItemKind::Static { .. } => add(whole(item.def)?, Role::Required),
            ItemKind::Alias(_) if item.parent.is_none() => return Ok(()),
            ItemKind::Alias(_) => add(whole(item.def)?, Role::Required),
            ItemKind::AssocType { default, .. } => {
                if default.is_some() {
                    add(whole(item.def)?, Role::Required);
                }
                self.clauses(outline.bounds(item.def).ok_or(NO_OUTLINE)?, spots);
            }
        }
        self.clauses(outline.clauses(item.def).ok_or(NO_OUTLINE)?, spots);
        Ok(())
    }

    fn clauses(&self, clauses: &'w Clauses, spots: &mut Vec<Spot<'w>>) {
        let mut add = |part: Part| {
            spots.push(Spot {
                term: part.term,
                regions: clauses.regions(part),
                outside: Outside::Bound,
                role: Role::Required,
            });
        };
        for fact in clauses.list.iter().filter(|fact| !self.asks_nothing(fact)) {
            match *fact {
                Fact::Trait(of) | Fact::Outlives(of, _) | Fact::WellFormed(of) => add(of),
                Fact::Projection(of, to) => {
                    add(of);
                    add(to);
                }
                Fact::Longer(..) | Fact::ConstType(..) => {}
            }
        }
    }

    /// Whether no type in a clause has to be well formed for it.
    fn asks_nothing(&self, fact: &Fact) -> bool {
        let types = &self.infer.types;
        match *fact {
            Fact::Trait(of) => {
                types.def(of.term) == self.outline.sizes.sized && types.kind(types.arg(of.term, 0)) == Kind::Param
            }
            Fact::Longer(..) | Fact::ConstType(..) => true,
            Fact::Projection(..) | Fact::Outlives(..) | Fact::WellFormed(_) => false,
        }
    }

    /// The types in the header of an `impl`.
    fn header(&self, id: ItemId, role: Role, spots: &mut Vec<Spot<'w>>) -> Checks<()> {
        let item = self.written.item(id);
        let ItemKind::Impl { .. } = item.kind else { return Ok(()) };
        match self.outline.header(item.def).ok_or(NO_OUTLINE)? {
            Some(header) => self.split(header, role, spots),
            None => {
                let whole = self.outline.whole(item.def).ok_or(NO_OUTLINE)?;
                spots.push(Spot { term: whole.term, regions: &whole.regions, outside: Outside::Named, role });
            }
        }
        Ok(())
    }

    /// Adds each argument of a term on its own.
    fn split(&self, whole: &'w Whole, role: Role, spots: &mut Vec<Spot<'w>>) {
        let types = &self.infer.types;
        let mut at = 0;
        for term in types.view(whole.term).args() {
            let end = at + if at == whole.regions.len() { 0 } else { places(types, term) };
            spots.push(Spot { term, regions: &whole.regions[at..end], outside: Outside::Named, role });
            at = end;
        }
    }

    /// Whether a type in the term binds some of its lifetimes. Then these are a part of what it is.
    fn binds(spot: Spot<'_>) -> bool {
        let is_named = |up: u16| up == OUTSIDE && spot.outside == Outside::Named;
        spot.regions.iter().any(|one| matches!(*one, Region::Bound(_, up) if !is_named(up)))
    }

    fn needs_of(&mut self, spot: Spot<'w>) -> Checks<Rc<Needs>> {
        let types = &self.infer.types;
        let is_plain = spot.regions.is_empty() && !types.has(spot.term, Flags::PARAM);
        if types.kind(spot.term) == Kind::Param || is_plain && self.glance_over(spot.term) != Glance::Unknown {
            return Ok(Rc::clone(&self.nothing));
        }
        if Self::binds(spot) {
            let term = exact(&mut self.infer.types, spot.term, spot.regions, spot.outside);
            return Ok(self.needs_of_exact(term)?.0);
        }
        self.needs_by(spot.term, |types, key| (open_all(types, key), places(types, key)))
    }

    /// The same for a term that has its lifetimes, which come with it as they are in its places.
    fn needs_of_exact(&mut self, term: Term) -> Checks<(Rc<Needs>, Vec<Term>)> {
        let mut found = Vec::new();
        let key = open(&mut self.infer.types, term, &mut found);
        Ok((self.needs_by(key, |_, key| (key, found.len()))?, found))
    }

    /// The needs that are kept under a key. The function makes a term of it, and tells how many lifetimes are open there.
    fn needs_by(&mut self, key: Term, term: impl FnOnce(&mut Types<'s>, Term) -> (Term, usize)) -> Checks<Rc<Needs>> {
        let list = usize::from(self.is_special || self.infer.types.has(key, Flags::PARAM));
        if let Some(known) = self.needs[list].get(&key) {
            return Ok(Rc::clone(known));
        }
        self.ready()?;
        let (term, count) = term(&mut self.infer.types, key);
        let needs = self.find(term, count as u32)?;
        let is_nothing = needs.own.is_empty() && needs.implied.is_empty() && needs.asked.is_empty();
        let needs = if is_nothing { Rc::clone(&self.nothing) } else { Rc::new(needs) };
        self.needs[list].insert(key, Rc::clone(&needs));
        Ok(needs)
    }

    /// The lifetimes in the places of a term, in the order that [`Lifetimes::needs_of`] has them.
    fn table(&mut self, spot: Spot<'w>) -> Vec<Term> {
        let types = &mut self.infer.types;
        if !Self::binds(spot) {
            return spot.regions.iter().map(|&region| lifetime(types, region)).collect();
        }
        let mut found = Vec::new();
        let term = exact(types, spot.term, spot.regions, spot.outside);
        open(types, term, &mut found);
        found
    }

    /// Works out what a term needs whose lifetimes are open.
    fn find(&mut self, term: Term, first: u32) -> Checks<Needs> {
        let (mut own, mut implied) = (Vec::new(), Vec::new());
        let outer = std::mem::replace(&mut self.infer.opened, first);
        let asked = self.demanded(|infer| {
            infer.needed(term, &mut own)?;
            let types = &infer.types;
            if types.has(term, ALIAS) && types.kind(term) != Kind::Trait && !escapes(types, term, 0) {
                let normal = infer.normal(term)?;
                infer.needed(normal, &mut implied)?;
            }
            infer.select()?;
            for limit in own.iter_mut().chain(&mut implied) {
                *limit = limit.each(|term| infer.resolve(term));
            }
            Ok(())
        })?;
        let infer = &mut self.infer;
        infer.limits = asked;
        let mut terms: Vec<_> = own.iter().chain(&implied).flat_map(|limit| limit.terms()).collect();
        infer.settle(&mut terms, first);
        let mut terms = terms.into_iter();
        let mut next = |_| terms.next().expect("two for each limit");
        let mut again = |limits: Vec<Limit>| {
            let mut new = Vec::new();
            for limit in limits {
                let limit = limit.each(&mut next);
                if !infer.always_holds(limit) && !new.contains(&limit) {
                    new.push(limit);
                }
            }
            new
        };
        let (own, implied) = (again(own), again(implied));
        let needs = Needs { opened: infer.opened, own, implied, asked: std::mem::take(&mut infer.limits) };
        infer.opened = outer;
        Ok(needs)
    }

    /// Registers goals and tells what they demand of lifetimes. All of them have to hold otherwise.
    fn demanded(
        &mut self,
        register: impl FnOnce(&mut Infer<'w, 's, Exact<'w, 's, A>>) -> Checks<()>,
    ) -> Checks<Vec<Limit>> {
        self.infer.limits.clear();
        let mut limits = Vec::new();
        self.infer.probe(|infer| {
            register(infer)?;
            match infer.finish()? {
                Answer::Yes => limits = std::mem::take(&mut infer.limits),
                _ => return Err(Stop::Unknown("a clause that holds without lifetimes only")),
            }
            for limit in &mut limits {
                *limit = limit.each(|term| infer.resolve(term));
            }
            Ok(())
        })?;
        Ok(limits)
    }

    /// Gives the solver the clauses of the current item.
    fn ready(&mut self) -> Checks<()> {
        if !self.is_ready {
            let environment = self.environment(self.current)?;
            self.infer.next_body(environment);
            self.infer.is_special |= self.is_special;
            self.is_ready = true;
        }
        self.infer.steps = 0;
        Ok(())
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
            _ => self.infer.close_over(self.infer.world.clauses(item.def))?,
        };
        self.environments[id.0 as usize] = Some(found);
        Ok(found)
    }

    /// What else an item needs, because of what it is.
    fn others(&mut self) -> Checks<Vec<Limit>> {
        let (written, outline) = (self.written, self.outline);
        let item = written.item(self.current);
        let has_lifetime = || outline.generics(item.def).is_some_and(|all| all.params.contains(&ParamKind::Region));
        match (item.kind, item.parent) {
            (ItemKind::Adt { .. }, _) if !item.params.places().is_empty() => {
                self.uses_all(item.def)?;
                Ok(Vec::new())
            }
            (ItemKind::Trait { members, .. }, _) => {
                self.required(&written.members[members])?;
                Ok(Vec::new())
            }
            (ItemKind::Impl { .. }, _) => {
                let Some(header) = outline.header(item.def).ok_or(NO_OUTLINE)? else { return Ok(Vec::new()) };
                if has_lifetime() {
                    self.constrained(item.def)?;
                }
                self.fits_trait(header)
            }
            (ItemKind::Alias(_), Some(_)) => self.fits_bounds(item.def),
            (ItemKind::Function { is_method: true, .. }, Some(parent)) => {
                let parent = written.item(parent);
                let ItemKind::Impl { .. } = parent.kind else { return Ok(Vec::new()) };
                let itself = outline.whole(parent.def).ok_or(NO_OUTLINE)?;
                if itself.regions.is_empty() { Ok(Vec::new()) } else { self.receiver(item.def, parent.def, itself) }
            }
            _ => Ok(Vec::new()),
        }
    }

    /// Whether a type uses all of its parameters in some way that matters, or a clause tells what they are.
    fn uses_all(&mut self, adt: Def) -> Checks<()> {
        let world = self.infer.world;
        let uses = world.loader.uses(adt).iter().zip(0..);
        let known: Vec<u32> = uses.filter(|&(&how, _)| how != Use::NONE).map(|(_, number)| number).collect();
        let params = &world.generics(adt).params;
        let is_left = |known: &[u32]| {
            params.iter().zip(0..).any(|(&kind, number)| kind != ParamKind::Const && !known.contains(&number))
        };
        if is_left(&known) && is_left(&self.told(adt, known)) {
            return Err(Stop::Mismatch("a parameter that nothing in a type uses"));
        }
        Ok(())
    }

    /// Adds the parameters that a clause of the item tells, because it says what an associated type is.
    fn told(&self, item: Def, mut known: Vec<u32>) -> Vec<u32> {
        let types = &self.infer.types;
        loop {
            let before = known.len();
            for &clause in self.infer.world.clauses(item) {
                let Clause::Projection(of, to) = clause else { continue };
                let mut needed = Vec::new();
                params_of(types, of, true, &mut needed);
                if needed.iter().all(|one| known.contains(one)) {
                    params_of(types, to, false, &mut known);
                }
            }
            if known.len() == before {
                return known;
            }
        }
    }

    /// Whether the header of an `impl` tells every lifetime that one of its associated types mentions, as in
    /// `rustc_hir_analysis/src/impl_wf_check.rs`.
    fn constrained(&mut self, item: Def) -> Checks<()> {
        let world = self.infer.world;
        let facts = world.implementation(item);
        if facts.types.is_empty() {
            return Ok(());
        }
        let types = &self.infer.types;
        let mut known = Vec::new();
        params_of(types, facts.trait_ref.unwrap_or(facts.self_type), false, &mut known);
        let is_left = |known: &[u32]| {
            let mut used = Vec::new();
            facts.types.values().for_each(|&ty| params_of(types, ty, true, &mut used));
            let params = &world.generics(item).params;
            // The parameters of the associated type itself come behind those.
            used.iter().any(|&one| params.get(one as usize) == Some(&ParamKind::Region) && !known.contains(&one))
        };
        if is_left(&known) && is_left(&self.told(item, known)) {
            return Err(Stop::Mismatch("a lifetime that nothing tells"));
        }
        Ok(())
    }

    /// What a trait asks of those that it is implemented for.
    fn fits_trait(&mut self, header: &Whole) -> Checks<Vec<Limit>> {
        let world = self.infer.world;
        let types = &self.infer.types;
        let of = types.def(header.term);
        let asks = |clause: &Clause| match *clause {
            Clause::Trait(one) => types.def(one) != of && !world.is_about_size(types.def(one)),
            Clause::Projection(..) => true,
        };
        let is_plain = header.regions.is_empty() && !types.has(header.term, Flags::PARAM);
        let is_done = !world.clauses(of).iter().any(asks) && (is_plain || world.limits(of).is_empty());
        if is_done || is_plain && self.is_all_said(of, header.term) {
            return Ok(Vec::new());
        }
        self.ready()?;
        let header = exact(&mut self.infer.types, header.term, &header.regions, Outside::Named);
        let args = self.infer.types.args(header);
        self.infer.opened = 0;
        self.demanded(|infer| {
            let mut own = Vec::new();
            infer.needed_by(of, &args, &mut own, |_, _, clause| clause != Clause::Trait(header))?;
            infer.limits.append(&mut own);
            infer.register_limits(world.promises(of), &args)?;
            if world.is(of, Known::Copy) {
                // Every field has to be `Copy` for these lifetimes, not only for some.
                let adt = args[0];
                let (def, args) = (infer.types.def(adt), infer.types.args(adt));
                for &field in world.loader.fields(def) {
                    let field = infer.instance(field, &args)?;
                    let goal = infer.types.make(Kind::Trait, of.0, &[field]);
                    infer.register(Goal::Clause(Clause::Trait(goal)));
                }
            }
            Ok(())
        })
    }

    /// Whether a trait asks a type without parameters and lifetimes only for what somebody has written just so. That is the
    /// case for most types that derive something, and saves the search for a proof.
    fn is_all_said(&mut self, of: Def, header: Term) -> bool {
        let world = self.infer.world;
        let types = &mut self.infer.types;
        let args = types.args(header);
        let is_all =
            world.clauses(of).iter().all(|&clause| match each(clause, |term| types.instantiate(term, &args)) {
                Clause::Trait(goal) => {
                    goal == header || world.is_about_size(types.def(goal)) || world.loader.is_said(types, goal)
                }
                Clause::Projection(..) => false,
            });
        // The fields have to be `Copy` as well.
        is_all
            && (!world.is(of, Known::Copy)
                || world.loader.fields(types.def(args[0])).iter().all(|&field| {
                    let goal = types.make(Kind::Trait, of.0, &[field]);
                    world.loader.is_said(types, goal)
                }))
    }

    /// What the declaration of an associated type asks of its value in an `impl`.
    fn fits_bounds(&mut self, item: Def) -> Checks<Vec<Limit>> {
        let (Some(declared), world) = (self.declared, self.infer.world) else { return Ok(Vec::new()) };
        let whole = self.outline.whole(item).ok_or(NO_OUTLINE)?;
        let types = &self.infer.types;
        let is_sized = |clause: &Clause| matches!(*clause, Clause::Trait(one) if world.is_about_size(types.def(one)));
        let is_plain = whole.regions.is_empty() && !types.has(whole.term, Flags::PARAM);
        let (clauses, limits) = world.own(declared);
        if limits.is_empty() && clauses.iter().all(is_sized) && (is_plain || world.promises(declared).is_empty()) {
            let types = &mut self.infer.types;
            let is_done = world.bounds(declared).all().iter().all(|&clause| {
                let Clause::Trait(one) = clause else { return false };
                let about = types.arg(one, 0);
                let is_simple =
                    types.view(one).len() == 1 && types.kind(about) == Kind::Rigid && types.def(about) == declared;
                world.is_about_size(types.def(one))
                    || is_plain && is_simple && {
                        let goal = types.make(Kind::Trait, types.data(one), &[whole.term]);
                        world.loader.is_said(types, goal)
                    }
            });
            if is_done {
                return Ok(Vec::new());
            }
        }
        self.ready()?;
        let ty = exact(&mut self.infer.types, whole.term, &whole.regions, Outside::Named);
        let (args, own) = self.arguments_of(item)?;
        let itself = self.infer.types.make(Kind::Rigid, declared.0, &args);
        self.infer.opened = 0;
        self.demanded(|infer| {
            // The bounds are about the type as it is used, so it has to exist whenever the `impl` says so.
            infer.register_clauses(clauses, &args)?;
            infer.register_limits(limits, &args)?;
            for &clause in world.bounds(declared).all() {
                let types = &mut infer.types;
                let clause = each(clause, |term| {
                    let term = types.instantiate(term, &args);
                    types.exchange(term, itself, ty)
                });
                let clause = infer.clause(clause, &own)?;
                infer.register(Goal::Clause(clause));
            }
            for &limit in world.promises(declared) {
                let types = &mut infer.types;
                let limit = limit.each(|term| {
                    let term = types.instantiate(term, &args);
                    types.exchange(term, itself, ty)
                });
                let limit = infer.limit(limit, &own)?;
                infer.limits.push(limit);
            }
            Ok(())
        })
    }

    /// The arguments that make an item of the trait the one for the current `impl`, and those of the item itself.
    fn arguments_of(&mut self, item: Def) -> Checks<(Vec<Term>, Vec<Term>)> {
        let world = self.infer.world;
        let generics = world.generics(item);
        let parent = generics.parent.ok_or(NO_OUTLINE)?;
        let header = world.implementation(parent).trait_ref.ok_or(NO_OUTLINE)?;
        let types = &mut self.infer.types;
        let own = identity(types, &generics.params);
        let mut args = types.args(header);
        args.extend_from_slice(&own[generics.outer..]);
        Ok((args, own))
    }

    /// Adds what the clauses of the item say about lifetimes.
    fn known(&mut self, given: &mut Vec<Limit>) -> Checks<()> {
        self.ready()?;
        let def = self.written.item(self.current).def;
        let args = identity(&mut self.infer.types, &self.infer.world.generics(def).params);
        self.known_from(&[(self.infer.world.limits(def), &args)], given)
    }

    /// Adds these limits, each list for its arguments, and what the clauses that the solver has say about lifetimes.
    fn known_from(&mut self, limits: &[(&[Limit], &[Term])], given: &mut Vec<Limit>) -> Checks<()> {
        self.infer.probe(|infer| {
            let start = given.len();
            for &(limits, args) in limits {
                for &limit in limits {
                    given.push(infer.limit(limit, args)?);
                }
            }
            for &clause in infer.environment {
                let Clause::Trait(of) = clause else { continue };
                let promises = infer.world.promises(infer.types.def(of));
                if !promises.is_empty() {
                    let args = infer.types.args(of);
                    for &limit in promises {
                        given.push(infer.limit(limit, &args)?);
                    }
                }
            }
            infer.select()?;
            for limit in &mut given[start..] {
                *limit = limit.each(|term| infer.resolve(term));
            }
            Ok(())
        })
    }

    /// Whether everything that is asked for follows from what is known.
    fn hold(&mut self, given: &[Limit], asked: Vec<Limit>) -> Checks<()> {
        let world = self.infer.world;
        self.infer.limits = asked;
        if self.any.is_empty() {
            self.infer.settle(&mut [], 0);
        }
        let asked = std::mem::take(&mut self.infer.limits);
        let mut known = Order::default();
        for &limit in given {
            known.add(world, &self.infer.types, limit);
        }
        let mut wanted = Order::default();
        for &limit in &asked {
            wanted.add(world, &self.infer.types, limit);
        }
        let forever = self.infer.types.common.forever;
        for &(any, before) in &self.any {
            let types = &self.infer.types;
            let is_older = |one: Term| types.kind(one) == Kind::Open && types.data(one) < before;
            let mut older = Vec::new();
            for one in wanted.longer.iter().flat_map(|&(one, than)| [one, than]) {
                if is_older(one) && !older.contains(&one) {
                    older.push(one);
                }
            }
            // Such a lifetime can outlive any one only if it never ends.
            older.retain(|&one| wanted.reached(one, |one| types.kind(one) == Kind::Open).contains(&any));
            wanted.longer.extend(older.into_iter().map(|one| (one, forever)));
        }
        let is_open = |types: &Types<'_>, one: Term| types.kind(one) == Kind::Open;
        let mut proof = Proof { infer: &mut self.infer, known: &known };
        for &(one, than) in &wanted.longer {
            // What an open lifetime has to outlive counts for whatever has to outlive it.
            if is_open(&proof.infer.types, one) {
                continue;
            }
            for than in wanted.reached(than, |one| is_open(&proof.infer.types, one)) {
                if !is_open(&proof.infer.types, than) && !proof.longer(one, than) {
                    return Err(TOO_SHORT);
                }
            }
        }
        for &(part, than) in &wanted.types {
            for than in wanted.reached(than, |one| is_open(&proof.infer.types, one)) {
                if !is_open(&proof.infer.types, than) && !proof.outlives(part, than)? {
                    return Err(TOO_SHORT);
                }
            }
        }
        Ok(())
    }
}

/// What lives longer than what.
#[derive(Default)]
struct Order {
    longer: Vec<(Term, Term)>,
    /// Parameters and associated types.
    types: Vec<(Term, Term)>,
}

impl Order {
    fn add<L: Loader>(&mut self, world: &World<L>, types: &Types<'_>, limit: Limit) {
        match limit {
            Limit::Longer(one, than) => self.longer.push((one, than)),
            Limit::Equal(one, other) => self.longer.extend([(one, other), (other, one)]),
            Limit::Type(ty, than) => {
                let mut parts = Vec::new();
                components(world, types, ty, &mut parts);
                for part in parts {
                    let list = if types.kind(part).is_lifetime() { &mut self.longer } else { &mut self.types };
                    list.push((part, than));
                }
            }
        }
    }

    /// The lifetime itself and everything that it outlives. The search goes on only from those that `goes_on` allows.
    fn reached(&self, from: Term, goes_on: impl Fn(Term) -> bool) -> Vec<Term> {
        let mut all = vec![from];
        let mut next = 0;
        while next < all.len() {
            let from = all[next];
            next += 1;
            if goes_on(from) {
                for &(_, than) in self.longer.iter().filter(|&&(one, _)| one == from) {
                    if !all.contains(&than) {
                        all.push(than);
                    }
                }
            }
        }
        all
    }
}

struct Proof<'p, 'w, 's, L> {
    infer: &'p mut Infer<'w, 's, L>,
    known: &'p Order,
}

impl<L: Loader> Proof<'_, '_, '_, L> {
    /// Whether the first lifetime is known to outlive the second one.
    fn longer(&self, one: Term, than: Term) -> bool {
        let forever = self.infer.types.common.forever;
        one == than || self.known.reached(one, |_| true).iter().any(|&one| one == than || one == forever)
    }

    /// The same for a parameter or an associated type.
    fn outlives(&mut self, part: Term, than: Term) -> Checks<bool> {
        let said = self.known.types.iter().filter(|&&(known, _)| known == part);
        if said.into_iter().any(|&(_, known)| self.longer(known, than)) {
            return Ok(true);
        }
        let types = &self.infer.types;
        if types.kind(part) == Kind::Param {
            return Ok(false);
        }
        if self.is_unknown(part) {
            return Err(Stop::Unsupported("an associated type with a lifetime that is not known"));
        }
        let world = self.infer.world;
        let args = types.args(part);
        for &limit in world.promises(types.def(part)) {
            let types = &mut self.infer.types;
            let limit = limit.each(|term| types.instantiate(term, &args));
            if let Limit::Type(ty, known) = limit
                && ty == part
                && self.longer(known, than)
            {
                return Ok(true);
            }
        }
        // Whatever it is made of may be all that it has.
        let mut parts = Vec::new();
        arguments(world, &self.infer.types, part, &mut parts);
        for part in parts {
            let is_lifetime = self.infer.types.kind(part).is_lifetime();
            if !if is_lifetime { self.longer(part, than) } else { self.outlives(part, than)? } {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a lifetime in it is to be found out.
    fn is_unknown(&self, term: Term) -> bool {
        let view = self.infer.types.view(term);
        Kind::of(&view) == Kind::Open || view.flags().has_any(LOOSE) && view.args().any(|arg| self.is_unknown(arg))
    }
}

impl<L: Loader> Infer<'_, '_, L> {
    /// Notes what the definitions in a type ask of its lifetimes, and registers their clauses.
    fn needed(&mut self, ty: Term, own: &mut Vec<Limit>) -> Checks<()> {
        let view = self.types.view(ty);
        if view.is_empty() {
            return Ok(());
        }
        // Nothing lives longer than what lives forever. A clause may still ask for something for each `'x`.
        let is_fixed = !view.flags().has_any(Flags::PARAM.with(LOOSE));
        let (kind, def) = (Kind::of(&view), Def(view.data()));
        let args = self.types.args(ty);
        match kind {
            Kind::Ref | Kind::Dyn if is_fixed => {}
            Kind::Adt | Kind::Alias | Kind::Rigid | Kind::Opaque => self.needed_by(def, &args, own, |_, _, _| true)?,
            Kind::Trait => {
                let world = self.world;
                self.needed_by(def, &args, own, |types, clause, _| !world.implies(types, def, clause))?;
            }
            Kind::Ref if !escapes(&self.types, ty, 0) => {
                let to = self.normalize(args[0])?;
                own.push(Limit::Type(to, args[1]));
            }
            Kind::Dyn if !escapes(&self.types, ty, 0) => {
                let world = self.world;
                let shape = world.shape(def.0);
                if let Some(principal) = shape.principal {
                    let itself = self.types.leaf(Kind::Param, 0);
                    let mut args = self.principal_args(ty, shape.args);
                    args[0] = itself;
                    let ours = self.types.arg(ty, self.types.view(ty).len() - 1);
                    for &limit in world.promises(principal) {
                        let limit = limit.each(|term| self.types.instantiate(term, &args));
                        if let Limit::Type(of, than) = limit
                            && of == itself
                            && !escapes(&self.types, than, 0)
                        {
                            own.push(Limit::Longer(ours, than));
                        }
                    }
                }
            }
            _ => {}
        }
        for arg in args {
            // Nothing is asked of what these say about a lifetime of a `for<'a>` around them.
            if !matches!(kind, Kind::Trait | Kind::Alias | Kind::Rigid) || !escapes(&self.types, arg, 0) {
                self.needed(arg, own)?;
            }
        }
        Ok(())
    }

    /// The same for the clauses of one definition. `counts` gets each of them as it is declared, and for the arguments.
    fn needed_by(
        &mut self,
        of: Def,
        args: &[Term],
        own: &mut Vec<Limit>,
        counts: impl Fn(&Types<'_>, Clause, Clause) -> bool,
    ) -> Checks<()> {
        let world = self.world;
        for &clause in world.clauses(of) {
            let there = each(clause, |term| self.types.instantiate(term, args));
            let (Clause::Trait(one) | Clause::Projection(one, _)) = there;
            let escapes = match there {
                Clause::Trait(of) => escapes(&self.types, of, 0),
                Clause::Projection(of, to) => escapes(&self.types, of, 0) || escapes(&self.types, to, 0),
            };
            if escapes || world.is_about_size(self.types.def(one)) || !counts(&self.types, clause, there) {
                continue;
            }
            let clause = self.clause(clause, args)?;
            self.register(Goal::Clause(clause));
        }
        for &limit in world.limits(of) {
            let there = limit.each(|term| self.types.instantiate(term, args));
            if !there.terms().iter().any(|&term| escapes(&self.types, term, 0)) {
                own.push(self.limit(limit, args)?);
            }
        }
        Ok(())
    }

    /// Whether a limit says nothing.
    fn always_holds(&self, limit: Limit) -> bool {
        match limit {
            Limit::Type(ty, _) => !self.types.has(ty, Flags::PARAM.with(LOOSE)),
            Limit::Longer(one, than) => one == than || one == self.types.common.forever,
            Limit::Equal(one, other) => one == other,
        }
    }
}

/// The numbers of the parameters that a term mentions, each once. An associated type does not tell for what it is one, so
/// those inside of it count only for `all`.
fn params_of(types: &Types<'_>, term: Term, all: bool, found: &mut Vec<u32>) {
    let view = types.view(term);
    match Kind::of(&view) {
        Kind::Param | Kind::Life => {
            if !found.contains(&view.data()) {
                found.push(view.data());
            }
        }
        Kind::Alias | Kind::Rigid if !all => {}
        _ if view.flags().has_any(Flags::PARAM) => view.args().for_each(|arg| params_of(types, arg, all, found)),
        _ => {}
    }
}
