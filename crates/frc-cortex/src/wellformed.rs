//! Checks items without their bodies: whether every type in them satisfies what its definition asks for, and whether an
//! `impl` has what its trait asks for (plan §11, and spike K10 in §26.3). [`crate::lifetimes`] looks at the lifetimes of what
//! holds without them.
//!
//! What has to hold follows rustc at 6f5af70d5 (MIT or Apache-2.0): `rustc_hir_analysis/src/check/wfcheck.rs`,
//! `rustc_hir_analysis/src/check/check.rs`, `rustc_hir_analysis/src/check/compare_impl_item.rs`,
//! `rustc_hir_analysis/src/impl_wf_check.rs`, `rustc_trait_selection/src/traits/wf.rs` and
//! `rustc_trait_selection/src/traits/dyn_compatibility.rs`.
//!
//! An item is accepted, or rustc decides about it. rustc leaves out what mentions the lifetimes of a `for<'a>`, and this
//! does not, so it may ask for more.

use std::collections::{HashMap, HashSet};

use frc_base::{Flags, Interner, Term, Terms};

use crate::coherence::Coherence;
use crate::collect::{Abroad, Fact, Outline, Part, Region, Whole, is_identity};
use crate::exact::Exact;
use crate::facts::{Clause, Fast, Known, Loader, ParamKind, World};
use crate::home::{Home, add_with_supers, clause, each, is_sized_by_kind};
use crate::infer::{Checks, Goal, Infer, Stop};
use crate::lifetimes::Lifetimes;
use crate::solve::Answer;
use crate::types::{ALIAS, Def, Kind, Types};
use crate::written::{AdtSort, ItemId, ItemKind, Many, Member, MemberKind, Needed, Place, Written};

type Seen = HashSet<Term, Fast>;

pub struct Checker<'w, 's, A> {
    infer: Infer<'w, 's, Home<'w, 's, A>>,
    coherence: Coherence<'w, 's, A>,
    lifetimes: Lifetimes<'w, 's, A>,
    written: &'w Written,
    outline: &'w Outline<A>,
    /// By item.
    environments: Vec<Option<&'w [Clause]>>,
    /// Types that are well formed: everywhere, because they mention no parameters, and in the current item.
    fine: [Seen; 2],
    /// The associated types that a `dyn` type for a trait has to give, or nothing if there may be no such type.
    dyns: HashMap<Def, Option<Vec<Def>>, Fast>,
    /// The item that is checked.
    current: Option<ItemId>,
    /// Where the types of the constants come from that its types mention.
    constants: Option<ItemId>,
    /// For messages: what does not hold.
    refused: Option<Term>,
}

pub(crate) const NO_OUTLINE: Stop = Stop::Unsupported("an item without an outline");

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
            fine: Default::default(),
            dyns: HashMap::default(),
            current: None,
            constants: None,
            refused: None,
        }
    }

    pub fn types(&self) -> &Types<'s> {
        &self.infer.types
    }

    /// For messages: what did not hold in the last item that was not accepted.
    pub fn refused(&self) -> Option<Term> {
        self.refused
    }

    /// Whether an item is well formed. An error that is no mismatch means that this cannot decide it.
    pub fn check(&mut self, id: ItemId) -> Checks<()> {
        self.refused = None;
        self.current = Some(id);
        let result = self.enter(id).and_then(|()| self.item(id)).and_then(|()| self.compare(id));
        let result = result.and_then(|()| self.close());
        let result = result.and_then(|()| self.lifetimes.check(&mut self.infer.types.terms));
        if result.is_err() {
            self.fine[1].clear();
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
            self.fine[1].clear();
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
        self.fine[1].clear();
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

    /// Something has to hold here.
    fn hold(&mut self, clause: Clause) -> Checks<()> {
        if self.infer.environment.contains(&clause) {
            return Ok(());
        }
        let goal = match clause {
            Clause::Trait(goal) if !self.infer.types.has(goal, Flags::INFER) => goal,
            _ => {
                self.infer.register(Goal::Clause(clause));
                return Ok(());
            }
        };
        let answer = self.infer.prove(goal)?;
        if answer != Answer::Yes {
            self.refused = Some(goal);
        }
        match answer {
            Answer::Yes => Ok(()),
            Answer::No => Err(Stop::Mismatch("a clause does not hold")),
            Answer::Maybe => Err(Stop::Unknown("a clause stays open")),
        }
    }

    fn hold_known(&mut self, of: Known, ty: Term) -> Checks<()> {
        let of = self.infer.world.known(of).ok_or(Stop::Unsupported("a trait that `core` does not have"))?;
        let goal = self.infer.types.make(Kind::Trait, of.0, &[ty]);
        self.hold(Clause::Trait(goal))
    }

    fn sized(&mut self, ty: Term) -> Checks<()> {
        let ty = self.normal(ty)?;
        let types = &self.infer.types;
        let kind = types.kind(ty);
        let is_sized = is_sized_by_kind(kind)
            || kind == Kind::Adt && self.infer.world.adt(types.def(ty)).sized_if.is_none()
            || kind == Kind::Tuple && types.view(ty).is_empty();
        if is_sized { Ok(()) } else { self.hold_known(Known::Sized, ty) }
    }

    fn normal(&mut self, ty: Term) -> Checks<Term> {
        self.infer.normal(ty)
    }

    /// The type as written has to be normalized and well formed.
    fn normal_and_well(&mut self, ty: Term) -> Checks<Term> {
        let ty = self.normal(ty)?;
        self.well(ty)?;
        Ok(ty)
    }

    /// Whether the arguments in a type are what its definitions ask for. Associated types may be as they are written.
    fn well(&mut self, ty: Term) -> Checks<()> {
        let view = self.infer.types.view(ty);
        let (kind, def) = (Kind::of(&view), Def(view.data()));
        // What asks for nothing, or for something without parameters, which is checked where that is written.
        if view.is_empty() && kind != Kind::Dyn {
            return Ok(());
        }
        let list = usize::from(view.flags().has_any(Flags::PARAM));
        if self.fine[list].contains(&ty) {
            return Ok(());
        }
        let args = self.infer.types.args(ty);
        let world = self.infer.world;
        match kind {
            Kind::Adt | Kind::Alias | Kind::Rigid | Kind::Opaque => {
                self.constants(def, &args)?;
                self.fits(world.clauses(def), &args)?;
            }
            Kind::Slice | Kind::Pattern => self.sized(args[0])?,
            Kind::Array => {
                self.sized(args[0])?;
                self.constant(args[1], self.infer.types.common.usize)?;
            }
            Kind::Tuple => {
                for &part in &args[..args.len() - 1] {
                    self.sized(part)?;
                }
            }
            Kind::Dyn => {
                let shape = world.shape(def.0);
                if let Some(principal) = shape.principal {
                    self.fits_dyn(principal)?;
                    if !self.dyns[&principal].iter().flatten().all(|one| shape.types.contains(one)) {
                        return Err(Stop::Mismatch("a `dyn` type without all associated types"));
                    }
                    let args = self.infer.principal_args(ty, shape.args);
                    self.constants(principal, &args)?;
                }
            }
            _ => {}
        }
        for arg in args {
            self.well(arg)?;
        }
        self.fine[list].insert(ty);
        Ok(())
    }

    /// Whether clauses hold for these arguments.
    fn fits(&mut self, clauses: &[Clause], args: &[Term]) -> Checks<()> {
        let sized = self.outline.sizes.sized.0;
        for &clause in clauses {
            if let Clause::Trait(of) = clause {
                let types = &self.infer.types;
                let me = types.view(types.arg(of, 0));
                if types.data(of) == sized && Kind::of(&me) == Kind::Param {
                    self.sized(args[me.data() as usize])?;
                    continue;
                }
            }
            let clause = self.infer.clause(clause, args)?;
            self.hold(clause)?;
        }
        Ok(())
    }

    /// Whether the constants among the arguments for an item have the right types. Values are computed for the type that
    /// they need, so this looks at parameters.
    fn constants(&mut self, of: Def, args: &[Term]) -> Checks<()> {
        let generics = self.infer.world.generics(of);
        let is_const = |&(kind, _): &(&ParamKind, &Term)| *kind == ParamKind::Const;
        let given: Vec<_> = generics.params.iter().zip(args).filter(is_const).map(|(_, &arg)| arg).collect();
        if !given.iter().any(|&arg| self.infer.types.kind(arg) == Kind::Param) {
            return Ok(());
        }
        let mut wanted = generics.parent.map_or_else(Vec::new, |parent| self.const_types(parent));
        wanted.append(&mut self.const_types(of));
        given.into_iter().zip(wanted).try_for_each(|(given, wanted)| self.constant(given, wanted))
    }

    fn constant(&mut self, given: Term, wanted: Term) -> Checks<()> {
        let view = self.infer.types.view(given);
        if Kind::of(&view) != Kind::Param {
            return Ok(());
        }
        let number = view.data();
        let mut around = self.current;
        while let Some(id) = around {
            let item = self.written.item(id);
            for fact in &self.outline.clauses(item.def).ok_or(NO_OUTLINE)?.list {
                if let Fact::ConstType(param, ty) = *fact
                    && param == number
                {
                    return if ty == wanted { Ok(()) } else { Err(Stop::Mismatch("a constant of another type")) };
                }
            }
            around = item.parent;
        }
        Err(Stop::Unsupported("a constant that no item here declares"))
    }

    /// Whether there may be a `dyn` type for a trait.
    fn fits_dyn(&mut self, of: Def) -> Checks<()> {
        if !self.dyns.contains_key(&of) {
            let fits = match self.outline.any_supers(of).fits_dyn {
                Some(known) => known,
                None => self.find_fits_dyn(of)?,
            };
            let types = fits.then(|| self.dyn_types(of));
            self.dyns.insert(of, types);
        }
        if self.dyns[&of].is_some() { Ok(()) } else { Err(Stop::Mismatch("a trait that no `dyn` type can have")) }
    }

    /// The associated types that a `dyn` type for this trait has to give.
    fn dyn_types(&self, of: Def) -> Vec<Def> {
        let (world, types) = (self.infer.world, &self.infer.types);
        let sized = self.outline.sizes.sized;
        let mut all = Vec::new();
        let mut add = |of: Def| {
            for member in self.outline.any_supers(of).members.iter().filter(|one| one.kind == MemberKind::Type) {
                let generics = world.generics(member.def);
                let is_for_sized = |clause: &Clause| match *clause {
                    Clause::Trait(of) => types.def(of) == sized && is_self(types, types.arg(of, 0)),
                    Clause::Projection(..) => false,
                };
                if generics.outer == generics.params.len() && !world.clauses(member.def).iter().any(is_for_sized) {
                    all.push(member.def);
                }
            }
        };
        add(of);
        for fact in &self.outline.any_supers(of).clauses.list {
            if let Fact::Trait(part) = *fact
                && is_self(types, types.arg(part.term, 0))
            {
                add(types.def(part.term));
            }
        }
        all
    }

    /// The same for a trait of this crate.
    fn find_fits_dyn(&mut self, of: Def) -> Checks<bool> {
        let (written, outline) = (self.written, self.outline);
        let sized = outline.sizes.sized;
        let facts = outline.any_supers(of);
        // The trait itself and its supertraits. Associated types of these do not count as `Self`.
        let mut given = Vec::new();
        for fact in &facts.clauses.list {
            let Fact::Trait(part) = *fact else { continue };
            let types = &self.infer.types;
            if !is_self(types, types.arg(part.term, 0)) {
                continue;
            }
            let def = types.def(part.term);
            if def == sized {
                return Ok(false);
            }
            given.push(part.term);
            match self.fits_dyn(def) {
                Ok(()) => {}
                Err(Stop::Mismatch(_)) => return Ok(false),
                Err(stop) => return Err(stop),
            }
        }
        let generics = outline.generics(of).ok_or(NO_OUTLINE)?;
        let identity = self.infer.types.identity(&generics.params);
        given.push(self.infer.types.make(Kind::Trait, of.0, &identity));

        for fact in &outline.clauses(of).ok_or(NO_OUTLINE)?.list {
            if self.passes_self(fact, None) {
                return Ok(false);
            }
        }
        for member in &facts.members {
            let Some(Place::Item(id)) = written.find(member.def) else { return Err(NO_OUTLINE) };
            let types = &self.infer.types;
            let is_for_sized = |fact: &Fact| match *fact {
                Fact::Trait(of) => types.def(of.term) == sized && is_self(types, types.arg(of.term, 0)),
                _ => false,
            };
            if outline.clauses(member.def).ok_or(NO_OUTLINE)?.list.iter().any(is_for_sized) {
                continue;
            }
            let own = &written.params[written.item(id).params];
            match written.item(id).kind {
                ItemKind::Function { is_method, .. } => {
                    let pointer = outline.function(member.def).ok_or(NO_OUTLINE)?.pointer.term;
                    let is_general = own.iter().any(|param| param.kind != ParamKind::Region);
                    let mentions = |ty| self.mentions_self(ty, Some(&given));
                    let all = types.args(pointer);
                    if !is_method
                        || is_general
                        || !self.leads_to_self(all[0])
                        || all[1..].iter().any(|&ty| mentions(ty))
                    {
                        return Ok(false);
                    }
                    // A `dyn` type never has an auto trait unless every type behind it does.
                    let is_auto =
                        |of: Term| is_self(types, types.arg(of, 0)) && self.infer.world.a_trait(types.def(of)).is_auto;
                    let asks = |fact: &Fact| match *fact {
                        Fact::Trait(of) if is_auto(of.term) => false,
                        Fact::Trait(of) => types.view(of.term).args().any(mentions),
                        Fact::Projection(of, to) => types.view(of.term).args().any(mentions) || mentions(to.term),
                        _ => false,
                    };
                    if outline.clauses(member.def).ok_or(NO_OUTLINE)?.list.iter().any(asks) {
                        return Ok(false);
                    }
                }
                ItemKind::AssocType { .. } => {
                    let bounds = outline.bounds(member.def).ok_or(NO_OUTLINE)?;
                    if !own.is_empty() || bounds.list.iter().any(|fact| self.passes_self(fact, Some(&given))) {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether a method with this type for `self` can be called through a `dyn` type: there is one pointer to `Self`, which
    /// may be pinned. All pointers of `core` and `alloc` for which that is allowed have what they point to first.
    fn leads_to_self(&self, mut ty: Term) -> bool {
        let types = &self.infer.types;
        if is_self(types, ty) {
            return true;
        }
        loop {
            let view = types.view(ty);
            let Some(inner) = view.args().next() else { return false };
            let is_pin = match Kind::of(&view) {
                Kind::Ref => false,
                Kind::Adt => {
                    let facts = self.infer.world.adt(Def(view.data()));
                    facts.is_fundamental && !facts.is_box
                }
                _ => return false,
            };
            if !is_pin {
                return is_self(types, inner);
            }
            ty = inner;
        }
    }

    /// Whether a clause has `Self` as an argument of a trait.
    fn passes_self(&self, fact: &Fact, given: Option<&[Term]>) -> bool {
        let (Fact::Trait(of) | Fact::Projection(of, _)) = *fact else { return false };
        self.infer.types.view(of.term).args().skip(1).any(|arg| self.mentions_self(arg, given))
    }

    /// `given` has the traits whose associated types may be mentioned.
    fn mentions_self(&self, ty: Term, given: Option<&[Term]>) -> bool {
        let types = &self.infer.types;
        let view = types.view(ty);
        if !view.flags().has_any(Flags::PARAM) {
            return false;
        }
        if Kind::of(&view) == Kind::Alias && given.is_some_and(|given| given.iter().any(|&of| self.is_type_of(ty, of)))
        {
            return false;
        }
        is_self(types, ty) || view.args().any(|arg| self.mentions_self(arg, given))
    }

    /// Whether an associated type is one of this trait with these arguments.
    fn is_type_of(&self, alias: Term, of: Term) -> bool {
        let (alias, of) = (self.infer.types.view(alias), self.infer.types.view(of));
        let parent = self.infer.world.generics(Def(alias.data())).parent;
        parent == Some(Def(of.data())) && of.args().zip(alias.args()).all(|(one, two)| one == two)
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
                    self.sized(*all.last().expect("a signature has an output"))?;
                }
                if is_method {
                    self.receiver(id, all[0])?;
                }
                self.clauses(id)
            }
            ItemKind::Adt { sort, is_packed, is_transparent, .. } => {
                let fields = outline.fields(item.def).ok_or(NO_OUTLINE)?;
                let has_size = |field: &&Part| !self.is_nothing(field.term);
                if is_transparent && (sort == AdtSort::Enum || fields.list.iter().filter(has_size).count() > 1) {
                    return Err(Stop::Unsupported("a transparent type that may have several fields with a size"));
                }
                let sized = fields.list.len().saturating_sub(usize::from(sort == AdtSort::Struct));
                for (n, field) in fields.list.iter().enumerate() {
                    let ty = self.normal_and_well(field.term)?;
                    if n < sized {
                        self.sized(ty)?;
                    } else if is_packed && self.sized(ty).is_err() {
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
                    self.sized(ty)?;
                }
                self.clauses(id)
            }
            ItemKind::Static { is_shared, is_foreign, .. } => {
                let ty = self.normal_and_well(outline.whole(item.def).ok_or(NO_OUTLINE)?.term)?;
                self.sized(ty)?;
                if is_shared && !is_foreign { self.hold_known(Known::Sync, ty) } else { Ok(()) }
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
                let needed = shape.principal.map_or_else(Vec::new, |principal| self.dyn_types(principal));
                if !needed.iter().all(|one| shape.types.contains(one)) {
                    return Err(Stop::Mismatch("a `dyn` type without all associated types"));
                }
            }
            Kind::Adt | Kind::Alias | Kind::Rigid => self.constants(def, &args)?,
            Kind::Array => self.constant(args[1], self.infer.types.common.usize)?,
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
            _ => self.hold_known(Known::Copy, ty),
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
        self.constants(of, &normal)?;
        for &clause in world.clauses(of) {
            if let Clause::Trait(one) = clause
                && self.infer.types.def(one) == of
                && is_identity(&self.infer.types, one, normal.len())
            {
                // That is this `impl`.
                continue;
            }
            let clause = self.infer.clause(clause, &normal)?;
            self.hold(clause)?;
        }
        // The supertraits of supertraits as well: an `impl` for one of these may rely on this one here.
        for &clause in &world.a_trait(of).supers {
            let clause = self.infer.clause(clause, &normal)?;
            self.hold(clause)?;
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
                self.hold(clause)?;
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
        let view = self.infer.types.view(term);
        view.flags().has_any(ALIAS)
            && (Kind::of(&view) == Kind::Alias && self.is_type_of(term, of)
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
            self.hold_known(Known::Copy, ty)?;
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
            for (ours, theirs) in self.const_types(item.def).into_iter().zip(self.const_types(other.def)) {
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
            self.fine[1].clear();
            self.infer.next_body(environment);
            for clause in ours {
                let clause = self.infer.clause(clause, &identity)?;
                self.hold(clause)?;
            }
        }
        match item.kind {
            ItemKind::Function { .. } => {
                let ours = outline.function(item.def).ok_or(NO_OUTLINE)?.pointer.term;
                let theirs = self.infer.types.instantiate(world.signature(other.def).pointer, &args);
                self.same(ours, theirs)?;
                if !is_known {
                    self.well(ours)?;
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

    /// The types of the constant parameters that an item itself has.
    fn const_types(&self, item: Def) -> Vec<Term> {
        let abroad = &self.outline.abroad;
        let of = |fact: &Fact| if let Fact::ConstType(_, ty) = *fact { Some(ty) } else { None };
        match self.outline.clauses(item) {
            Some(own) => own.list.iter().filter_map(of).collect(),
            None => {
                let params = abroad.params(item).into_iter().filter(|param| param.kind == ParamKind::Const);
                params.map(|param| abroad.type_of(param.def)).collect()
            }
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
            self.hold(clause)?;
        }
        Ok(())
    }

    fn same(&mut self, one: Term, other: Term) -> Checks<()> {
        if one == other || self.normal(one)? == self.normal(other)? {
            return Ok(());
        }
        self.refused = Some(one);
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
                    self.hold(clause)?;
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
                            self.hold(more)?;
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
            self.well(default)?;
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
        self.hold(clause)
    }

    /// Whether what a clause mentions is well formed. The clause itself is not proven.
    fn fact(&mut self, fact: &Fact) -> Checks<()> {
        let world = self.infer.world;
        match *fact {
            Fact::Trait(of) => {
                let def = self.infer.types.def(of.term);
                let args = self.infer.types.args(of.term);
                self.constants(def, &args)?;
                for &clause in world.clauses(def) {
                    let types = &self.infer.types;
                    let (Clause::Trait(about) | Clause::Projection(about, _)) = clause;
                    let mut about = types.arg(about, 0);
                    while types.kind(about) == Kind::Alias {
                        about = types.arg(about, 0);
                    }
                    // What the trait says about `Self` holds with the clause.
                    if !is_self(types, about) {
                        self.fits(&[clause], &args)?;
                    }
                }
                args.into_iter().try_for_each(|arg| self.well(arg))
            }
            Fact::Projection(of, to) => {
                self.well(of.term)?;
                self.well(to.term)
            }
            Fact::WellFormed(of)
                if self.infer.types.kind(of.term) == Kind::Adt
                    && world.loader.is_local(self.infer.types.def(of.term)) =>
            {
                Err(Stop::Unsupported("a clause that a type of this crate is well formed"))
            }
            Fact::Outlives(of, _) | Fact::WellFormed(of) => self.well(of.term),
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
            self.hold_known(Known::LegacyReceiver, ty)?;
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

/// Whether this is the `Self` of a trait.
fn is_self(types: &Types<'_>, ty: Term) -> bool {
    let view = types.view(ty);
    Kind::of(&view) == Kind::Param && view.data() == 0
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
