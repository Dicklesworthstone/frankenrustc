//! From items as they are written to signatures, generics, clauses and bounds, with their lifetimes (plan §11, and spike K10
//! in §26.3).
//!
//! What something written means follows rustc at 6f5af70d5 (MIT or Apache-2.0), because programs depend on it:
//! `rustc_hir_analysis/src/collect.rs`, `rustc_hir_analysis/src/collect/clauses_of.rs`,
//! `rustc_hir_analysis/src/collect/item_bounds.rs`, `rustc_hir_analysis/src/collect/resolve_bound_vars.rs` and
//! `rustc_hir_analysis/src/hir_ty_lowering/mod.rs`.
//!
//! Terms have no lifetimes. Those of a type stand in a list next to it, in the order in which a walk over the term meets
//! their places.
//!
//! Nothing here reports an error to a user. What is wrong or not handled yet ends with a reason, and rustc decides.

use std::ops::Range;

use frc_base::{Interner, Term};

use crate::facts::{DynShape, Facts, Generics, ParamKind};
use crate::types::{Def, Kind, Name, Types};
use crate::variance::Use;
use crate::written::{
    Arg, Args, Bound, Bounded, Const, Constraint, ItemId, ItemKind, Lifetime, Many, Member, MemberKind,
    Param as Declared, ParamId, Place, Says, Ty, TyId, Written,
};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Region {
    Static,
    /// A generic parameter, by its number.
    Param(u32),
    /// One of a `for<'a>`, by its declaration. The number says how many function pointers and `dyn` types are between it and
    /// the one that declares it, or it is [`OUTSIDE`]. The lifetime of a `dyn` type itself counts as inside of that type.
    Bound(Def, u16),
}

/// No type declares the lifetime, but the function or the clause.
pub const OUTSIDE: u16 = u16::MAX;

impl Region {
    /// The same lifetime with `more` function pointers and `dyn` types around it, if there were `within` of them before.
    fn moved(self, within: u16, more: u16) -> Region {
        match self {
            Region::Bound(def, up) if up != OUTSIDE && up >= within => Region::Bound(def, up + more),
            other => other,
        }
    }
}

/// A term with its lifetimes. A reference has one in front of those inside of it, each [`Kind::Erased`] stands for one, and
/// a `dyn` type has one behind its arguments.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Whole {
    pub term: Term,
    pub regions: Vec<Region>,
}

/// The same as a part of something larger, which has the lifetimes of all its parts.
#[derive(Clone, Copy, Debug)]
pub struct Part {
    pub term: Term,
    start: u32,
    end: u32,
}

impl Part {
    /// The lifetimes are those from `start` to `end` in the list of the whole.
    pub fn new(term: Term, start: usize, end: usize) -> Self {
        Part { term, start: start as u32, end: end as u32 }
    }

    fn range(self) -> Range<usize> {
        self.start as usize..self.end as usize
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Fact {
    Trait(Part),
    /// An associated type, and what it is.
    Projection(Part, Part),
    /// Everything in the type lives as long as this.
    Outlives(Part, Region),
    /// The first one lives as long as the second one.
    Longer(Region, Region),
    WellFormed(Part),
    /// The parameter with this number is a constant of this type.
    ConstType(u32, Term),
}

#[derive(Default, Debug)]
pub struct Clauses {
    pub list: Vec<Fact>,
    /// Clauses of a trait about its own associated types. They are among the bounds of these and do not have to be proven
    /// where the trait is used.
    pub moved: Vec<Fact>,
    regions: Vec<Region>,
}

impl Clauses {
    pub fn new(list: Vec<Fact>, regions: Vec<Region>) -> Self {
        Clauses { list, moved: Vec::new(), regions }
    }

    pub fn regions(&self, part: Part) -> &[Region] {
        &self.regions[part.range()]
    }
}

/// A parameter that an item itself declares, as far as a path to the item needs to know it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Param {
    /// That of the trait, for the `Self` of a trait.
    pub def: Def,
    pub kind: ParamKind,
    pub has_default: bool,
    /// Written as `impl Trait`, so nobody can say what it is.
    pub is_impl: bool,
    pub object: ObjectDefault,
}

/// The lifetime of a `dyn` type that is an argument for the parameter and is written without a lifetime.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjectDefault {
    Static,
    /// That of the argument with this number, without `Self`.
    Arg(u32),
    Ambiguous,
}

#[derive(Default, Debug)]
pub struct Supers {
    /// What the trait itself declares.
    pub members: Vec<Member>,
    /// What `Self: Trait` implies: its supertraits, directly or not, and what is said about their associated types.
    pub clauses: Clauses,
    /// What `Self` outlives.
    pub outlives: Vec<Region>,
    pub is_auto: bool,
    pub is_unsafe: bool,
    /// Whether there may be a `dyn` type for the trait. Nobody knows it yet for one of this crate.
    pub fits_dyn: Option<bool>,
}

impl Supers {
    /// An associated type.
    pub fn named(&self, name: Name) -> Option<Def> {
        types_of(&self.members).find(|one| one.name == name).map(|one| one.def)
    }
}

#[derive(Debug)]
pub struct Function {
    /// The signature as a function pointer.
    pub pointer: Whole,
    /// Its lifetimes that a caller does not give, in the order of declaration.
    pub late: Vec<Def>,
}

/// The fields of all variants.
#[derive(Debug)]
pub struct Fields {
    pub list: Vec<Part>,
    regions: Vec<Region>,
}

impl Fields {
    pub fn new(list: Vec<Part>, regions: Vec<Region>) -> Self {
        Fields { list, regions }
    }

    pub fn regions(&self, part: Part) -> &[Region] {
        &self.regions[part.range()]
    }
}

/// What a path needs to know about items of other crates.
pub trait Abroad {
    /// Those of the item itself, without the item around it.
    fn params(&self, item: Def) -> Vec<Param>;
    /// What an alias stands for, or the default of a parameter.
    fn whole(&self, item: Def) -> Whole;
    fn supers(&self, of: Def) -> Supers;
    /// The number of a shape. Equal shapes have equal numbers.
    fn dynamic(&self, shape: DynShape) -> u32;
    /// Everything that has to hold where the item is used, with that of the item around it and what the fields of a type
    /// need.
    fn rules(&self, item: Def) -> Clauses;
    /// What an associated type is declared to be.
    fn declared(&self, item: Def) -> Clauses;
    fn function(&self, function: Def) -> Function;
    fn fields(&self, adt: Def) -> Fields;
    /// How a type uses each of its parameters.
    fn uses(&self, adt: Def) -> Vec<Use>;
    /// The trait that an `impl` is for, with its arguments.
    fn header(&self, of: Def) -> Option<Whole>;
    /// The associated types in an `impl`, each with its definition in the trait.
    fn values(&self, of: Def) -> Vec<(Def, Whole)>;
}

/// Traits with rules of their own here.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    pub sized: Def,
    pub meta_sized: Def,
    pub pointee_sized: Def,
}

/// The outlines of items, each made when it is first asked for.
pub struct Outline<A> {
    pub abroad: A,
    pub(crate) sizes: Sizes,
    params: Facts<Vec<Param>>,
    wholes: Facts<Whole>,
    supers: Facts<Supers>,
    headers: Facts<Option<Whole>>,
    generics: Facts<Generics>,
    clauses: Facts<Clauses>,
    functions: Facts<Function>,
    fields: Facts<Fields>,
    bounds: Facts<Clauses>,
}

impl<A: Abroad> Outline<A> {
    pub fn new(abroad: A, sizes: Sizes) -> Self {
        Outline {
            abroad,
            sizes,
            params: Facts::new(),
            wholes: Facts::new(),
            supers: Facts::new(),
            headers: Facts::new(),
            generics: Facts::new(),
            clauses: Facts::new(),
            functions: Facts::new(),
            fields: Facts::new(),
            bounds: Facts::new(),
        }
    }

    /// Forgets what is known about an item, so that it can be collected again.
    pub fn forget(&mut self, item: Def) {
        self.params.forget(item.0);
        self.wholes.forget(item.0);
        self.supers.forget(item.0);
        self.headers.forget(item.0);
        self.generics.forget(item.0);
        self.clauses.forget(item.0);
        self.functions.forget(item.0);
        self.fields.forget(item.0);
        self.bounds.forget(item.0);
    }

    /// These are there after [`Collector::collect`].
    pub fn generics(&self, item: Def) -> Option<&Generics> {
        self.generics.peek(item.0)
    }

    pub fn clauses(&self, item: Def) -> Option<&Clauses> {
        self.clauses.peek(item.0)
    }

    pub fn function(&self, item: Def) -> Option<&Function> {
        self.functions.peek(item.0)
    }

    pub fn fields(&self, item: Def) -> Option<&Fields> {
        self.fields.peek(item.0)
    }

    pub fn whole(&self, item: Def) -> Option<&Whole> {
        self.wholes.peek(item.0)
    }

    pub fn supers(&self, item: Def) -> Option<&Supers> {
        self.supers.peek(item.0)
    }

    /// The same for any trait, whether it was asked for already or not. If this crate has it and it was not collected,
    /// whoever knows other crates has to know it as well.
    pub fn any_supers(&self, item: Def) -> &Supers {
        self.supers.get(item.0, || self.abroad.supers(item))
    }

    /// The trait that an `impl` is for, with its arguments. Nothing inside for an inherent one.
    pub fn header(&self, item: Def) -> Option<&Option<Whole>> {
        self.headers.peek(item.0)
    }

    /// Of an associated type.
    pub fn bounds(&self, item: Def) -> Option<&Clauses> {
        self.bounds.peek(item.0)
    }
}

/// Why something has no answer here.
pub type Collects<T> = Result<T, &'static str>;

const AMBIGUOUS: &str = "an associated type that several bounds have";

/// A parameter without a number in the generics of its item.
const LATE: u32 = u32::MAX;

/// An item whose parameters have no numbers yet.
const NOT_YET: u32 = u32::MAX;

/// Where a lifetime of a function appears.
mod seen {
    pub const INPUT: u8 = 1;
    pub const OUTPUT: u8 = 2;
    pub const WHERE: u8 = 4;
}

/// What is said about the size of a type.
mod size {
    pub const SIZED: u8 = 1;
    pub const MAYBE: u8 = 2;
    pub const OTHER: u8 = 4;
}

/// Lifetimes and arguments of what is being built. Both are stacks.
#[derive(Default)]
struct Scratch {
    regions: Vec<Region>,
    args: Vec<Term>,
    /// Which of the lifetimes belong to each argument.
    ranges: Vec<(u32, u32)>,
}

impl Scratch {
    fn clear(&mut self) {
        self.regions.clear();
        self.args.clear();
        self.ranges.clear();
    }

    fn at(&self) -> u32 {
        self.regions.len() as u32
    }

    /// The newest argument, with the lifetimes from `start` on.
    fn push(&mut self, arg: Term, start: u32) {
        self.args.push(arg);
        self.ranges.push((start, self.at()));
    }

    fn truncate(&mut self, base: usize) {
        self.args.truncate(base);
        self.ranges.truncate(base);
    }

    fn part(&self, term: Term, start: u32) -> Part {
        Part { term, start, end: self.at() }
    }

    fn copy(&mut self, part: Range<usize>) {
        self.regions.extend_from_within(part);
    }

    /// Takes out arguments with their lifetimes from under those that were made of them.
    fn settle(&mut self, args: Range<usize>, start: u32, end: u32) {
        self.args.drain(args.clone());
        self.ranges.drain(args.clone());
        self.regions.drain(start as usize..end as usize);
        for range in &mut self.ranges[args.start..] {
            range.0 -= end - start;
            range.1 -= end - start;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Asked {
    Whole,
    Params,
    Supers,
    Header,
    Clauses,
    Function,
    Fields,
    Bounds,
    Named(Name),
}

/// Collects the outlines of the items of a crate. Each worker has its own.
pub struct Collector<'w, 's, A> {
    written: &'w Written,
    outline: &'w Outline<A>,
    pub types: Types<'s>,
    /// The number of each parameter among those of its item, or [`LATE`].
    numbers: Vec<u32>,
    /// How many parameters an item has, with those of the item around it.
    counts: Vec<u32>,
    seen: Vec<u8>,
    /// Whether the output of the last function seen has a hidden type in it. That can mention lifetimes too.
    is_hidden: bool,
    now: Scratch,
    spare: Vec<Scratch>,
    /// Who is waiting for an answer.
    open: Vec<(Asked, Def)>,
    /// The lifetimes of each `for<'a>` around the current bound.
    binders: Vec<Many<Declared>>,
    /// How many function pointers and `dyn` types are around the current type.
    depth: u16,
    /// The same with the one that declares a lifetime, or [`OUTSIDE`].
    depths: Vec<u16>,
    /// The item whose names are in scope.
    item: ItemId,
    /// Stands for the `Self` of a `dyn` type.
    dummy: Term,
    /// How many holes the types of this body have so far.
    holes: u32,
}

enum Step {
    Param(u32),
    Region,
}

/// The lifetime of a `dyn` type without one among the arguments of something.
#[derive(Clone, Copy)]
enum Objects {
    /// The bounds of each parameter say it.
    OfParams,
    /// The same one for all, or nobody can say it.
    All(Option<Region>),
}

/// Where a step is.
#[derive(Clone, Copy, Default)]
struct Inside {
    /// Of an associated type.
    alias: bool,
    /// Of how many function pointers and `dyn` types.
    binders: u16,
}

/// Visits parameters and the places of lifetimes in order.
fn walk(types: &Types<'_>, term: Term, inside: Inside, visit: &mut impl FnMut(Step, Inside)) {
    let view = types.view(term);
    match Kind::of(&view) {
        Kind::Param => visit(Step::Param(view.data()), inside),
        Kind::Erased => visit(Step::Region, inside),
        kind => {
            if kind == Kind::Ref {
                visit(Step::Region, inside);
            }
            let binders = inside.binders + u16::from(matches!(kind, Kind::FnPtr | Kind::Dyn));
            let deeper = Inside { alias: inside.alias || kind == Kind::Alias, binders };
            for arg in view.args() {
                walk(types, arg, deeper, visit);
            }
            if kind == Kind::Dyn {
                visit(Step::Region, Inside { binders, ..inside });
            }
        }
    }
}

impl<'w, 's, A: Abroad> Collector<'w, 's, A> {
    pub fn new(written: &'w Written, outline: &'w Outline<A>, terms: Interner<'s>) -> Self {
        let mut types = Types::new(terms);
        let dummy = types.leaf(Kind::Hole, u32::MAX);
        Collector {
            written,
            outline,
            types,
            numbers: vec![LATE; written.params.len()],
            counts: vec![NOT_YET; written.items.len()],
            seen: vec![0; written.params.len()],
            is_hidden: false,
            now: Scratch::default(),
            spare: Vec::new(),
            open: Vec::new(),
            binders: Vec::new(),
            depth: 0,
            depths: vec![OUTSIDE; written.params.len()],
            item: ItemId(0),
            dummy,
            holes: 0,
        }
    }

    // Bodies. What is written there is in a [`Written`] of its own.

    /// From now on, types are in the body of this item, which is given back.
    pub fn enter(&mut self, item: ItemId) -> Collects<Def> {
        (self.item, self.holes) = (item, 0);
        self.now.clear();
        self.number(item).map(|_| self.written.item(item).def)
    }

    /// Each one has its own number, because a type alias may use its parameter in several places.
    pub fn hole(&mut self) -> Term {
        self.holes += 1;
        self.types.leaf(Kind::Hole, self.holes - 1)
    }

    /// A type in a body.
    pub fn type_in(&mut self, body: &Written, ty: TyId) -> Collects<Term> {
        let ty = self.ty(body, ty, Some(Region::Static));
        self.now.clear();
        ty
    }

    /// The arguments of an item that a body names. For one in a trait, the trait comes first, with its `Self` unless that is
    /// to be inferred.
    pub fn args_in(
        &mut self,
        body: &Written,
        of_trait: Option<(Option<TyId>, Def, Args)>,
        item: Def,
        args: Args,
    ) -> Collects<Vec<Term>> {
        self.now.clear();
        if let Some((of, of_trait, trait_args)) = of_trait {
            let of = match of {
                Some(of) => self.ty(body, of, Some(Region::Static))?,
                None => self.hole(),
            };
            self.now.push(of, 0);
            self.own_args(body, of_trait, trait_args, 0)?;
        }
        self.own_args(body, item, args, 0)?;
        let found = self.now.args.clone();
        self.now.clear();
        Ok(found)
    }

    /// Arguments for an item that nobody knows yet.
    pub fn args_alone(&mut self, body: &Written, args: Args) -> Collects<Vec<Term>> {
        let all = body.args[args.list].iter().map(|arg| match *arg {
            Arg::Lifetime(_) => Err("a lifetime as an argument"),
            Arg::Type(ty) => self.type_in(body, ty),
            Arg::Const(value) => self.constant(value),
            Arg::Hole => Ok(self.hole()),
        });
        all.collect()
    }

    pub fn constant_in(&mut self, value: Const) -> Collects<Term> {
        self.constant(value)
    }

    /// The type of a constant that is a parameter.
    pub fn type_of_param(&mut self, param: ParamId) -> Collects<Term> {
        let written = self.written;
        let ty = self.ty(written, written.params[param.0].ty.ok_or("a constant without a type")?, None);
        self.now.clear();
        ty
    }

    /// Everything about the outline of an item. If it fails, some of its facts may still be there.
    pub fn collect(&mut self, id: ItemId) -> Collects<()> {
        let item = *self.written.item(id);
        self.generics(id)?;
        self.clauses(id)?;
        for param in &self.written.params[item.params] {
            if param.default.is_some() {
                self.whole(param.def)?;
            }
        }
        match item.kind {
            ItemKind::Function { .. } => self.function(id).map(|_| ()),
            ItemKind::Adt { .. } => self.fields(id).map(|_| ()),
            ItemKind::Trait { .. } => self.supers(item.def).map(|_| ()),
            ItemKind::Impl { .. } => {
                self.whole(item.def)?;
                self.header(item.def).map(|_| ())
            }
            ItemKind::Const { .. } | ItemKind::Static { .. } | ItemKind::Alias(_) => self.whole(item.def).map(|_| ()),
            ItemKind::AssocType { default, .. } => {
                if default.is_some() {
                    self.whole(item.def)?;
                }
                self.bounds_of(id).map(|_| ())
            }
        }
    }

    /// Runs `act` for one item with empty stacks.
    fn apart<T>(
        &mut self,
        asked: Asked,
        def: Def,
        item: ItemId,
        act: impl FnOnce(&mut Self) -> Collects<T>,
    ) -> Collects<T> {
        if self.open.contains(&(asked, def)) {
            return Err("it needs itself");
        }
        self.open.push((asked, def));
        let outer_item = std::mem::replace(&mut self.item, item);
        let binders = self.binders.len();
        let depth = std::mem::take(&mut self.depth);
        let inner = self.spare.pop().unwrap_or_default();
        let outer = std::mem::replace(&mut self.now, inner);
        let result = act(self);
        let mut inner = std::mem::replace(&mut self.now, outer);
        inner.clear();
        self.spare.push(inner);
        self.item = outer_item;
        self.binders.truncate(binders);
        self.depth = depth;
        self.open.pop();
        result
    }

    fn whole(&mut self, def: Def) -> Collects<&'w Whole> {
        let outline = self.outline;
        if let Some(known) = outline.wholes.peek(def.0) {
            return Ok(known);
        }
        let Some(place) = self.written.find(def) else {
            return Ok(outline.wholes.get(def.0, || outline.abroad.whole(def)));
        };
        let (Place::Item(id) | Place::Param(id, _)) = place;
        let whole = self.apart(Asked::Whole, def, id, |this| {
            this.number(id)?;
            let written = this.written;
            let ty = match (place, written.item(id).kind) {
                (Place::Param(_, param), _) => match written.params[param.0].default {
                    Some(Arg::Type(ty)) => ty,
                    Some(Arg::Const(value)) => {
                        let term = this.constant(value)?;
                        return Ok(Whole { term, regions: Vec::new() });
                    }
                    _ => return Err("a parameter without a default"),
                },
                (_, ItemKind::Const { ty, .. } | ItemKind::Static { ty, .. }) => ty,
                (_, ItemKind::Alias(ty) | ItemKind::Impl { ty, .. }) => ty,
                (_, ItemKind::AssocType { default: Some(ty), .. }) => ty,
                (_, ItemKind::Adt { .. }) => {
                    this.identity(id)?;
                    let term = this.types.make(Kind::Adt, def.0, &this.now.args);
                    return Ok(Whole { term, regions: this.now.regions.clone() });
                }
                _ => return Err("an item that is not a type"),
            };
            let term = this.ty(written, ty, Some(Region::Static))?;
            Ok(Whole { term, regions: this.now.regions.clone() })
        })?;
        Ok(outline.wholes.get(def.0, || whole))
    }

    fn header(&mut self, def: Def) -> Collects<Option<&'w Whole>> {
        let outline = self.outline;
        if let Some(known) = outline.headers.peek(def.0) {
            return Ok(known.as_ref());
        }
        let Some(Place::Item(id)) = self.written.find(def) else { return Err("an `impl` of another crate") };
        let ItemKind::Impl { of_trait, .. } = self.written.item(id).kind else { return Err("`Self` of another item") };
        let header = match of_trait {
            None => None,
            Some((of, args)) => Some(self.apart(Asked::Header, def, id, |this| {
                this.number(id)?;
                let itself = this.whole(def)?;
                this.now.regions.extend_from_slice(&itself.regions);
                this.now.push(itself.term, 0);
                this.own_args(this.written, of, args, 0)?;
                let term = this.types.make(Kind::Trait, of.0, &this.now.args);
                Ok(Whole { term, regions: this.now.regions.clone() })
            })?),
        };
        Ok(outline.headers.get(def.0, || header).as_ref())
    }

    fn params(&mut self, def: Def) -> Collects<&'w [Param]> {
        let outline = self.outline;
        if let Some(known) = outline.params.peek(def.0) {
            return Ok(known);
        }
        let Some(place) = self.written.find(def) else {
            return Ok(outline.params.get(def.0, || outline.abroad.params(def)));
        };
        let Place::Item(id) = place else { return Err("arguments for a parameter") };
        let params = self.apart(Asked::Params, def, id, |this| Ok(this.local_params(id)))?;
        Ok(outline.params.get(def.0, || params))
    }

    fn local_params(&self, id: ItemId) -> Vec<Param> {
        let written = self.written;
        let item = written.item(id);
        let own = item.params.places();
        // Lifetimes are written in front of everything else, so this is the place of an argument.
        let place = |lifetime: ParamId| {
            let mut args = own.clone().filter(|&one| written.params[one].def != item.def);
            args.position(|one| one == lifetime.0)
        };
        let object = |param: u32| {
            let mut found: Option<Lifetime> = None;
            let supers = match item.kind {
                ItemKind::Trait { supers, .. } if written.params[param].def == item.def => supers,
                _ => Many::NONE,
            };
            let wheres =
                written.wheres[item.wheres].iter().filter(|one| one.binds.is_empty() && self.is_about(one.of, param));
            for bounds in [supers].into_iter().chain(wheres.map(|one| one.bounds)) {
                for bound in &written.bounds[bounds] {
                    match (bound, found) {
                        (&Bound::Outlives(one), None) => found = Some(one),
                        (&Bound::Outlives(one), Some(known)) if one != known => return ObjectDefault::Ambiguous,
                        _ => {}
                    }
                }
            }
            match found {
                None | Some(Lifetime::Static) => ObjectDefault::Static,
                Some(Lifetime::Param(one)) => {
                    place(one).map_or(ObjectDefault::Ambiguous, |place| ObjectDefault::Arg(place as u32))
                }
                Some(Lifetime::Default) => ObjectDefault::Ambiguous,
            }
        };
        let all = own.clone().map(|place| {
            let param = &written.params[place];
            let object = if param.kind == ParamKind::Type { object(place) } else { ObjectDefault::Static };
            Param {
                def: param.def,
                kind: param.kind,
                has_default: param.default.is_some(),
                is_impl: param.is_impl,
                object,
            }
        });
        all.collect()
    }

    fn is_about(&self, of: Bounded, param: u32) -> bool {
        matches!(of, Bounded::Type(ty) if matches!(self.written.ty(ty), Ty::Param(one) if one.0 == param))
    }

    /// Gives numbers to the parameters of an item, and tells how many it has with those of the item around it.
    fn number(&mut self, id: ItemId) -> Collects<u32> {
        let known = self.counts[id.0 as usize];
        if known != NOT_YET {
            return Ok(known);
        }
        let written = self.written;
        let item = written.item(id);
        let mut next = match item.parent {
            Some(parent) => self.number(parent)?,
            None => 0,
        };
        let kind = |place: u32| written.params[place].kind;
        let is_self = |place: u32| written.params[place].def == item.def;
        let places = item.params.places();
        let function = if let ItemKind::Function { types, .. } = item.kind { Some(types) } else { None };
        if let Some(all) = function
            && places.clone().any(|place| kind(place) == ParamKind::Region)
        {
            self.see_function(&written.lists[all], id)?;
        }
        let mut give = |place: u32| {
            self.numbers[place as usize] = next;
            next += 1;
        };
        places.clone().filter(|&place| is_self(place)).for_each(&mut give);
        for place in places.clone().filter(|&place| kind(place) == ParamKind::Region) {
            let seen = self.seen[place as usize];
            if function.is_some() && seen == 0 && self.is_hidden {
                return Err("a hidden type that decides about a lifetime");
            }
            let is_late = seen & seen::WHERE == 0 && (seen & seen::INPUT != 0 || seen & seen::OUTPUT == 0);
            if function.is_none() || !is_late {
                give(place);
            }
        }
        places.filter(|&place| kind(place) != ParamKind::Region && !is_self(place)).for_each(&mut give);
        self.counts[id.0 as usize] = next;
        Ok(next)
    }

    /// Notes where a function mentions lifetimes. That decides which of them a caller cannot give.
    fn see_function(&mut self, signature: &[TyId], id: ItemId) -> Collects<()> {
        let written = self.written;
        let (&output, inputs) = signature.split_last().ok_or("a function without an output")?;
        for &input in inputs {
            self.see(input, seen::INPUT)?;
        }
        self.is_hidden = false;
        self.see(output, seen::OUTPUT)?;
        let item = written.item(id);
        for one in &written.wheres[item.wheres] {
            match one.of {
                Bounded::Type(ty) => self.see(ty, seen::WHERE)?,
                Bounded::Lifetime(one) => self.see_lifetime(one, seen::WHERE),
            }
            self.see_bounds(one.bounds, seen::WHERE)?;
        }
        Ok(())
    }

    fn see_lifetime(&mut self, one: Lifetime, place: u8) {
        if let Lifetime::Param(param) = one {
            self.seen[param.0 as usize] |= place;
        }
    }

    fn see(&mut self, id: TyId, place: u8) -> Collects<()> {
        let written = self.written;
        match written.ty(id) {
            Ty::Leaf(_) | Ty::Param(_) | Ty::SelfType(_) | Ty::Hole => {}
            Ty::Other(_) => self.is_hidden |= place == seen::OUTPUT,
            // An input that mentions a lifetime only there does not decide it.
            Ty::Projection { .. } | Ty::Shorthand { .. } if place == seen::INPUT => {}
            Ty::Projection { of, trait_args, args, .. } => {
                self.see(of, place)?;
                self.see_args(trait_args, place)?;
                self.see_args(args, place)?;
            }
            Ty::Shorthand { of, args, .. } => {
                self.see(of, place)?;
                self.see_args(args, place)?;
            }
            Ty::Alias(def, args) if place == seen::INPUT => {
                if !args.list.is_empty() {
                    let decided = self.decided(def)?;
                    for (&arg, _) in written.args[args.list].iter().zip(decided).filter(|&(_, decided)| decided) {
                        self.see_arg(arg, place)?;
                    }
                }
            }
            Ty::Adt(_, args) | Ty::Alias(_, args) => self.see_args(args, place)?,
            Ty::Ref(lifetime, to, _) => {
                self.see_lifetime(lifetime, place);
                self.see(to, place)?;
            }
            Ty::Ptr(of, _) | Ty::Slice(of) | Ty::Array(of, _) => self.see(of, place)?,
            Ty::Tuple(all) | Ty::FnPtr(all, ..) => {
                for &one in &written.lists[all] {
                    self.see(one, place)?;
                }
            }
            Ty::Dyn(bounds, lifetime) => {
                self.see_bounds(bounds, place)?;
                self.see_lifetime(lifetime, place);
            }
        }
        Ok(())
    }

    fn see_arg(&mut self, arg: Arg, place: u8) -> Collects<()> {
        match arg {
            Arg::Lifetime(one) => self.see_lifetime(one, place),
            Arg::Type(ty) => self.see(ty, place)?,
            Arg::Const(_) | Arg::Hole => {}
        }
        Ok(())
    }

    fn see_args(&mut self, args: Args, place: u8) -> Collects<()> {
        let written = self.written;
        for &arg in &written.args[args.list] {
            self.see_arg(arg, place)?;
        }
        for one in &written.constraints[args.constraints] {
            self.see_args(one.args, place)?;
            match one.says {
                Says::Is(ty) => self.see(ty, place)?,
                Says::Has(bounds) => self.see_bounds(bounds, place)?,
                Says::Other(_) => {}
            }
        }
        Ok(())
    }

    fn see_bounds(&mut self, bounds: Many<Bound>, place: u8) -> Collects<()> {
        let written = self.written;
        for &bound in &written.bounds[bounds] {
            match bound {
                Bound::Trait(_, args, _) => self.see_args(args, place)?,
                Bound::Outlives(one) => self.see_lifetime(one, place),
                Bound::Maybe(_) | Bound::Other(_) => {}
            }
        }
        Ok(())
    }

    /// For each argument of an alias, whether what the alias stands for has it outside of associated types.
    fn decided(&mut self, alias: Def) -> Collects<Vec<bool>> {
        let whole = self.whole(alias)?;
        let mut decided = vec![false; self.params(alias)?.len()];
        let mut regions = whole.regions.iter();
        walk(&self.types, whole.term, Inside::default(), &mut |step, inside| {
            let number = match step {
                Step::Param(number) => Some(number),
                Step::Region => match regions.next() {
                    Some(&Region::Param(number)) => Some(number),
                    _ => None,
                },
            };
            if let Some(number) = number.filter(|_| !inside.alias) {
                decided[number as usize] = true;
            }
        });
        Ok(decided)
    }

    fn generics(&mut self, id: ItemId) -> Collects<&'w Generics> {
        let outline = self.outline;
        let item = self.written.item(id);
        if let Some(known) = outline.generics.peek(item.def.0) {
            return Ok(known);
        }
        let count = self.number(id)?;
        let mut params = match item.parent {
            Some(parent) => self.generics(parent)?.params.clone(),
            None => Vec::new(),
        };
        let outer = params.len();
        params.resize(count as usize, ParamKind::Region);
        for place in item.params.places() {
            let number = self.numbers[place as usize];
            if number != LATE {
                params[number as usize] = self.written.params[place].kind;
            }
        }
        let parent = item.parent.map(|parent| self.written.item(parent).def);
        Ok(outline.generics.get(item.def.0, || Generics { parent, outer, params }))
    }

    /// The parameters of an item as arguments for itself.
    fn identity(&mut self, id: ItemId) -> Collects<()> {
        let generics = self.generics(id)?;
        for (&kind, number) in generics.params.iter().zip(0..) {
            let start = self.now.at();
            let arg = if kind == ParamKind::Region {
                self.now.regions.push(Region::Param(number));
                self.types.common.erased
            } else {
                self.types.leaf(Kind::Param, number)
            };
            self.now.push(arg, start);
        }
        Ok(())
    }

    fn param(&mut self, param: ParamId) -> Collects<Term> {
        match self.numbers[param.0 as usize] {
            LATE => Err("a type parameter of a binder"),
            number => Ok(self.types.leaf(Kind::Param, number)),
        }
    }

    fn region(&self, lifetime: Lifetime, default: Option<Region>) -> Collects<Region> {
        match lifetime {
            Lifetime::Static => Ok(Region::Static),
            Lifetime::Param(param) => Ok(match self.numbers[param.0 as usize] {
                LATE => {
                    let depth = self.depths[param.0 as usize];
                    let up = if depth == OUTSIDE { OUTSIDE } else { self.depth - depth };
                    Region::Bound(self.written.params[param.0].def, up)
                }
                number => Region::Param(number),
            }),
            Lifetime::Default => default.ok_or("a trait object without a lifetime"),
        }
    }

    /// Goes into a function pointer or a `dyn` type.
    fn deeper(&mut self) -> Collects<()> {
        self.depth += 1;
        if self.depth < OUTSIDE / 2 { Ok(()) } else { Err("a type that is too deep") }
    }

    /// The type that was just entered declares these lifetimes.
    fn declare(&mut self, binds: Many<Declared>) {
        for place in binds.places() {
            self.depths[place as usize] = self.depth;
        }
    }

    fn constant(&mut self, value: Const) -> Collects<Term> {
        match value {
            Const::Param(param) => self.param(param),
            Const::Value(term) => Ok(term),
            Const::Hole => Ok(self.hole()),
            Const::Other(why) => Err(why),
        }
    }

    /// Makes a type and adds its lifetimes. It is in `text`, with everything in it. `object` is that of a `dyn` type without
    /// one.
    fn ty(&mut self, text: &Written, id: TyId, object: Option<Region>) -> Collects<Term> {
        let base = self.now.args.len();
        let term = match text.ty(id) {
            Ty::Leaf(term) => return Ok(term),
            Ty::Hole => return Ok(self.hole()),
            Ty::Param(param) => return self.param(param),
            Ty::SelfType(of) => {
                let whole = self.whole(of)?;
                self.now.regions.extend_from_slice(&whole.regions);
                return Ok(whole.term);
            }
            Ty::Ref(lifetime, to, mutable) => {
                let region = self.region(lifetime, None)?;
                self.now.regions.push(region);
                let to = self.ty(text, to, Some(region))?;
                return Ok(self.types.reference(to, mutable));
            }
            Ty::Ptr(to, mutable) => {
                let to = self.ty(text, to, object)?;
                return Ok(self.types.pointer(to, mutable));
            }
            Ty::Slice(of) => {
                let of = self.ty(text, of, object)?;
                return Ok(self.types.slice(of));
            }
            Ty::Array(of, count) => {
                let of = self.ty(text, of, object)?;
                let count = self.constant(count)?;
                return Ok(self.types.make(Kind::Array, 0, &[of, count]));
            }
            Ty::Tuple(all) => {
                self.all(text, all, object)?;
                self.types.make(Kind::Tuple, 0, &self.now.args[base..])
            }
            Ty::FnPtr(all, sort, binds) => {
                self.deeper()?;
                self.declare(binds);
                self.all(text, all, object.map(|one| one.moved(0, 1)))?;
                self.depth -= 1;
                let output = self.now.args.len() - 1;
                let (start, end) = self.now.ranges[output];
                self.decided_by(base..output, start..end, &[binds])?;
                self.types.make(Kind::FnPtr, sort, &self.now.args[base..])
            }
            Ty::Adt(def, args) => {
                self.own_args(text, def, args, base)?;
                self.types.make(Kind::Adt, def.0, &self.now.args[base..])
            }
            Ty::Alias(def, args) => {
                let start = self.now.at();
                self.own_args(text, def, args, base)?;
                let whole = self.whole(def)?;
                let end = self.now.at();
                let term = self.put(whole.term, &whole.regions, base);
                self.now.regions.drain(start as usize..end as usize);
                term
            }
            Ty::Projection { of, of_trait, trait_args, item, args } => {
                let default = self.params(of_trait)?.first().ok_or("a trait without `Self`")?.object;
                let object = self.object(text, default, trait_args)?;
                let start = self.now.at();
                let of = self.ty(text, of, object)?;
                self.now.push(of, start);
                self.own_args(text, of_trait, trait_args, base)?;
                self.own_args(text, item, args, base)?;
                self.types.make(Kind::Alias, item.0, &self.now.args[base..])
            }
            Ty::Shorthand { of, item, args } => {
                let item = self.named(text.ty(of), item)?;
                self.args_with(text, item, args, base, Objects::All(None))?;
                self.types.make(Kind::Alias, item.0, &self.now.args[base..])
            }
            Ty::Dyn(bounds, lifetime) => self.dynamic(text, bounds, lifetime, object)?,
            Ty::Other(why) => return Err(why),
        };
        self.now.truncate(base);
        Ok(term)
    }

    fn all(&mut self, text: &Written, list: Many<TyId>, object: Option<Region>) -> Collects<()> {
        for &one in &text.lists[list] {
            let start = self.now.at();
            let ty = self.ty(text, one, object)?;
            self.now.push(ty, start);
        }
        Ok(())
    }

    fn object(&self, text: &Written, default: ObjectDefault, args: Args) -> Collects<Option<Region>> {
        match default {
            ObjectDefault::Static => Ok(Some(Region::Static)),
            ObjectDefault::Arg(place) => match text.args[args.list].get(place as usize) {
                Some(&Arg::Lifetime(one)) => self.region(one, None).map(Some),
                _ => Ok(None),
            },
            ObjectDefault::Ambiguous => Ok(None),
        }
    }

    /// Adds the arguments for the parameters that `of` itself declares. Those of the item around it are there from `base` on,
    /// and so is the `Self` of a trait.
    fn own_args(&mut self, text: &Written, of: Def, args: Args, base: usize) -> Collects<()> {
        self.args_with(text, of, args, base, Objects::OfParams)
    }

    fn args_with(&mut self, text: &Written, of: Def, args: Args, base: usize, objects: Objects) -> Collects<()> {
        let params = self.params(of)?;
        let mut list = text.args[args.list].iter();
        for param in params.iter().filter(|param| param.def != of) {
            let start = self.now.at();
            if text.is_body && param.kind == ParamKind::Region {
                // Some of a function are found out only when it is called, and are no arguments of it.
                if !self.is_late(of, param.def)? {
                    self.now.regions.push(Region::Static);
                    self.now.push(self.types.common.erased, start);
                }
                continue;
            }
            let given = if param.is_impl { None } else { list.next() };
            let arg = match (param.kind, given) {
                (_, Some(Arg::Hole)) => self.hole(),
                (_, None) if args.is_open || param.is_impl && text.is_body => self.hole(),
                (ParamKind::Region, Some(&Arg::Lifetime(one))) => {
                    let region = self.region(one, None)?;
                    self.now.regions.push(region);
                    self.types.common.erased
                }
                (ParamKind::Region, _) => return Err("a lifetime is missing"),
                (ParamKind::Type, Some(&Arg::Type(ty))) => {
                    let object = match objects {
                        Objects::OfParams => self.object(text, param.object, args)?,
                        Objects::All(object) => object,
                    };
                    self.ty(text, ty, object)?
                }
                (ParamKind::Const, Some(&Arg::Const(value))) => self.constant(value)?,
                (_, None) if param.has_default => {
                    let whole = self.whole(param.def)?;
                    self.put(whole.term, &whole.regions, base)
                }
                (_, None) => return Err("an argument is missing"),
                (_, Some(_)) => return Err("an argument of another kind"),
            };
            self.now.push(arg, start);
        }
        if list.next().is_some() { Err("too many arguments") } else { Ok(()) }
    }

    /// Whether a lifetime of a function of this crate has no number.
    fn is_late(&mut self, of: Def, param: Def) -> Collects<bool> {
        let Some(Place::Item(of)) = self.written.find(of) else { return Ok(false) };
        self.number(of)?;
        let Some(Place::Param(_, param)) = self.written.find(param) else { return Ok(false) };
        Ok(self.numbers[param.0 as usize] == LATE)
    }

    /// Checks what `output` says with lifetimes of `for<'a>`: the arguments `inputs` have to say each of them outside of
    /// associated types.
    fn decided_by(&self, inputs: Range<usize>, output: Range<u32>, binders: &[Many<Declared>]) -> Collects<()> {
        let output = &self.now.regions[output.start as usize..output.end as usize];
        for param in binders.iter().flat_map(|&binder| &self.written.params[binder]) {
            let is_it = |one: &Region| matches!(one, Region::Bound(def, _) if *def == param.def);
            if output.iter().any(is_it) && !inputs.clone().any(|input| self.decides(input, is_it)) {
                return Err("a lifetime of `for<..>` that no input decides");
            }
        }
        Ok(())
    }

    fn decides(&self, input: usize, is_it: impl Fn(&Region) -> bool) -> bool {
        let (start, end) = self.now.ranges[input];
        let mut regions = self.now.regions[start as usize..end as usize].iter();
        let mut decides = false;
        walk(&self.types, self.now.args[input], Inside::default(), &mut |step, inside| {
            if let Step::Region = step {
                decides |= regions.next().is_some_and(&is_it) && !inside.alias;
            }
        });
        decides
    }

    /// Puts the arguments from `base` on in the place of the parameters, and adds the lifetimes of the result.
    fn put(&mut self, term: Term, source: &[Region], base: usize) -> Term {
        let Scratch { regions, args, ranges } = &mut self.now;
        let (args, ranges) = (&args[base..], &ranges[base..]);
        let types = &self.types;
        if !source.is_empty() || ranges.iter().any(|&(start, end)| start != end) {
            let mut source = source.iter();
            walk(types, term, Inside::default(), &mut |step, Inside { binders, .. }| match step {
                Step::Param(number) => {
                    let (start, end) = ranges[number as usize];
                    let new = regions.len();
                    regions.extend_from_within(start as usize..end as usize);
                    if binders > 0 && start != end {
                        let mut new = regions[new..].iter_mut();
                        walk(types, args[number as usize], Inside::default(), &mut |step, within| {
                            if let Step::Region = step {
                                let region = new.next().expect("a lifetime for each place");
                                *region = region.moved(within.binders, binders);
                            }
                        });
                    }
                }
                Step::Region => {
                    let region = match *source.next().expect("a lifetime for each place") {
                        own @ Region::Param(_) => exchange(own, regions, ranges).moved(0, binders),
                        other => other,
                    };
                    regions.push(region);
                }
            });
        }
        self.types.instantiate(term, args)
    }

    /// Adds the arguments of a term, whose lifetimes are there from `at` on.
    fn spread(&mut self, term: Term, mut at: u32) {
        for arg in self.types.args(term) {
            let mut end = at;
            walk(&self.types, arg, Inside::default(), &mut |step, _| end += u32::from(matches!(step, Step::Region)));
            self.now.args.push(arg);
            self.now.ranges.push((at, end));
            at = end;
        }
    }

    fn supers(&mut self, def: Def) -> Collects<&'w Supers> {
        let outline = self.outline;
        if let Some(known) = outline.supers.peek(def.0) {
            return Ok(known);
        }
        let Some(place) = self.written.find(def) else {
            return Ok(outline.supers.get(def.0, || outline.abroad.supers(def)));
        };
        let Place::Item(id) = place else { return Err("a trait that is a parameter") };
        let supers = self.apart(Asked::Supers, def, id, |this| this.local_supers(id))?;
        Ok(outline.supers.get(def.0, || supers))
    }

    fn local_supers(&mut self, id: ItemId) -> Collects<Supers> {
        let written = self.written;
        let item = written.item(id);
        let ItemKind::Trait { supers, members, is_auto, is_unsafe } = item.kind else {
            return Err("a trait of another sort");
        };
        self.number(id)?;
        let mut direct = Vec::new();
        self.of_trait(id, supers, is_auto, &mut direct)?;
        for one in &written.wheres[item.wheres] {
            if item.params.places().next().is_some_and(|itself| self.is_about(one.of, itself)) {
                let itself = self.itself();
                let front = direct.len();
                self.binders.push(one.binds);
                self.bounds(itself, one.bounds, &mut direct, front)?;
                self.binders.pop();
            }
        }
        let mut list: Vec<Fact> = Vec::new();
        for fact in direct {
            self.add_new(&mut list, fact);
            let Fact::Trait(part) = fact else { continue };
            // Those of the supertrait are complete.
            let more = self.supers(self.types.def(part.term))?;
            if more.clauses.list.is_empty() {
                continue;
            }
            self.spread(part.term, part.start);
            for &fact in &more.clauses.list {
                let fact = self.put_fact(fact, &more.clauses);
                self.add_new(&mut list, fact);
            }
            self.now.truncate(0);
        }
        let itself = self.itself().term;
        let outlives = list.iter().filter_map(|fact| match *fact {
            Fact::Outlives(part, region) if part.term == itself => Some(region),
            _ => None,
        });
        Ok(Supers {
            members: written.members[members].to_vec(),
            outlives: outlives.collect(),
            clauses: Clauses::new(list, self.now.regions.clone()),
            is_auto,
            is_unsafe,
            fits_dyn: None,
        })
    }

    /// The `Self` of a trait.
    fn itself(&mut self) -> Part {
        Part { term: self.types.leaf(Kind::Param, 0), start: 0, end: 0 }
    }

    /// What the bounds behind the name of a trait say, and what is implied without them.
    fn of_trait(&mut self, id: ItemId, supers: Many<Bound>, is_auto: bool, out: &mut Vec<Fact>) -> Collects<()> {
        let itself = self.itself();
        self.bounds(itself, supers, out, 0)?;
        if !is_auto && self.written.item(id).def != self.outline.sizes.pointee_sized {
            let sizes = self.sizes(supers);
            self.implied(itself, sizes, self.outline.sizes.meta_sized, out, 0);
        }
        Ok(())
    }

    fn same(&self, one: Part, other: Part) -> bool {
        one.term == other.term && self.now.regions[one.range()] == self.now.regions[other.range()]
    }

    fn add_new(&self, list: &mut Vec<Fact>, fact: Fact) {
        let is_known = list.iter().any(|&known| match (known, fact) {
            (Fact::Trait(one), Fact::Trait(other)) => self.same(one, other),
            (Fact::Projection(one, to), Fact::Projection(other, same)) => self.same(one, other) && self.same(to, same),
            (Fact::Outlives(one, region), Fact::Outlives(other, same)) => region == same && self.same(one, other),
            (Fact::Longer(..), Fact::Longer(..)) => false,
            _ => false,
        });
        if !is_known {
            list.push(fact);
        }
    }

    /// A fact about an item, for the arguments at the bottom of the stack.
    fn put_fact(&mut self, fact: Fact, source: &Clauses) -> Fact {
        let mut part = |part: Part| {
            let start = self.now.at();
            let term = self.put(part.term, source.regions(part), 0);
            self.now.part(term, start)
        };
        match fact {
            Fact::Trait(of) => Fact::Trait(part(of)),
            Fact::Projection(of, to) => Fact::Projection(part(of), part(to)),
            Fact::Outlives(of, region) => {
                let of = part(of);
                Fact::Outlives(of, exchange(region, &self.now.regions, &self.now.ranges))
            }
            Fact::Longer(one, other) => {
                let [one, other] = [one, other].map(|one| exchange(one, &self.now.regions, &self.now.ranges));
                Fact::Longer(one, other)
            }
            Fact::WellFormed(of) => Fact::WellFormed(part(of)),
            Fact::ConstType(..) => fact,
        }
    }

    /// What bounds say about sizes.
    fn sizes(&self, bounds: Many<Bound>) -> u8 {
        let Sizes { sized, meta_sized, pointee_sized } = self.outline.sizes;
        self.written.bounds[bounds].iter().fold(0, |found, bound| {
            found
                | match *bound {
                    Bound::Trait(def, ..) if def == sized => size::SIZED,
                    Bound::Maybe(def) if def == sized => size::MAYBE,
                    Bound::Trait(def, ..) | Bound::Maybe(def) if def == meta_sized || def == pointee_sized => {
                        size::OTHER
                    }
                    _ => 0,
                }
        })
    }

    /// Adds the bound that nobody has to write. `usual` is the one if nothing is said.
    fn implied(&mut self, of: Part, sizes: u8, usual: Def, out: &mut Vec<Fact>, front: usize) {
        let def = match sizes {
            0 => usual,
            size::MAYBE => self.outline.sizes.meta_sized,
            _ => return,
        };
        let term = self.types.make(Kind::Trait, def.0, &[of.term]);
        out.insert(front, Fact::Trait(Part { term, ..of }));
    }

    /// `front` is the place for `Sized`, which comes before the other bounds of the same type.
    fn bounds(&mut self, of: Part, bounds: Many<Bound>, out: &mut Vec<Fact>, front: usize) -> Collects<()> {
        let written = self.written;
        for &bound in &written.bounds[bounds] {
            let (def, args, binds) = match bound {
                Bound::Maybe(_) => continue,
                Bound::Outlives(one) => {
                    out.push(Fact::Outlives(of, self.region(one, None)?));
                    continue;
                }
                Bound::Trait(def, args, binds) => (def, args, binds),
                Bound::Other(why) => return Err(why),
            };
            if def == self.outline.sizes.pointee_sized {
                continue;
            }
            let base = self.now.args.len();
            let start = self.now.at();
            self.now.copy(of.range());
            self.now.push(of.term, start);
            self.own_args(self.written, def, args, base)?;
            let term = self.types.make(Kind::Trait, def.0, &self.now.args[base..]);
            let fact = Fact::Trait(self.now.part(term, start));
            if def == self.outline.sizes.sized {
                out.insert(front, fact);
            } else {
                out.push(fact);
            }
            self.binders.push(binds);
            for constraint in &written.constraints[args.constraints] {
                self.constraint(constraint, def, args, base, out, front)?;
            }
            self.binders.pop();
            self.now.truncate(base);
        }
        Ok(())
    }

    /// The arguments of the trait are there from `base` on.
    fn constraint(
        &mut self,
        constraint: &Constraint,
        of: Def,
        trait_args: Args,
        base: usize,
        out: &mut Vec<Fact>,
        front: usize,
    ) -> Collects<()> {
        let top = self.now.args.len();
        let start = self.now.at();
        let item = self.climb(of, base, constraint.item)?;
        let object = default_in(self.written, constraint, trait_args);
        self.args_with(self.written, item, constraint.args, top, Objects::All(object))?;
        let alias = self.types.make(Kind::Alias, item.0, &self.now.args[top..]);
        let alias = self.now.part(alias, start);
        match constraint.says {
            Says::Is(ty) => {
                let start = self.now.at();
                let ty = self.ty(self.written, ty, object)?;
                self.decided_by(top..self.now.args.len(), start..self.now.at(), &self.binders)?;
                out.push(Fact::Projection(alias, self.now.part(ty, start)));
            }
            Says::Has(bounds) => self.bounds(alias, bounds, out, front)?,
            Says::Other(why) => return Err(why),
        }
        self.now.truncate(top);
        Ok(())
    }

    /// Finds the associated type of a trait or of one of its supertraits, and adds the arguments of that trait. Those of the
    /// first one are there from `base` on.
    fn climb(&mut self, of: Def, base: usize, name: Name) -> Collects<Def> {
        let facts = self.supers(of)?;
        if let Some(item) = facts.named(name) {
            for n in base..self.now.args.len() {
                let (start, end) = self.now.ranges[n];
                let new = self.now.at();
                self.now.copy(start as usize..end as usize);
                self.now.push(self.now.args[n], new);
            }
            return Ok(item);
        }
        for &fact in &facts.clauses.list {
            let Fact::Trait(part) = fact else { continue };
            if let Some(item) = self.supers(self.types.def(part.term))?.named(name) {
                let start = self.now.at();
                let term = self.put(part.term, facts.clauses.regions(part), base);
                self.spread(term, start);
                return Ok(item);
            }
        }
        Err("nobody has this associated type")
    }

    /// Whether a bound with this trait can be the one that a shorthand means.
    fn defines(&mut self, of: Def, name: Name) -> Collects<bool> {
        let facts = self.supers(of)?;
        if facts.named(name).is_some() {
            return Ok(true);
        }
        for &fact in &facts.clauses.list {
            if let Fact::Trait(part) = fact
                && self.supers(self.types.def(part.term))?.named(name).is_some()
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Finds what `T::Item` means, and adds the arguments of the trait.
    fn named(&mut self, of: Ty, name: Name) -> Collects<Def> {
        let written = self.written;
        let base = self.now.args.len();
        let start = self.now.at();
        match of {
            Ty::SelfType(of) => {
                let header = self.header(of)?.ok_or("a type of an `impl` without a trait")?;
                self.now.regions.extend_from_slice(&header.regions);
                self.spread(header.term, start);
                self.found(self.types.def(header.term), base, start, name)
            }
            Ty::Param(param) => {
                let def = written.params[param.0].def;
                if self.open.contains(&(Asked::Named(name), def)) {
                    return Err("it needs itself");
                }
                self.open.push((Asked::Named(name), def));
                let found = self.named_by_bounds(param, name);
                self.open.pop();
                found
            }
            _ => Err("a shorthand for another type"),
        }
    }

    /// The arguments of `of` are the last ones. Leaves only those of the trait that has the type.
    fn found(&mut self, of: Def, base: usize, start: u32, name: Name) -> Collects<Def> {
        let facts = self.supers(of)?;
        let above = facts.clauses.list.iter().filter_map(|fact| match *fact {
            Fact::Trait(part) => Some(self.types.def(part.term)),
            _ => None,
        });
        // The same trait with other arguments has another type.
        let mut count = usize::from(facts.named(name).is_some());
        for def in above.collect::<Vec<_>>() {
            count += usize::from(self.supers(def)?.named(name).is_some());
        }
        if count > 1 {
            return Err(AMBIGUOUS);
        }
        if let Some(item) = self.supers(of)?.named(name) {
            return Ok(item);
        }
        let (top, end) = (self.now.args.len(), self.now.at());
        let item = self.climb(of, base, name)?;
        self.now.settle(base..top, start, end);
        Ok(item)
    }

    fn named_by_bounds(&mut self, param: ParamId, name: Name) -> Collects<Def> {
        let written = self.written;
        let base = self.now.args.len();
        let start = self.now.at();
        let inner = self.item;
        let itself = self.param(param)?;
        let mut known = None;
        // The item around it comes first.
        for id in written.item(inner).parent.into_iter().chain([inner]) {
            let item = written.item(id);
            let mut supers = Many::NONE;
            if let ItemKind::Trait { supers: bounds, members, .. } = item.kind
                && written.params[param.0].def == item.def
            {
                if let Some(found) = types_of(&written.members[members]).find(|one| one.name == name) {
                    self.identity(id)?;
                    known = Some(found.def);
                }
                supers = bounds;
            }
            let wheres =
                written.wheres[item.wheres].iter().filter(|one| one.binds.is_empty() && self.is_about(one.of, param.0));
            let all: Vec<_> = [supers].into_iter().chain(wheres.map(|one| one.bounds)).collect();
            for &bound in all.into_iter().flat_map(|bounds| &written.bounds[bounds]) {
                let Bound::Trait(def, args, _) = bound else { continue };
                if !self.defines(def, name)? {
                    continue;
                }
                let (top, middle) = (self.now.args.len(), self.now.at());
                self.now.push(itself, middle);
                self.own_args(self.written, def, args, top)?;
                // rustc also reads what the bound says about associated types. It is an error if that needs the bound.
                let end = self.now.at();
                for constraint in &written.constraints[args.constraints] {
                    if let Says::Is(ty) = constraint.says {
                        self.ty(self.written, ty, default_in(self.written, constraint, args))?;
                        self.now.regions.truncate(end as usize);
                    }
                }
                let item = self.found(def, top, middle, name)?;
                if let Some(known) = known {
                    // Several bounds may lead to it, if it is the same one.
                    let (args, regions) = (&self.now.args, &self.now.regions);
                    let (start, split) = (start as usize, middle as usize);
                    if known != item || args[base..top] != args[top..] || regions[start..split] != regions[split..] {
                        return Err(AMBIGUOUS);
                    }
                    let (end, last) = (self.now.args.len(), self.now.at());
                    self.now.settle(top..end, middle, last);
                }
                known = Some(item);
            }
        }
        let item = known.ok_or("no bound has this associated type")?;
        // Nobody says for which lifetime.
        let is_open = self.now.regions[start as usize..].iter().any(|one| matches!(one, Region::Bound(_, OUTSIDE)));
        if is_open { Err("an associated type of a bound with `for<..>`") } else { Ok(item) }
    }

    fn dynamic(
        &mut self,
        text: &Written,
        bounds: Many<Bound>,
        lifetime: Lifetime,
        object: Option<Region>,
    ) -> Collects<Term> {
        let mut principal = None;
        let mut autos = Vec::new();
        for &bound in &text.bounds[bounds] {
            let Bound::Trait(def, args, binds) = bound else { return Err("another part of a trait object") };
            if self.supers(def)?.is_auto {
                autos.push(def);
            } else if principal.replace((def, args, binds)).is_some() {
                return Err("a trait object with two traits");
            }
        }
        autos.sort_unstable();
        autos.dedup();
        let mut shape = DynShape { principal: None, args: 0, types: Vec::new(), autos };
        let base = self.now.args.len();
        let mut region = None;
        self.deeper()?;
        if let Some((def, args, binds)) = principal {
            self.declare(binds);
            region = self.with_principal(text, (def, args, binds), base, &mut shape)?;
        }
        let region = match (lifetime, region) {
            (Lifetime::Default, Some(region)) => region,
            _ => self.region(lifetime, object.map(|one| one.moved(0, 1)))?,
        };
        self.depth -= 1;
        self.now.regions.push(region);
        let number = self.outline.abroad.dynamic(shape);
        Ok(self.types.make(Kind::Dyn, number, &self.now.args[base..]))
    }

    /// Adds the arguments of the trait without `Self`, and its associated types. Returns the lifetime that the trait demands.
    fn with_principal(
        &mut self,
        text: &Written,
        (def, args, binds): (Def, Args, Many<Declared>),
        base: usize,
        shape: &mut DynShape,
    ) -> Collects<Option<Region>> {
        let start = self.now.at();
        self.now.push(self.dummy, start);
        self.own_args(text, def, args, base)?;
        shape.principal = Some(def);
        shape.args = self.now.args.len() - base - 1;
        let facts = self.supers(def)?;
        if self.has_types_twice(&facts.clauses)? {
            return Err("a trait object with the types of a supertrait twice");
        }

        let (top, middle) = (self.now.args.len(), self.now.at());
        let mut given: Vec<(Def, Term, (u32, u32))> = Vec::new();
        for constraint in &text.constraints[args.constraints] {
            let from = self.now.at();
            let item = self.climb(def, base, constraint.item)?;
            self.now.truncate(top);
            self.now.regions.truncate(from as usize);
            let Says::Is(ty) = constraint.says else { return Err("a bound inside of a trait object") };
            if !constraint.args.list.is_empty() {
                return Err("a generic associated type of a trait object");
            }
            let ty = self.ty(text, ty, default_in(text, constraint, args))?;
            self.decided_by(base..top, from..self.now.at(), &[binds])?;
            given.push((item, ty, (from, self.now.at())));
        }
        for &fact in &facts.clauses.list {
            let Fact::Projection(alias, to) = fact else { continue };
            let item = self.types.def(alias.term);
            let mut mentions_self = false;
            let mut regions = facts.clauses.regions(to).to_vec();
            let mut places = regions.iter_mut();
            walk(&self.types, to.term, Inside::default(), &mut |step, inside| match step {
                Step::Param(number) => mentions_self |= number == 0,
                Step::Region => {
                    // What `for<'a>` in front of the supertrait declares, the `dyn` type declares now.
                    if let Some(Region::Bound(_, up)) = places.next()
                        && *up == OUTSIDE
                    {
                        *up = inside.binders;
                    }
                }
            });
            let itself = self.itself().term;
            if self.types.arg(alias.term, 0) == itself && !mentions_self && given.iter().all(|one| one.0 != item) {
                let from = self.now.at();
                let to = self.put(to.term, &regions, base);
                given.push((item, to, (from, self.now.at())));
            }
        }
        let mut region = None;
        for &one in &facts.outlives {
            let one = exchange(one, &self.now.regions, &self.now.ranges[base..]);
            if one == Region::Static {
                region = Some(one);
                break;
            }
            region.get_or_insert(one);
        }
        if !given.is_sorted_by_key(|one| one.0) {
            given.sort_by_key(|one| one.0);
            let end = self.now.at();
            for &(_, _, (from, to)) in &given {
                self.now.copy(from as usize..to as usize);
            }
            self.now.regions.drain(middle as usize..end as usize);
        }
        self.now.args.remove(base);
        self.now.ranges.remove(base);
        for (item, ty, range) in given {
            shape.types.push(item);
            self.now.args.push(ty);
            self.now.ranges.push(range);
        }
        Ok(region)
    }

    /// Whether a trait has a supertrait with associated types more than once, for other arguments. A `dyn` type then has
    /// each of these types more than once, and its shape does not say which is which.
    fn has_types_twice(&mut self, supers: &Clauses) -> Collects<bool> {
        let itself = self.itself().term;
        for (n, fact) in supers.list.iter().enumerate() {
            let Fact::Trait(one) = *fact else { continue };
            if self.types.arg(one.term, 0) != itself {
                continue;
            }
            let def = self.types.def(one.term);
            let is_other = |fact: &Fact| match *fact {
                Fact::Trait(other) => {
                    self.types.def(other.term) == def
                        && self.types.arg(other.term, 0) == itself
                        && (other.term != one.term || supers.regions(other) != supers.regions(one))
                }
                _ => false,
            };
            if supers.list[..n].iter().any(is_other) && types_of(&self.supers(def)?.members).next().is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What has to hold where the item is used, without the clauses of the item around it.
    fn clauses(&mut self, id: ItemId) -> Collects<&'w Clauses> {
        let outline = self.outline;
        let def = self.written.item(id).def;
        if let Some(known) = outline.clauses.peek(def.0) {
            return Ok(known);
        }
        let clauses = self.apart(Asked::Clauses, def, id, |this| this.local_clauses(id))?;
        Ok(outline.clauses.get(def.0, || clauses))
    }

    fn local_clauses(&mut self, id: ItemId) -> Collects<Clauses> {
        let written = self.written;
        let item = written.item(id);
        self.number(id)?;
        let mut out = Vec::new();
        if let ItemKind::Trait { supers, is_auto, .. } = item.kind {
            self.of_trait(id, supers, is_auto, &mut out)?;
        }
        for place in item.params.places() {
            let param = &written.params[place];
            match param.kind {
                ParamKind::Region => {}
                ParamKind::Type if param.def == item.def => {}
                ParamKind::Type => {
                    let wheres = written.wheres[item.wheres].iter().filter(|one| self.is_about(one.of, place));
                    let sizes = wheres.fold(0, |found, one| found | self.sizes(one.bounds));
                    let of = Part { term: self.param(ParamId(place))?, start: 0, end: 0 };
                    let front = out.len();
                    self.implied(of, sizes, self.outline.sizes.sized, &mut out, front);
                }
                ParamKind::Const => {
                    let ty = self.ty(written, param.ty.ok_or("a constant without a type")?, None)?;
                    out.push(Fact::ConstType(self.numbers[place as usize], ty));
                }
            }
        }
        for one in &written.wheres[item.wheres] {
            match one.of {
                Bounded::Type(ty) => {
                    let start = self.now.at();
                    let ty = self.ty(written, ty, Some(Region::Static))?;
                    let of = self.now.part(ty, start);
                    // `Self` may be a parameter too.
                    if one.bounds.is_empty() && self.types.kind(ty) != Kind::Param {
                        out.push(Fact::WellFormed(of));
                    }
                    let front = out.len();
                    self.binders.push(one.binds);
                    self.bounds(of, one.bounds, &mut out, front)?;
                    self.binders.pop();
                }
                Bounded::Lifetime(of) => {
                    let of = self.region(of, None)?;
                    for &bound in &written.bounds[one.bounds] {
                        let Bound::Outlives(than) = bound else { return Err("a trait for a lifetime") };
                        out.push(Fact::Longer(of, self.region(than, None)?));
                    }
                }
            }
        }
        let mut moved = Vec::new();
        if let ItemKind::Trait { members, .. } = item.kind {
            let own = &written.members[members];
            if types_of(own).next().is_some() {
                let count = self.number(id)? as usize;
                let is_own = |types: &Types<'_>, regions: &[Region], fact: &Fact| {
                    let Some(of) = subject(types, fact) else { return false };
                    let view = types.view(of.term);
                    Kind::of(&view) == Kind::Alias
                        && types_of(own).any(|one| one.def.0 == view.data())
                        && view.len() == count
                        && is_exact_identity(types, of.term, &regions[of.range()], count)
                };
                moved = out.extract_if(.., |fact| is_own(&self.types, &self.now.regions, fact)).collect();
            }
            // What the trait itself is.
            let start = self.now.at();
            let base = self.now.args.len();
            self.identity(id)?;
            let term = self.types.make(Kind::Trait, item.def.0, &self.now.args[base..]);
            out.push(Fact::Trait(self.now.part(term, start)));
        }
        Ok(Clauses { list: out, moved, regions: self.now.regions.clone() })
    }

    fn function(&mut self, id: ItemId) -> Collects<&'w Function> {
        let outline = self.outline;
        let item = self.written.item(id);
        if let Some(known) = outline.functions.peek(item.def.0) {
            return Ok(known);
        }
        let ItemKind::Function { types, sort, .. } = item.kind else { return Err("a signature of another item") };
        let function = self.apart(Asked::Function, item.def, id, |this| {
            this.number(id)?;
            this.all(this.written, types, Some(Region::Static))?;
            let term = this.types.make(Kind::FnPtr, sort, &this.now.args);
            let late = item.params.places().filter(|&place| this.numbers[place as usize] == LATE);
            Ok(Function {
                pointer: Whole { term, regions: this.now.regions.clone() },
                late: late.map(|place| this.written.params[place].def).collect(),
            })
        })?;
        Ok(outline.functions.get(item.def.0, || function))
    }

    fn fields(&mut self, id: ItemId) -> Collects<&'w Fields> {
        let outline = self.outline;
        let item = self.written.item(id);
        if let Some(known) = outline.fields.peek(item.def.0) {
            return Ok(known);
        }
        let ItemKind::Adt { fields: all, .. } = item.kind else { return Err("fields of another item") };
        let fields = self.apart(Asked::Fields, item.def, id, |this| {
            this.number(id)?;
            let mut list = Vec::with_capacity(all.places().len());
            for &one in &this.written.lists[all] {
                let start = this.now.at();
                let ty = this.ty(this.written, one, Some(Region::Static))?;
                list.push(this.now.part(ty, start));
            }
            Ok(Fields { list, regions: this.now.regions.clone() })
        })?;
        Ok(outline.fields.get(item.def.0, || fields))
    }

    /// What an associated type of a trait is declared to be.
    fn bounds_of(&mut self, id: ItemId) -> Collects<&'w Clauses> {
        let outline = self.outline;
        let item = self.written.item(id);
        if let Some(known) = outline.bounds.peek(item.def.0) {
            return Ok(known);
        }
        let ItemKind::AssocType { bounds, .. } = item.kind else { return Err("bounds of another item") };
        let of_trait = item.parent.ok_or("an associated type without a trait")?;
        let clauses = self.apart(Asked::Bounds, item.def, id, |this| {
            this.number(id)?;
            this.identity(id)?;
            let itself = this.types.make(Kind::Alias, item.def.0, &this.now.args);
            this.now.truncate(0);
            let itself = this.now.part(itself, 0);
            let mut out = Vec::new();
            this.bounds(itself, bounds, &mut out, 0)?;
            let sizes = this.sizes(bounds);
            this.implied(itself, sizes, this.outline.sizes.sized, &mut out, 0);

            let count = this.number(of_trait)? as usize;
            let of_trait = this.clauses(of_trait)?;
            for &fact in of_trait.list.iter().chain(&of_trait.moved) {
                let Some(about) = subject(&this.types, &fact) else { continue };
                // The lifetimes of the first argument come first.
                let regions = of_trait.regions(about);
                let mut subject = Some(about.term);
                while let Some(ty) = subject.filter(|&ty| this.types.kind(ty) == Kind::Alias) {
                    if this.types.def(ty) == item.def && is_exact_identity(&this.types, ty, regions, count) {
                        if this.types.view(ty).len() > count {
                            return Err("a clause of a trait about its generic associated type");
                        }
                        let fact = this.copy_fact(fact, of_trait);
                        out.push(fact);
                        break;
                    }
                    subject = Some(this.types.arg(ty, 0));
                }
            }
            Ok(Clauses::new(out, this.now.regions.clone()))
        })?;
        Ok(outline.bounds.get(item.def.0, || clauses))
    }

    /// The same fact with its lifetimes here.
    fn copy_fact(&mut self, fact: Fact, source: &Clauses) -> Fact {
        let mut part = |part: Part| {
            let start = self.now.at();
            self.now.regions.extend_from_slice(source.regions(part));
            self.now.part(part.term, start)
        };
        match fact {
            Fact::Trait(of) => Fact::Trait(part(of)),
            Fact::Projection(of, to) => Fact::Projection(part(of), part(to)),
            Fact::Outlives(of, region) => Fact::Outlives(part(of), region),
            Fact::WellFormed(of) => Fact::WellFormed(part(of)),
            Fact::Longer(..) | Fact::ConstType(..) => fact,
        }
    }
}

/// A lifetime of an item for these arguments.
fn exchange(region: Region, regions: &[Region], ranges: &[(u32, u32)]) -> Region {
    match region {
        Region::Param(number) => regions[ranges[number as usize].0 as usize],
        other => other,
    }
}

/// The lifetime of a `dyn` type without one behind the `=` of a constraint.
fn default_in(text: &Written, constraint: &Constraint, trait_args: Args) -> Option<Region> {
    let has_lifetimes = |args: Args| matches!(text.args[args.list].first(), Some(Arg::Lifetime(_)));
    (!has_lifetimes(trait_args) && !has_lifetimes(constraint.args)).then_some(Region::Static)
}

fn types_of(members: &[Member]) -> impl Iterator<Item = &Member> {
    members.iter().filter(|one| one.kind == MemberKind::Type)
}

/// The type that a fact is about. Its lifetimes come first, and more may follow.
fn subject(types: &Types<'_>, fact: &Fact) -> Option<Part> {
    match *fact {
        Fact::Trait(of) | Fact::Projection(of, _) => Some(Part { term: types.view(of.term).arg(0)?, ..of }),
        Fact::Outlives(of, _) => Some(of),
        Fact::Longer(..) | Fact::WellFormed(_) | Fact::ConstType(..) => None,
    }
}

/// The same as [`is_identity`] with the lifetimes among the arguments. `regions` starts with those of the term.
fn is_exact_identity(types: &Types<'_>, term: Term, regions: &[Region], count: usize) -> bool {
    let mut regions = regions.iter();
    is_identity(types, term, count)
        && types
            .view(term)
            .args()
            .zip(0..)
            .take(count)
            .all(|(arg, number)| types.kind(arg) != Kind::Erased || regions.next() == Some(&Region::Param(number)))
}

/// Whether the first arguments are the parameters with the same numbers.
pub(crate) fn is_identity(types: &Types<'_>, term: Term, count: usize) -> bool {
    let view = types.view(term);
    view.args().zip(0..).take(count).all(|(arg, number)| {
        let arg = types.view(arg);
        match Kind::of(&arg) {
            Kind::Param | Kind::Life => arg.data() == number,
            kind => kind == Kind::Erased,
        }
    })
}
