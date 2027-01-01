//! What the checker of a body knows about items: signatures, fields, impls, traits.
//!
//! Each fact is computed when it is first asked for (plan §5.3) and never changes afterwards. Reading one takes three loads
//! and no lock. If two workers ask at the same time, one of them computes the fact and the other one waits.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

use frc_base::{Flags, Term};

use crate::collect::is_identity;
use crate::infer::Checks;
use crate::types::{ALIAS, Def, Kind, LOOSE, Name, Types};

/// Where facts come from. The terms in them mention the generic parameters of the item by number.
pub trait Loader {
    fn generics(&self, item: Def) -> Generics;
    /// What has to hold where the item is used, with the clauses of the item around it. `Self: Trait` is among those of
    /// a trait.
    fn clauses(&self, item: Def) -> Vec<Clause>;
    fn signature(&self, function: Def) -> Signature;
    /// The type of a constant or a static.
    fn type_of(&self, item: Def) -> Term;
    fn adt(&self, adt: Def) -> Adt;
    fn a_trait(&self, of: Def) -> Trait;
    fn implementation(&self, of: Def) -> Impl;
    /// All implementations of a trait.
    fn impls(&self, of: Def) -> Impls;
    /// Functions and constants in inherent impls for types with this head.
    fn inherent(&self, head: TypeHead) -> HashMap<Name, Vec<Member>, Fast>;
    /// The members that a lookup finds in traits.
    fn in_scope(&self, lookup: Lookup) -> Vec<Member>;
    /// What an associated or opaque type is declared to be, about the type with the generic parameters of the item.
    fn bounds(&self, item: Def) -> Bounds;
    fn shape(&self, dynamic: u32) -> DynShape;
    /// The types of the generic parameters that are constants, without those of the item around it.
    fn const_types(&self, item: Def) -> Vec<Term>;
    fn dyn_rules(&self, of: Def) -> Checks<DynRules>;
    /// Whether an item belongs to the crate that is checked. For a wrong "no", more is left to rustc.
    fn is_local(&self, item: Def) -> bool;
    /// What has to hold for lifetimes where the item is used, with that of the item around it. Without lifetimes in the
    /// terms there is nothing to say.
    fn limits(&self, _item: Def) -> Vec<Limit> {
        Vec::new()
    }
    /// What a trait implies about lifetimes where it holds, or an associated type is declared to outlive.
    fn promises(&self, _item: Def) -> Vec<Limit> {
        Vec::new()
    }
}

/// What an associated or opaque type is declared to be.
#[derive(Debug, Default)]
pub struct Bounds {
    /// Those about the type itself come first.
    all: Vec<Clause>,
    own: usize,
}

impl Bounds {
    pub fn new(types: &Types<'_>, item: Def, all: Vec<Clause>) -> Self {
        let is_own = |clause: &Clause| {
            let (Clause::Trait(about) | Clause::Projection(about, _)) = *clause;
            let about = types.arg(about, 0);
            let kind = types.kind(about);
            matches!(kind, Kind::Alias | Kind::Rigid | Kind::Opaque)
                && types.def(about) == item
                && is_identity(types, about, types.view(about).len())
        };
        let (mut all, mut inner): (Vec<_>, Vec<_>) = all.into_iter().partition(is_own);
        let own = all.len();
        all.append(&mut inner);
        Bounds { all, own }
    }

    pub fn all(&self) -> &[Clause] {
        &self.all
    }

    /// Those about the type itself.
    pub fn own(&self) -> &[Clause] {
        &self.all[..self.own]
    }

    /// Those about associated types of it, as in `type Outer: Trait<Inner: Copy>`. They say nothing about the type itself,
    /// even if a clause says that it is the same as one of them.
    pub fn inner(&self) -> &[Clause] {
        &self.all[self.own..]
    }
}

/// The number of a pair: a name, and the traits that are in scope where it is used.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Lookup(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ParamKind {
    Region,
    Type,
    Const,
}

#[derive(Clone, Debug)]
pub struct Generics {
    /// The impl or trait around the item.
    pub parent: Option<Def>,
    /// How many of the parameters belong to it.
    pub outer: usize,
    /// All parameters, those of the outer item first.
    pub params: Vec<ParamKind>,
}

/// What has to hold, or holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Clause {
    /// A term of the kind `Trait`.
    Trait(Term),
    /// An associated type is this type.
    Projection(Term, Term),
}

/// What has to hold for lifetimes, or holds. The terms are those of [`crate::exact`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Limit {
    /// Everything in the type lives as long as the lifetime.
    Type(Term, Term),
    /// The first lifetime lives as long as the second one.
    Longer(Term, Term),
    Equal(Term, Term),
}

#[derive(Debug)]
pub struct Signature {
    pub inputs: Vec<Term>,
    pub output: Term,
    /// The same as a function pointer.
    pub pointer: Term,
    pub is_variadic: bool,
    /// Those of the inputs and the output that may be without a size. If the function has a body, that is checked there.
    pub unsized_parts: Vec<Term>,
    /// Only code with the same features of the target may call it freely, so it has none of the `Fn` traits.
    pub needs_features: bool,
    /// The compiler replaces calls of it, so there is no pointer to it.
    pub is_intrinsic: bool,
}

#[derive(Debug)]
pub struct Adt {
    pub variants: Vec<Variant>,
    pub is_enum: bool,
    pub is_union: bool,
    /// Another crate may add variants to it.
    pub may_grow: bool,
    pub is_box: bool,
    pub is_phantom: bool,
    /// In questions about which crate may implement something, its arguments count and not the type itself.
    pub is_fundamental: bool,
    /// The type that decides whether the ADT is `Sized`, if not every instance is.
    pub sized_if: Option<Term>,
    /// The type of its discriminant.
    pub discriminant: Term,
    /// It is an enum whose values can be cast to numbers.
    pub is_number: bool,
    /// For a type of another crate: the parameters whose values lie inside of its own, as those of `T` do in `Option<T>`
    /// and not in `Box<T>`. One bit for each, if they are few enough.
    pub inside: Option<u64>,
}

#[derive(Debug)]
pub struct Variant {
    pub fields: Vec<Field>,
    /// Another crate may add fields to it.
    pub may_grow: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub name: Name,
    pub ty: Term,
    /// The module that may use it, if not everyone may.
    pub visible_in: Option<Def>,
}

#[derive(Debug)]
pub struct Trait {
    /// Functions and constants.
    pub members: HashMap<Name, Member, Fast>,
    /// `Self: Super` for each supertrait, directly or not, and what is said about their associated types.
    pub supers: Vec<Clause>,
    /// [`World`] fills this in, for the traits of every crate.
    pub known: Option<Known>,
    pub is_auto: bool,
    /// It holds if its clauses do, and has no implementations.
    pub is_alias: bool,
    /// It has several implementations for some types.
    pub is_marker: bool,
    /// Its crate promises not to add implementations that others could notice.
    pub is_fundamental: bool,
    /// Who may implement it, or how, follows rules that Cortex does not have.
    pub has_rules: bool,
    /// The compiler itself answers for some types. Unless the trait is one of [`Known`], Cortex cannot.
    pub is_builtin: bool,
    /// Method calls of older editions do not find it for some types.
    pub skips: Skips,
}

/// Types for which `x.name()` does not find a trait, because they did not have it in the edition of the call.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Skips {
    pub arrays: bool,
    pub boxed_slices: bool,
}

/// Something in an impl or a trait that a path or a method call may name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Member {
    pub def: Def,
    /// The impl or trait.
    pub of: Def,
    pub kind: MemberKind,
    /// The module that may use it, if not everyone may.
    pub visible_in: Option<Def>,
    pub is_unstable: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemberKind {
    /// With a receiver.
    Method,
    Function,
    Const,
}

#[derive(Debug)]
pub struct Impl {
    /// Missing for an inherent impl.
    pub trait_ref: Option<Term>,
    pub self_type: Term,
    pub is_negative: bool,
    /// The associated types, by their definition in the trait. Their own parameters come after those of the impl.
    pub types: HashMap<Def, Term, Fast>,
}

#[derive(Debug, Default)]
pub struct Impls {
    pub by_head: HashMap<TypeHead, Alike, Fast>,
    /// For a type parameter or an associated type.
    pub blanket: Vec<Def>,
}

impl Impls {
    /// `head` is that of the type which the implementation is for.
    pub fn add(&mut self, head: Option<TypeHead>, of: Def) {
        match head {
            Some(head) => self.by_head.entry(head).or_default().all.push(of),
            None => self.blanket.push(of),
        }
    }

    /// The same implementations for another world, which has other terms.
    pub fn again(&self) -> Self {
        let by_head = self.by_head.iter().map(|(&head, alike)| {
            let all = alike.all.clone();
            (head, Alike { all, index: OnceLock::new() })
        });
        Impls { by_head: by_head.collect(), blanket: self.blanket.clone() }
    }
}

/// The implementations of a trait for types with the same head. If they are many, one more argument tells them apart, as in
/// `impl<T> Size for [T; 1]`, `impl<T> Size for [T; 2]` and so on.
#[derive(Debug, Default)]
pub struct Alike {
    pub all: Vec<Def>,
    /// Made when it is first needed.
    index: OnceLock<Index>,
}

impl Alike {
    /// Fewer than this are looked at one by one.
    const MANY: usize = 8;

    /// All that may be for the types of a goal, and perhaps others. `me` is its `Self`. What the goal has in some place rules
    /// out those that have something else there only if it `is_known`.
    pub fn near<L: Loader>(
        &self,
        goal: Term,
        me: Term,
        types: &Types<'_>,
        world: &World<L>,
        is_known: impl Fn(Term) -> bool,
    ) -> [&[Def]; 2] {
        if self.all.len() < Self::MANY {
            return [&self.all, &[]];
        }
        let index = self.index.get_or_init(|| Index::new(&self.all, types, world));
        match index.slot.argument(types, goal, me) {
            Some(arg) if !is_known(arg) => [&self.all, &[]],
            Some(arg) => [index.fixed.get(&arg).map_or(&[], Vec::as_slice), &index.open],
            None => [&[], &index.open],
        }
    }
}

/// An argument of a trait, or of the type that it is for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Slot {
    OfSelf(usize),
    OfTrait(usize),
}

impl Slot {
    fn argument(self, types: &Types<'_>, header: Term, me: Term) -> Option<Term> {
        match self {
            Slot::OfSelf(n) => types.view(me).arg(n),
            Slot::OfTrait(n) => types.view(header).arg(n),
        }
    }
}

#[derive(Debug)]
struct Index {
    slot: Slot,
    /// By what the header has there, if that is fixed.
    fixed: HashMap<Term, Vec<Def>, Fast>,
    open: Vec<Def>,
}

impl Index {
    fn new<L: Loader>(all: &[Def], types: &Types<'_>, world: &World<L>) -> Self {
        let argument = |one: Def, slot: Slot| {
            let header = world.implementation(one).trait_ref.expect("an impl of a trait has a header");
            slot.argument(types, header, types.arg(header, 0)).filter(|&arg| is_fixed(types, arg))
        };
        let first = world.implementation(all[0]).trait_ref.expect("an impl of a trait has a header");
        let own = (0..types.view(types.arg(first, 0)).len()).map(Slot::OfSelf);
        let slots = own.chain((1..types.view(first).len()).map(Slot::OfTrait));
        // The slot with the most different values.
        let values = |slot| all.iter().filter_map(|&one| argument(one, slot)).collect::<HashSet<_, Fast>>().len();
        let slot = slots.max_by_key(|&slot| values(slot)).unwrap_or(Slot::OfSelf(0));
        let mut index = Index { slot, fixed: HashMap::default(), open: Vec::new() };
        for &one in all {
            match argument(one, slot) {
                Some(arg) => index.fixed.entry(arg).or_default().push(one),
                None => index.open.push(one),
            }
        }
        index
    }
}

/// Whether a term stays as it is, and differs from all others, whatever becomes of parameters, variables, associated types,
/// opaque types and lifetimes.
pub(crate) fn is_fixed(types: &Types<'_>, term: Term) -> bool {
    let view = types.view(term);
    let kind = Kind::of(&view);
    !view.flags().has_any(Flags::PARAM.with(Flags::INFER).with(ALIAS).with(LOOSE))
        && !matches!(kind, Kind::Rigid | Kind::Opaque)
        && !kind.is_lifetime()
        && view.args().all(|arg| is_fixed(types, arg))
}

/// The outermost part of a type, as far as impls can differ in it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TypeHead {
    pub kind: Kind,
    pub data: u32,
}

impl TypeHead {
    /// Where its members are: in which table, and the number there. Definitions have a table of their own, because a
    /// large crate has more than half a million of them, and a page for each would be too much.
    fn place(self) -> (usize, u32) {
        match self.kind {
            Kind::Adt | Kind::Foreign | Kind::FnDef | Kind::Closure | Kind::Coroutine => (0, self.data),
            kind => {
                assert!(self.data < 1 << 27, "a tuple or `dyn` type with such a number");
                (1, self.data << 5 | kind as u32)
            }
        }
    }
}

/// The parts of a `dyn` type. Its arguments are those of the principal trait without `Self`, then the types.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct DynShape {
    pub principal: Option<Def>,
    /// How many arguments the principal trait has without `Self`.
    pub args: usize,
    /// The associated types that are given, in the order of their numbers. Those with parameters of their own cannot be.
    pub types: Vec<Def>,
    /// In the order of their numbers.
    pub autos: Vec<Def>,
}

/// What a trait says about its `dyn` types.
#[derive(Debug)]
pub struct DynRules {
    /// Whether there may be one.
    pub is_allowed: bool,
    /// The associated types that it has to give.
    pub types: Vec<Def>,
}

macro_rules! known {
    ($($name:ident,)*) => {
        /// Items with rules of their own.
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub enum Known { $($name,)* }

        impl Known {
            pub const ALL: &'static [Known] = &[$(Known::$name,)*];
        }
    };
}

known! {
    Sized, MetaSized, PointeeSized, Copy, Clone, Send, Sync, Unpin, Drop, Destruct, Tuple, FnPtrTrait, Pointee, Metadata,
    DiscriminantKind, Discriminant, Unsize, CoerceUnsized, Fn, FnMut, FnOnce, FnOnceOutput, Deref, DerefTarget, DerefMut,
    Index, IndexOutput, IndexMut, Add, Sub, Mul, Div, Rem, BitXor, BitAnd, BitOr, Shl, Shr, AddOutput, SubOutput,
    MulOutput, DivOutput, RemOutput, BitXorOutput, BitAndOutput, BitOrOutput, ShlOutput, ShrOutput, AddAssign, SubAssign,
    MulAssign, DivAssign, RemAssign, BitXorAssign, BitAndAssign, BitOrAssign, ShlAssign, ShrAssign, PartialEq, PartialOrd,
    Neg, NegOutput, Not, NotOutput, CStr, Future, FutureOutput, DynMetadata, LegacyReceiver, ManuallyDrop, Freeze,
    From,
}

/// Hashes small keys that nobody chose to collide.
#[derive(Clone, Copy, Default, Debug)]
pub struct Fast;

pub struct FastHasher(u64);

impl BuildHasher for Fast {
    type Hasher = FastHasher;

    fn build_hasher(&self) -> FastHasher {
        FastHasher(0)
    }
}

impl Hasher for FastHasher {
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(byte.into());
        }
    }

    fn write_u8(&mut self, part: u8) {
        self.write_u64(part.into());
    }

    fn write_u32(&mut self, part: u32) {
        self.write_u64(part.into());
    }

    fn write_u64(&mut self, part: u64) {
        self.0 = (self.0.rotate_left(5) ^ part).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    fn write_usize(&mut self, part: usize) {
        self.write_u64(part as u64);
    }

    fn write_isize(&mut self, part: isize) {
        self.write_u64(part as u64);
    }
}

type Page<T> = Box<[OnceLock<T>]>;
type Folder<T> = Box<[OnceLock<Page<T>>]>;

/// Facts by number. The table grows without moving anything, so references into it stay valid.
///
/// Numbers go into the tens of thousands even in a small crate, because definitions of other crates have some too, and
/// few of them are asked for. So only pages that somebody uses are made. Each folder has twice as many pages as the one
/// before it.
pub(crate) struct Facts<T> {
    folders: [OnceLock<Folder<T>>; 28 - FIRST.trailing_zeros() as usize],
}

/// How many facts a page has.
const PAGE: u32 = 32;

/// How many pages the first folder has.
const FIRST: u32 = 16;

struct Place {
    folder: usize,
    /// How many pages the folder has, and which one it is.
    pages: u32,
    page: usize,
    fact: usize,
}

impl Place {
    #[inline]
    fn of(number: u32) -> Place {
        let page = number / PAGE + FIRST;
        let pages = 1 << page.ilog2();
        Place {
            folder: (page.ilog2() - FIRST.ilog2()) as usize,
            pages,
            page: (page - pages) as usize,
            fact: (number % PAGE) as usize,
        }
    }
}

fn empty<T>(count: u32) -> Box<[OnceLock<T>]> {
    (0..count).map(|_| OnceLock::new()).collect()
}

impl<T> Facts<T> {
    pub fn new() -> Self {
        Facts { folders: [const { OnceLock::new() }; _] }
    }

    /// The fact, if somebody has asked for it already.
    #[inline]
    pub fn peek(&self, number: u32) -> Option<&T> {
        let place = Place::of(number);
        self.folders[place.folder].get()?[place.page].get()?[place.fact].get()
    }

    pub fn forget(&mut self, number: u32) {
        let place = Place::of(number);
        let folder = self.folders[place.folder].get_mut();
        if let Some(page) = folder.and_then(|folder| folder[place.page].get_mut()) {
            page[place.fact].take();
        }
    }

    #[inline]
    pub fn get(&self, number: u32, load: impl FnOnce() -> T) -> &T {
        let place = Place::of(number);
        let folder = self.folders[place.folder].get_or_init(|| empty(place.pages));
        folder[place.page].get_or_init(|| empty(PAGE))[place.fact].get_or_init(load)
    }
}

/// All facts that were asked for until now.
pub struct World<L> {
    pub loader: L,
    /// How deeply goals and associated types may be nested. rustc allows `recursion_limit`, or twice that with a warning.
    pub depth: usize,
    known: Vec<Option<Def>>,
    generics: Facts<Generics>,
    clauses: Facts<Vec<Clause>>,
    signatures: Facts<Signature>,
    types: Facts<Term>,
    adts: Facts<Adt>,
    traits: Facts<Trait>,
    implementations: Facts<Impl>,
    impls: Facts<Impls>,
    /// See [`TypeHead::place`].
    inherent: [Facts<HashMap<Name, Vec<Member>, Fast>>; 2],
    in_scope: Facts<Vec<Member>>,
    bounds: Facts<Bounds>,
    shapes: Facts<DynShape>,
    const_types: Facts<Vec<Term>>,
    dyn_rules: Facts<Checks<DynRules>>,
    limits: Facts<Vec<Limit>>,
    promises: Facts<Vec<Limit>>,
    /// What holds inside of items, as [`World::keep`] got it, and how many of these lists there are.
    lists: Facts<Vec<Clause>>,
    count: AtomicU32,
}

impl<L: Loader> World<L> {
    /// `known` finds the items with rules of their own.
    pub fn new(loader: L, depth: usize, known: impl Fn(&L, Known) -> Option<Def>) -> Self {
        World {
            known: Known::ALL.iter().map(|&one| known(&loader, one)).collect(),
            loader,
            depth,
            generics: Facts::new(),
            clauses: Facts::new(),
            signatures: Facts::new(),
            types: Facts::new(),
            adts: Facts::new(),
            traits: Facts::new(),
            implementations: Facts::new(),
            impls: Facts::new(),
            inherent: [Facts::new(), Facts::new()],
            in_scope: Facts::new(),
            bounds: Facts::new(),
            shapes: Facts::new(),
            const_types: Facts::new(),
            dyn_rules: Facts::new(),
            limits: Facts::new(),
            promises: Facts::new(),
            lists: Facts::new(),
            count: AtomicU32::new(0),
        }
    }

    /// The same facts with another loader, such as one that several threads may use.
    pub fn with_loader<M: Loader>(self, loader: M) -> World<M> {
        World {
            loader,
            depth: self.depth,
            known: self.known,
            generics: self.generics,
            clauses: self.clauses,
            signatures: self.signatures,
            types: self.types,
            adts: self.adts,
            traits: self.traits,
            implementations: self.implementations,
            impls: self.impls,
            inherent: self.inherent,
            in_scope: self.in_scope,
            bounds: self.bounds,
            shapes: self.shapes,
            const_types: self.const_types,
            dyn_rules: self.dyn_rules,
            limits: self.limits,
            promises: self.promises,
            lists: self.lists,
            count: self.count,
        }
    }

    /// Keeps the clauses that hold in some place for as long as the facts.
    pub(crate) fn keep(&self, clauses: Vec<Clause>) -> &[Clause] {
        self.lists.get(self.count.fetch_add(1, Ordering::Relaxed), || clauses)
    }

    pub fn known(&self, one: Known) -> Option<Def> {
        self.known[one as usize]
    }

    pub fn is(&self, item: Def, one: Known) -> bool {
        self.known(one) == Some(item)
    }

    /// Whether a trait says only what is known about the size of a type. No lifetime ever changes that.
    pub(crate) fn is_about_size(&self, of: Def) -> bool {
        [Known::Sized, Known::MetaSized, Known::PointeeSized].into_iter().any(|one| self.is(of, one))
    }

    pub fn generics(&self, item: Def) -> &Generics {
        self.generics.get(item.0, || self.loader.generics(item))
    }

    pub fn clauses(&self, item: Def) -> &[Clause] {
        self.clauses.get(item.0, || self.loader.clauses(item))
    }

    pub fn signature(&self, function: Def) -> &Signature {
        self.signatures.get(function.0, || self.loader.signature(function))
    }

    pub fn type_of(&self, item: Def) -> Term {
        *self.types.get(item.0, || self.loader.type_of(item))
    }

    pub fn adt(&self, adt: Def) -> &Adt {
        self.adts.get(adt.0, || self.loader.adt(adt))
    }

    pub fn a_trait(&self, of: Def) -> &Trait {
        self.traits.get(of.0, || {
            let known = Known::ALL.iter().copied().find(|&one| self.is(of, one));
            Trait { known, ..self.loader.a_trait(of) }
        })
    }

    /// Whether one of a trait's clauses holds wherever a clause says that a type has the trait: it is that clause itself, or
    /// about a supertrait. All others have to be proven there, also those about associated types of a supertrait.
    pub(crate) fn implies(&self, types: &Types<'_>, of: Def, clause: Clause) -> bool {
        let is_itself = |one: Term| types.def(one) == of && is_identity(types, one, types.view(one).len());
        matches!(clause, Clause::Trait(one) if is_itself(one)) || self.a_trait(of).supers.contains(&clause)
    }

    /// Whether somebody implements exactly what this goal says, without parameters and clauses.
    pub(crate) fn is_said(&self, types: &Types<'_>, goal: Term) -> bool {
        let alike = types.head(types.arg(goal, 0)).and_then(|head| self.impls(types.def(goal)).by_head.get(&head));
        alike.into_iter().flat_map(|alike| &alike.all).any(|&one| {
            let facts = self.implementation(one);
            facts.trait_ref == Some(goal) && !facts.is_negative && self.clauses(one).is_empty()
        })
    }

    pub fn implementation(&self, of: Def) -> &Impl {
        self.implementations.get(of.0, || self.loader.implementation(of))
    }

    pub fn impls(&self, of: Def) -> &Impls {
        self.impls.get(of.0, || self.loader.impls(of))
    }

    pub fn inherent(&self, head: TypeHead) -> &HashMap<Name, Vec<Member>, Fast> {
        let (table, number) = head.place();
        self.inherent[table].get(number, || self.loader.inherent(head))
    }

    pub fn in_scope(&self, lookup: Lookup) -> &[Member] {
        self.in_scope.get(lookup.0, || self.loader.in_scope(lookup))
    }

    pub fn bounds(&self, item: Def) -> &Bounds {
        self.bounds.get(item.0, || self.loader.bounds(item))
    }

    pub fn shape(&self, dynamic: u32) -> &DynShape {
        self.shapes.get(dynamic, || self.loader.shape(dynamic))
    }

    pub fn const_types(&self, item: Def) -> &[Term] {
        self.const_types.get(item.0, || self.loader.const_types(item))
    }

    pub fn dyn_rules(&self, of: Def) -> Checks<&DynRules> {
        self.dyn_rules.get(of.0, || self.loader.dyn_rules(of)).as_ref().map_err(|&stop| stop)
    }

    pub fn limits(&self, item: Def) -> &[Limit] {
        self.limits.get(item.0, || self.loader.limits(item))
    }

    pub fn promises(&self, item: Def) -> &[Limit] {
        self.promises.get(item.0, || self.loader.promises(item))
    }

    /// What an item says itself, without the `impl` or trait around it.
    pub fn own(&self, item: Def) -> (&[Clause], &[Limit]) {
        let (clauses, limits) = (self.clauses(item), self.limits(item));
        match self.generics(item).parent {
            Some(parent) => (&clauses[self.clauses(parent).len()..], &limits[self.limits(parent).len()..]),
            None => (clauses, limits),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::{Facts, TypeHead};
    use crate::types::Kind;

    #[test]
    fn heads_have_places_of_their_own_in_a_large_crate() {
        let head = |kind, data| TypeHead { kind, data };
        let mut all: Vec<_> = [0, 1, 1 << 19, 1 << 25].map(|data| head(Kind::Adt, data)).into();
        all.extend([(1 << 19) + 1, (1 << 25) + 1].map(|data| head(Kind::Closure, data)));
        all.extend([0, 1, 2, 12].map(|data| head(Kind::Tuple, data)));
        all.extend([1, 2].map(|data| head(Kind::Uint, data)));
        all.extend([0, 1].map(|data| head(Kind::Dyn, data)));
        let tables = [Facts::new(), Facts::new()];
        for &one in &all {
            let (table, number) = one.place();
            assert_eq!(tables[table].get(number, || one), &one);
        }
        assert_eq!(all.iter().map(|one| one.place()).collect::<HashSet<_>>().len(), all.len());
    }
}
