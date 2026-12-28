//! What the checker of a body knows about items: signatures, fields, impls, traits.
//!
//! Each fact is computed when it is first asked for (plan §5.3) and never changes afterwards. Reading one takes two loads
//! and no lock. If two workers ask at the same time, one of them computes the fact and the other one waits.

use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};
use std::sync::OnceLock;

use frc_base::Term;

use crate::types::{Def, Kind, Name};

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
    fn bounds(&self, item: Def) -> Vec<Clause>;
    fn shape(&self, dynamic: u32) -> DynShape;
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

#[derive(Debug)]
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

#[derive(Debug)]
pub struct Signature {
    pub inputs: Vec<Term>,
    pub output: Term,
    /// The same as a function pointer.
    pub pointer: Term,
    pub is_variadic: bool,
}

#[derive(Debug)]
pub struct Adt {
    pub variants: Vec<Variant>,
    pub is_enum: bool,
    pub is_box: bool,
    pub is_phantom: bool,
    /// The type that decides whether the ADT is `Sized`, if not every instance is.
    pub sized_if: Option<Term>,
    /// The type of its discriminant.
    pub discriminant: Term,
}

#[derive(Debug)]
pub struct Variant {
    pub fields: Vec<Field>,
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
    pub known: Option<Known>,
    pub is_auto: bool,
    /// It holds if its clauses do, and has no implementations.
    pub is_alias: bool,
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
    pub by_head: HashMap<TypeHead, Vec<Def>, Fast>,
    /// For a type parameter or an associated type.
    pub blanket: Vec<Def>,
}

/// The outermost part of a type, as far as impls can differ in it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TypeHead {
    pub kind: Kind,
    pub data: u32,
}

impl TypeHead {
    fn number(self) -> u32 {
        assert!(self.data < 1 << 19, "more than half a million definitions");
        self.data << 5 | self.kind as u32
    }
}

/// The parts of a `dyn` type. Its arguments are those of the principal trait without `Self`, then the types.
#[derive(Debug)]
pub struct DynShape {
    pub principal: Option<Def>,
    /// How many arguments the principal trait has without `Self`.
    pub args: usize,
    /// The associated types that are given. Those with parameters of their own cannot be.
    pub types: Vec<Def>,
    pub autos: Vec<Def>,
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
    Neg, NegOutput, Not, NotOutput, CStr, Future, FutureOutput, DynMetadata,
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

type Chunk<T> = Box<[OnceLock<T>]>;

/// Facts by number. The table grows without moving anything, so references into it stay valid.
struct Facts<T> {
    chunks: Box<[OnceLock<Chunk<T>>]>,
}

const CHUNK: usize = 1 << 12;

impl<T> Facts<T> {
    fn new() -> Self {
        Facts { chunks: (0..CHUNK).map(|_| OnceLock::new()).collect() }
    }

    #[inline]
    fn get(&self, number: u32, load: impl FnOnce() -> T) -> &T {
        let number = number as usize;
        let chunk = self.chunks[number / CHUNK].get_or_init(|| (0..CHUNK).map(|_| OnceLock::new()).collect());
        chunk[number % CHUNK].get_or_init(load)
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
    inherent: Facts<HashMap<Name, Vec<Member>, Fast>>,
    in_scope: Facts<Vec<Member>>,
    bounds: Facts<Vec<Clause>>,
    shapes: Facts<DynShape>,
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
            inherent: Facts::new(),
            in_scope: Facts::new(),
            bounds: Facts::new(),
            shapes: Facts::new(),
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
        }
    }

    pub fn known(&self, one: Known) -> Option<Def> {
        self.known[one as usize]
    }

    pub fn is(&self, item: Def, one: Known) -> bool {
        self.known(one) == Some(item)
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
        self.traits.get(of.0, || self.loader.a_trait(of))
    }

    pub fn implementation(&self, of: Def) -> &Impl {
        self.implementations.get(of.0, || self.loader.implementation(of))
    }

    pub fn impls(&self, of: Def) -> &Impls {
        self.impls.get(of.0, || self.loader.impls(of))
    }

    pub fn inherent(&self, head: TypeHead) -> &HashMap<Name, Vec<Member>, Fast> {
        self.inherent.get(head.number(), || self.loader.inherent(head))
    }

    pub fn in_scope(&self, lookup: Lookup) -> &[Member] {
        self.in_scope.get(lookup.0, || self.loader.in_scope(lookup))
    }

    pub fn bounds(&self, item: Def) -> &[Clause] {
        self.bounds.get(item.0, || self.loader.bounds(item))
    }

    pub fn shape(&self, dynamic: u32) -> &DynShape {
        self.shapes.get(dynamic, || self.loader.shape(dynamic))
    }
}
