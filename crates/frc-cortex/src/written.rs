//! The items of a crate as they are written: names are resolved, and nothing else is decided. The types in a body have the
//! same form.
//!
//! [`crate::read`] makes this from Scalpel's tree. Igor can also make it from rustc's HIR, as for spike K10 (plan §26.3).

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Index, IndexMut, Range};

use frc_base::Term;

use crate::facts::ParamKind;
use crate::types::{Def, Name};

/// Neighbours in an [`Arena`].
pub struct Many<T> {
    start: u32,
    end: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Many<T> {
    pub const NONE: Self = Many { start: 0, end: 0, of: PhantomData };

    pub fn is_empty(self) -> bool {
        self.start == self.end
    }

    /// Their places in the arena.
    pub fn places(self) -> Range<u32> {
        self.start..self.end
    }
}

impl<T> Clone for Many<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Many<T> {}

impl<T> fmt::Debug for Many<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}..{}", self.start, self.end)
    }
}

#[derive(Debug)]
pub struct Arena<T>(Vec<T>);

impl<T> Default for Arena<T> {
    fn default() -> Self {
        Arena(Vec::new())
    }
}

impl<T> Arena<T> {
    fn clear(&mut self) {
        self.0.clear();
    }

    pub fn add(&mut self, all: impl IntoIterator<Item = T>) -> Many<T> {
        let place = |all: &Vec<T>| u32::try_from(all.len()).expect("fewer than four billion parts");
        let start = place(&self.0);
        self.0.extend(all);
        Many { start, end: place(&self.0), of: PhantomData }
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl<T> Index<Many<T>> for Arena<T> {
    type Output = [T];

    #[inline]
    fn index(&self, many: Many<T>) -> &[T] {
        &self.0[many.start as usize..many.end as usize]
    }
}

impl<T> Index<u32> for Arena<T> {
    type Output = T;

    #[inline]
    fn index(&self, place: u32) -> &T {
        &self.0[place as usize]
    }
}

impl<T> IndexMut<u32> for Arena<T> {
    fn index_mut(&mut self, place: u32) -> &mut T {
        &mut self.0[place as usize]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TyId(pub u32);

/// A generic parameter where it is declared: its place in [`Written::params`]. Lifetimes of `for<'a>` are among them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ParamId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ItemId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lifetime {
    Static,
    /// One that is left out in the inputs of a function is a parameter of its own.
    Param(ParamId),
    /// That of a `dyn` type which is written without one.
    Default,
}

#[derive(Clone, Copy, Debug)]
pub enum Ty {
    /// Nothing is inside, as in `i32`.
    Leaf(Term),
    Param(ParamId),
    /// `Self` in an `impl` or in the definition of a type. In a trait it is a parameter.
    SelfType(Def),
    Adt(Def, Args),
    Alias(Def, Args),
    /// `<Of as Trait<..>>::Item<..>`.
    Projection {
        of: TyId,
        of_trait: Def,
        trait_args: Args,
        item: Def,
        args: Args,
    },
    /// `T::Item<..>`. The bounds of `T` say which trait is meant.
    Shorthand {
        of: TyId,
        item: Name,
        args: Args,
    },
    Ref(Lifetime, TyId, bool),
    Ptr(TyId, bool),
    Slice(TyId),
    Array(TyId, Const),
    Tuple(Many<TyId>),
    /// The inputs, then the output. The number is the data of [`crate::types::Kind::FnPtr`].
    /// The last ones are the lifetimes of its `for<'a>`, with those that are left out.
    FnPtr(Many<TyId>, u32, Many<Param>),
    Dyn(Many<Bound>, Lifetime),
    /// `_`. Like the next two that have this name, it is only in bodies.
    Hole,
    /// Nobody handles it yet, for this reason.
    Other(&'static str),
}

#[derive(Clone, Copy, Debug)]
pub enum Const {
    Param(ParamId),
    Value(Term),
    Hole,
    Other(&'static str),
}

/// What is written in angle brackets. Lifetimes come first.
#[derive(Clone, Copy, Debug)]
pub struct Args {
    pub list: Many<Arg>,
    pub constraints: Many<Constraint>,
    /// Whether all but the lifetimes is to be inferred, as in `Vec::new()`.
    pub is_open: bool,
}

impl Args {
    pub const NONE: Self = Args { list: Many::NONE, constraints: Many::NONE, is_open: false };
    pub const OPEN: Self = Args { is_open: true, ..Args::NONE };
}

#[derive(Clone, Copy, Debug)]
pub enum Arg {
    Lifetime(Lifetime),
    Type(TyId),
    Const(Const),
    Hole,
}

/// `Item<..> = u8` or `Item<..>: Debug`. `Fn(A) -> B` has one for its output.
#[derive(Clone, Copy, Debug)]
pub struct Constraint {
    pub item: Name,
    pub args: Args,
    pub says: Says,
}

#[derive(Clone, Copy, Debug)]
pub enum Says {
    Is(TyId),
    Has(Many<Bound>),
    Other(&'static str),
}

#[derive(Clone, Copy, Debug)]
pub enum Bound {
    /// The last ones are the lifetimes of its own `for<'a>`, with those that `Fn(&u8)` leaves out.
    Trait(Def, Args, Many<Param>),
    /// `?Sized`.
    Maybe(Def),
    Outlives(Lifetime),
    Other(&'static str),
}

#[derive(Clone, Copy, Debug)]
pub struct Param {
    /// For the `Self` of a trait, that of the trait.
    pub def: Def,
    pub kind: ParamKind,
    pub default: Option<Arg>,
    /// Of a constant.
    pub ty: Option<TyId>,
    /// Written as `impl Trait`, so nobody can say what it is.
    pub is_impl: bool,
}

/// A bound of a parameter, wherever it is written, or a clause behind `where`.
#[derive(Clone, Copy, Debug)]
pub struct Where {
    pub of: Bounded,
    pub bounds: Many<Bound>,
    /// The lifetimes of `for<'a>` in front of the type.
    pub binds: Many<Param>,
}

#[derive(Clone, Copy, Debug)]
pub enum Bounded {
    Type(TyId),
    Lifetime(Lifetime),
}

#[derive(Clone, Copy, Debug)]
pub struct Item {
    pub def: Def,
    /// Missing for an `impl`.
    pub name: Option<Name>,
    /// The `impl` or trait around it.
    pub parent: Option<ItemId>,
    /// Those of a trait begin with `Self`.
    pub params: Many<Param>,
    pub wheres: Many<Where>,
    pub kind: ItemKind,
}

#[derive(Clone, Copy, Debug)]
pub enum ItemKind {
    Function {
        /// The inputs, then the output.
        types: Many<TyId>,
        /// The data of [`crate::types::Kind::FnPtr`].
        sort: u32,
        has_body: bool,
        /// Whether the first input is `self`.
        is_method: bool,
    },
    /// With the fields of all variants.
    Adt {
        sort: AdtSort,
        fields: Many<TyId>,
        is_packed: bool,
        is_transparent: bool,
        /// The type of its discriminant.
        discriminant: Term,
    },
    Trait {
        supers: Many<Bound>,
        members: Many<Member>,
        is_auto: bool,
        is_unsafe: bool,
    },
    Impl {
        of_trait: Option<(Def, Args)>,
        ty: TyId,
        members: Many<Member>,
        is_negative: bool,
        is_unsafe: bool,
    },
    Const {
        ty: TyId,
        has_value: bool,
    },
    Static {
        ty: TyId,
        /// Neither `mut` nor `#[thread_local]`.
        is_shared: bool,
        is_foreign: bool,
    },
    /// What an alias stands for, or an associated type in an `impl`.
    Alias(TyId),
    /// An associated type in a trait.
    AssocType {
        bounds: Many<Bound>,
        default: Option<TyId>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AdtSort {
    Struct,
    Enum,
    Union,
}

/// Something in a trait or an `impl`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Member {
    pub name: Name,
    pub def: Def,
    pub kind: MemberKind,
    /// How many of its parameters are written as `impl Trait`.
    pub impls: u32,
    /// Only in a trait: whether an `impl` has to have it too.
    pub needed: Needed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemberKind {
    /// With a receiver.
    Method,
    Function,
    Const,
    Type,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Needed {
    Yes,
    /// At least one of all that say so.
    OneOf,
    No,
}

/// Where the declaration of a definition is.
#[derive(Clone, Copy, Debug)]
pub enum Place {
    Item(ItemId),
    Param(ItemId, ParamId),
}

#[derive(Default, Debug)]
pub struct Written {
    types: Vec<Ty>,
    pub lists: Arena<TyId>,
    pub args: Arena<Arg>,
    pub constraints: Arena<Constraint>,
    pub bounds: Arena<Bound>,
    pub params: Arena<Param>,
    pub wheres: Arena<Where>,
    pub members: Arena<Member>,
    pub items: Vec<Item>,
    /// By the number of the definition.
    places: Vec<Option<Place>>,
    /// These are the types in a body. Lifetimes are left out there, because they are found out later: each one is `'static`,
    /// and none is an argument.
    pub is_body: bool,
}

impl Written {
    /// For types in bodies, and no items.
    pub fn of_bodies() -> Self {
        Written { is_body: true, ..Written::default() }
    }

    /// Forgets all types of a body, for the next one.
    pub fn clear_types(&mut self) {
        self.types.clear();
        self.lists.clear();
        self.args.clear();
        self.constraints.clear();
        self.bounds.clear();
        self.params.clear();
    }

    pub fn add_type(&mut self, ty: Ty) -> TyId {
        self.types.push(ty);
        TyId(u32::try_from(self.types.len() - 1).expect("fewer than four billion types"))
    }

    #[inline]
    pub fn ty(&self, id: TyId) -> Ty {
        self.types[id.0 as usize]
    }

    #[inline]
    pub fn item(&self, id: ItemId) -> &Item {
        &self.items[id.0 as usize]
    }

    /// The caller adds the items around an item before it.
    pub fn add_item(&mut self, item: Item) -> ItemId {
        let id = ItemId(u32::try_from(self.items.len()).expect("fewer than four billion items"));
        for param in item.params.places() {
            let def = self.params[param].def;
            // The `Self` of a trait has the number of the trait, which is not the number of a parameter.
            if def != item.def {
                self.place(def, Place::Param(id, ParamId(param)));
            }
        }
        self.place(item.def, Place::Item(id));
        self.items.push(item);
        id
    }

    fn place(&mut self, def: Def, place: Place) {
        let number = def.0 as usize;
        if self.places.len() <= number {
            self.places.resize(number + 1, None);
        }
        self.places[number] = Some(place);
    }

    /// Where the definition is declared, if that is in this crate.
    #[inline]
    pub fn find(&self, def: Def) -> Option<Place> {
        self.places.get(def.0 as usize).copied().flatten()
    }
}
