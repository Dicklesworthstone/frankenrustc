//! Types, constants, trait references and goals as interned terms. Regions are erased (plan §11.3).

use frc_base::{Flags, Head, Interner, Term, View};

use crate::facts::{ParamKind, TypeHead};

/// The number of a definition. Whoever loads the facts hands them out.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Def(pub u32);

/// The number of an identifier.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Name(pub u32);

macro_rules! kinds {
    ($($(#[$doc:meta])* $name:ident,)*) => {
        /// What a term is.
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        #[repr(u8)]
        pub enum Kind { $($(#[$doc])* $name,)* }

        impl Kind {
            const ALL: &'static [Kind] = &[$(Kind::$name,)*];
        }
    };
}

kinds! {
    Bool,
    Char,
    Str,
    Never,
    /// The data is the width in bytes, and zero for `isize`.
    Int,
    Uint,
    Float,
    /// The data is a definition for this and the next six. The arguments are those for its generic parameters.
    Adt,
    Foreign,
    /// The argument is the type whose values the pattern restricts.
    Pattern,
    FnDef,
    /// The associated type of a trait for these arguments, as written. Normalization replaces it.
    Alias,
    /// The same after normalization, if this body knows nothing about it but its bounds.
    Rigid,
    Opaque,
    /// The data is 1 if it is mutable, as for pointers.
    Ref,
    Ptr,
    Slice,
    /// Element and length.
    Array,
    Tuple,
    /// The inputs and the output. The data tells ABI, safety and variadic functions apart. Zero is a safe Rust function.
    FnPtr,
    /// The data is the number of a [`crate::facts::DynShape`].
    Dyn,
    /// The data is the definition. The argument is its signature as a function pointer.
    Closure,
    /// An `async` block or the body of an `async` function. The data is the definition. The argument is its output.
    Coroutine,
    /// A generic parameter of the item, by its number.
    Param,
    /// The value of a constant. A small integer is its own number, and the loader hands out those from [`OTHER_VALUES`]
    /// on.
    /// Equal numbers are equal values.
    Value,
    /// Stands for all regions.
    Erased,
    /// Something in a written type that is to be inferred.
    Hole,
    /// An inference variable, by its number. The next two stand for a type of integers or floats.
    Var,
    IntVar,
    FloatVar,
    /// `Self: Trait<..>`. The data is the trait, the first argument is `Self`.
    Trait,
    /// `'static`. This and the next three are lifetimes. Only the terms of [`crate::exact`] have them: there, a reference
    /// has its lifetime behind its type, and a `dyn` type has one behind its arguments.
    Static,
    /// A lifetime that is a generic parameter of the item, by its number.
    Life,
    /// A lifetime of a `for<'a>`, see [`crate::exact::BOUND`].
    Late,
    /// A lifetime that is to be found out, by its number.
    Open,
}

impl Kind {
    pub fn of(view: &View<'_>) -> Kind {
        Kind::ALL[usize::from(view.kind())]
    }

    pub fn is_variable(self) -> bool {
        matches!(self, Kind::Var | Kind::IntVar | Kind::FloatVar)
    }

    pub fn is_integral(self) -> bool {
        matches!(self, Kind::Int | Kind::Uint | Kind::IntVar)
    }

    pub fn is_float(self) -> bool {
        matches!(self, Kind::Float | Kind::FloatVar)
    }

    pub fn is_lifetime(self) -> bool {
        matches!(self, Kind::Static | Kind::Life | Kind::Late | Kind::Open)
    }

    pub fn is_scalar(self) -> bool {
        self.is_integral()
            || self.is_float()
            || matches!(self, Kind::Bool | Kind::Char | Kind::Ptr | Kind::FnDef | Kind::FnPtr)
    }
}

/// The first number of a [`Kind::Value`] that is not itself the value.
pub const OTHER_VALUES: u32 = 1 << 31;

/// Mentions a [`Kind::Alias`]. Regions are erased, so their flag is free for this.
pub const ALIAS: Flags = Flags::REGION;

/// Mentions a lifetime that is no parameter and not `'static`. Nothing in Cortex has a term for an error, so that flag is
/// free as well.
pub const LOOSE: Flags = Flags::ERROR;

/// The interner with constructors for types.
pub struct Types<'s> {
    pub terms: Interner<'s>,
    pub common: Common,
}

/// Types without arguments that are needed all the time.
#[derive(Clone, Copy)]
pub struct Common {
    pub unit: Term,
    pub bool: Term,
    pub char: Term,
    pub str: Term,
    pub never: Term,
    pub usize: Term,
    pub u8: Term,
    pub i32: Term,
    pub f64: Term,
    pub erased: Term,
    /// The lifetime `'static`.
    pub forever: Term,
}

fn leaf(terms: &mut Interner<'_>, kind: Kind, data: u32) -> Term {
    let own = match kind {
        // A hole has the flag of parameters, because both stand for something to be put there.
        Kind::Param | Kind::Hole | Kind::Life => Flags::PARAM,
        Kind::Late | Kind::Open => LOOSE,
        Kind::Var | Kind::IntVar | Kind::FloatVar => Flags::INFER,
        _ => Flags::NONE,
    };
    terms.intern(Head { kind: kind as u8, data, own, depth: 0 }, &[])
}

impl<'s> Types<'s> {
    pub fn new(mut terms: Interner<'s>) -> Self {
        let mut one = |kind, data| leaf(&mut terms, kind, data);
        let common = Common {
            unit: one(Kind::Tuple, 0),
            bool: one(Kind::Bool, 0),
            char: one(Kind::Char, 0),
            str: one(Kind::Str, 0),
            never: one(Kind::Never, 0),
            usize: one(Kind::Uint, 0),
            u8: one(Kind::Uint, 1),
            i32: one(Kind::Int, 4),
            f64: one(Kind::Float, 8),
            erased: one(Kind::Erased, 0),
            forever: one(Kind::Static, 0),
        };
        Types { terms, common }
    }

    /// A term without arguments.
    #[inline]
    pub fn leaf(&mut self, kind: Kind, data: u32) -> Term {
        leaf(&mut self.terms, kind, data)
    }

    #[inline]
    pub fn make(&mut self, kind: Kind, data: u32, args: &[Term]) -> Term {
        let own = if kind == Kind::Alias { ALIAS } else { Flags::NONE };
        self.terms.intern(Head { kind: kind as u8, data, own, depth: 0 }, args)
    }

    #[inline]
    pub fn view(&self, term: Term) -> View<'_> {
        self.terms.view(term)
    }

    #[inline]
    pub fn kind(&self, term: Term) -> Kind {
        Kind::of(&self.view(term))
    }

    #[inline]
    pub fn data(&self, term: Term) -> u32 {
        self.view(term).data()
    }

    pub fn def(&self, term: Term) -> Def {
        Def(self.data(term))
    }

    #[inline]
    pub fn arg(&self, term: Term, n: usize) -> Term {
        self.view(term).arg(n).expect("a term of this kind has the argument")
    }

    pub fn args(&self, term: Term) -> Vec<Term> {
        self.view(term).args().collect()
    }

    #[inline]
    pub fn has(&self, term: Term, flags: Flags) -> bool {
        self.view(term).flags().has_any(flags)
    }

    /// Whether a leaf is anywhere in the term.
    pub fn mentions(&self, term: Term, kind: Kind, data: u32) -> bool {
        let view = self.view(term);
        Kind::of(&view) == kind && view.data() == data || view.args().any(|arg| self.mentions(arg, kind, data))
    }

    pub fn reference(&mut self, to: Term, mutable: bool) -> Term {
        self.make(Kind::Ref, u32::from(mutable), &[to])
    }

    pub fn pointer(&mut self, to: Term, mutable: bool) -> Term {
        self.make(Kind::Ptr, u32::from(mutable), &[to])
    }

    pub fn tuple(&mut self, parts: &[Term]) -> Term {
        self.make(Kind::Tuple, 0, parts)
    }

    /// The constant for the length of an array expression.
    pub fn length(&mut self, count: usize) -> Term {
        let count = u32::try_from(count).ok().filter(|&count| count < OTHER_VALUES);
        self.leaf(Kind::Value, count.expect("nobody writes two billion elements"))
    }

    /// The number that [`Types::length`] made a constant of.
    pub fn known_length(&self, count: Term) -> Option<usize> {
        let view = self.view(count);
        (Kind::of(&view) == Kind::Value && view.data() < OTHER_VALUES).then_some(view.data() as usize)
    }

    pub fn slice(&mut self, of: Term) -> Term {
        self.make(Kind::Slice, 0, &[of])
    }

    /// The outermost part of a type. Absent for a type that only blanket impls cover, and for variables.
    pub fn head(&self, ty: Term) -> Option<TypeHead> {
        let view = self.view(ty);
        let kind = Kind::of(&view);
        let data = match kind {
            Kind::Param | Kind::Alias | Kind::Rigid | Kind::Opaque | Kind::Hole => return None,
            Kind::Var | Kind::IntVar | Kind::FloatVar => return None,
            Kind::Tuple => view.len() as u32,
            Kind::Slice | Kind::Array | Kind::FnPtr => 0,
            _ => view.data(),
        };
        Some(TypeHead { kind, data })
    }

    /// The generic parameters as arguments for the item itself.
    pub fn identity(&mut self, params: &[ParamKind]) -> Vec<Term> {
        let all = params.iter().zip(0..).map(|(&kind, number)| match kind {
            ParamKind::Region => self.common.erased,
            ParamKind::Type | ParamKind::Const => self.leaf(Kind::Param, number),
        });
        all.collect()
    }

    /// Puts another term in the place of one, wherever it appears.
    pub fn exchange(&mut self, term: Term, old: Term, new: Term) -> Term {
        if term == old {
            return new;
        }
        let args = self.args(term);
        let changed: Vec<_> = args.iter().map(|&arg| self.exchange(arg, old, new)).collect();
        if changed == args { term } else { self.make(self.kind(term), self.data(term), &changed) }
    }

    /// Puts arguments in the place of the generic parameters. `args` may be longer than needed, never shorter.
    #[inline]
    pub fn instantiate(&mut self, term: Term, args: &[Term]) -> Term {
        let is_param = |kind| kind == Kind::Param as u8 || kind == Kind::Life as u8;
        self.terms.replace(term, Flags::PARAM, &mut |kind, data| is_param(kind).then(|| args[data as usize]))
    }
}
