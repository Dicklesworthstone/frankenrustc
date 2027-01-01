//! A function body after name resolution and before type checking.
//!
//! Paths that begin with an item say which item they mean. In `Vec::new` and `x.len()` the last name is still open, since
//! only the types decide it. Types are as written, with a `Hole` for everything that is to be inferred.

use frc_base::Term;

use crate::facts::{Clause, Lookup, Skips};
use crate::types::{Def, Name};

macro_rules! numbers {
    ($($(#[$doc:meta])* $name:ident,)*) => { $(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub struct $name(pub u32);

        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    )* };
}

numbers! {
    ExprId,
    PatId,
    BlockId,
    /// A local variable.
    Local,
    /// A loop or labelled block that `break` can leave.
    Target,
}

#[derive(Clone, PartialEq, Debug, Default)]
pub struct Tree {
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    pub blocks: Vec<Block>,
    pub locals: u32,
    pub targets: u32,
}

/// A body with everything that comes from its item.
#[derive(Debug)]
pub struct Body {
    pub tree: Tree,
    /// The module and those around it, for private items.
    pub modules: Vec<Def>,
    /// Everything that the clauses in scope imply, including `Self: Trait` inside of a trait.
    pub environment: Vec<Clause>,
    /// Clauses in scope that mention no parameter. They count only if nothing else answers, because the implementation that
    /// makes one true says more.
    pub last_resort: Vec<Clause>,
    /// Opaque types that this body defines.
    pub defines: Vec<Def>,
    pub params: Vec<(PatId, Term)>,
    /// The return type, or the type of the constant.
    pub output: Term,
    pub value: ExprId,
    /// The function or constant that the body belongs to.
    pub item: Def,
    /// Otherwise it is the value of a constant, and `return` has no meaning.
    pub is_function: bool,
    /// Whether the crate has the feature that lets parameters be without a size.
    pub has_unsized_params: bool,
}

/// An item that a path names, with the arguments that are written or left out. Those of outer items come first.
#[derive(Clone, PartialEq, Debug)]
pub struct Named {
    pub def: Def,
    /// One for each generic parameter. A hole for each that is to be inferred.
    pub args: Vec<Term>,
}

#[derive(Clone, PartialEq, Debug)]
pub enum Path {
    Local(Local),
    /// A function, or a constructor used as one.
    Function(Named),
    Value(Named),
    Static(Def),
    /// A constant generic parameter, by its type.
    Param(Term),
    /// The value of a unit struct or variant, by its type.
    Unit(Term),
    /// `Type::name`, with the arguments behind the name if there are any.
    Member {
        of: Term,
        name: Name,
        args: Vec<Term>,
        lookup: Lookup,
    },
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Literal {
    Bool,
    Char,
    Str,
    /// With the length.
    Bytes(Term),
    CStr,
    /// With its type if there is a suffix.
    Int(Option<Term>),
    Float(Option<Term>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitXor,
    BitAnd,
    BitOr,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unary {
    Deref,
    Not,
    Neg,
}

/// The variant of a struct pattern or a struct expression: the written type, and the number of the variant.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Shape {
    pub ty: Term,
    pub variant: u32,
}

#[derive(Clone, PartialEq, Debug)]
pub enum Expr {
    Literal(Literal),
    Path(Path),
    Array(Vec<ExprId>),
    Repeat(ExprId, Term),
    Tuple(Vec<ExprId>),
    Call(ExprId, Vec<ExprId>),
    /// The arguments are the generic ones behind the name, if there are any.
    Method {
        on: ExprId,
        name: Name,
        args: Vec<Term>,
        inputs: Vec<ExprId>,
        lookup: Lookup,
        /// Whether the edition of the call is so old that traits with this mark are not found.
        skips: Skips,
    },
    Binary(Binary, ExprId, ExprId),
    AssignOp(Binary, ExprId, ExprId),
    Assign(ExprId, ExprId),
    Unary(Unary, ExprId),
    Cast(ExprId, Term),
    /// `&` or `&mut`.
    Borrow(ExprId, bool),
    /// `&raw const` or `&raw mut`.
    RawBorrow(ExprId, bool),
    /// Pattern, scrutinee, written type.
    Let(PatId, ExprId, Option<Term>),
    If(ExprId, ExprId, Option<ExprId>),
    /// Only a `loop` may have a value, and not `while` and `for`.
    Loop {
        body: BlockId,
        target: Target,
        has_value: bool,
    },
    Match {
        on: ExprId,
        arms: Vec<Arm>,
    },
    Block(BlockId, Option<Target>),
    /// The number counts for tuples.
    Field(ExprId, Name, u32),
    Index(ExprId, ExprId),
    /// Fields by number, and what the others are taken from.
    Struct {
        shape: Shape,
        fields: Vec<(u32, ExprId)>,
        base: Option<ExprId>,
    },
    Break(Target, Option<ExprId>),
    Continue,
    Return(Option<ExprId>),
    /// An expression that only ends the life of temporaries.
    Group(ExprId),
    /// `const { .. }`
    Const(ExprId),
    Closure(Box<Closure>),
    /// `offset_of!` for a type, and the way to the field. The numbers count for tuples.
    OffsetOf(Term, Vec<(Name, u32)>),
    /// `yield ()`, a part of `.await`.
    Yield(ExprId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClosureKind {
    Closure,
    AsyncBlock,
    /// The body of an `async` function.
    AsyncFunction,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Closure {
    pub def: Def,
    pub kind: ClosureKind,
    /// With their written types.
    pub params: Vec<(PatId, Term)>,
    pub output: Term,
    pub value: ExprId,
    /// Whether it mentions a variable from outside.
    pub is_capturing: bool,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Statement {
    Let {
        pat: PatId,
        ty: Option<Term>,
        value: Option<ExprId>,
        otherwise: Option<BlockId>,
        /// It is the first part of an assignment such as `(a, b) = both;`.
        is_assignment: bool,
    },
    /// Without a semicolon behind it.
    Unit(ExprId),
    /// With one.
    Expr(ExprId),
}

#[derive(Clone, PartialEq, Debug)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub value: Option<ExprId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Binding {
    /// By value unless a reference around it decides otherwise.
    Move,
    /// `mut x`
    MoveMut,
    Ref,
    RefMut,
}

/// One end of a range pattern.
#[derive(Clone, PartialEq, Debug)]
pub enum End {
    /// Whether there is a minus sign before it.
    Literal(Literal, bool),
    Path(Path),
}

#[derive(Clone, PartialEq, Debug)]
pub enum Pat {
    Wild,
    Never,
    /// Several of them in alternatives may bind the same variable.
    Bind {
        local: Local,
        mode: Binding,
        inner: Option<PatId>,
    },
    /// Fields by number, and whether there is `..` for the others.
    Fields {
        shape: Shape,
        fields: Vec<(u32, PatId)>,
        is_open: bool,
    },
    Path(Path),
    /// The gap is the place of `..`.
    Tuple {
        parts: Vec<PatId>,
        gap: Option<usize>,
    },
    Ref(PatId, bool),
    /// Whether there is a minus sign before it.
    Literal(Literal, bool),
    /// Both ends.
    Range([Option<End>; 2]),
    /// What is between: nothing, `..`, or a pattern for the rest.
    Slice {
        before: Vec<PatId>,
        middle: Option<Option<PatId>>,
        after: Vec<PatId>,
    },
    Or(Vec<PatId>),
}
