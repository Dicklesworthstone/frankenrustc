//! A function body as type checking leaves it: every name is resolved, every expression has a type, and what the checker
//! added to an expression (dereferences, borrows, coercions) stands beside it.
//!
//! `rustc` makes an expression of its own out of each of these before it builds a body. [`Tree::view`] says what they
//! are without making them, as `compiler/rustc_mir_build/src/thir/cx/expr.rs` of Rust commit
//! 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0) decides it.

use crate::body::{Constant, Step, Ty, Variance};

macro_rules! numbers {
    ($($(#[$doc:meta])* $name:ident,)*) => { $(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(pub u32);

        impl $name {
            #[inline]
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
    StatementId,
    ArmId,
    /// A constant in a pattern.
    KnownId,
    /// A range in a pattern.
    IntervalId,
    /// A variable that the program declares.
    Var,
}

/// Some neighbours in one of the lists of a [`Tree`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct List {
    pub first: u32,
    pub len: u32,
}

impl List {
    #[inline]
    pub fn of<T>(self, all: &[T]) -> &[T] {
        &all[self.first as usize..][..self.len as usize]
    }

    #[inline]
    pub fn numbers(self) -> std::ops::Range<u32> {
        self.first..self.first + self.len
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

#[derive(Clone, Debug)]
pub struct Tree {
    pub exprs: Vec<Expr>,
    pub adjustments: Vec<Adjustment>,
    /// Arguments and elements.
    pub values: Vec<ExprId>,
    /// Fields of structs, by number, in the order in which the program wrote them.
    pub fields: Vec<(u32, ExprId)>,
    /// The types of all fields of a struct that takes some of them from another value.
    pub types: Vec<Ty>,
    pub blocks: Vec<Block>,
    pub statements: Vec<Statement>,
    pub arms: Vec<Arm>,
    pub pats: Vec<Pat>,
    pub pat_list: Vec<PatId>,
    pub pat_fields: Vec<(u32, PatId)>,
    pub knowns: Vec<Known>,
    pub intervals: Vec<Interval>,
    pub captures: Vec<Capture>,
    pub looks: Vec<Look>,
    pub capture_steps: Vec<CaptureStep>,
    /// Types that the program wrote, behind the patterns they belong to.
    pub written: Vec<Written>,
    /// How many variables there are, with those of functions around a closure that it mentions.
    pub vars: u32,
    /// What they are called, by numbers that mean something to [`crate::patterns::Values`].
    pub names: Vec<u32>,
    /// With the closure itself in front, if it is one.
    pub parameters: Vec<Parameter>,
    pub result: Ty,
    pub value: ExprId,
    /// Otherwise a constant or static, whose extended temporaries live forever.
    pub is_function: bool,
    pub checks_overflow: bool,
    /// `#![feature(unsized_fn_params)]`: a call may get a `[T]` or `dyn Trait` itself, out of a box.
    pub has_unsized_arguments: bool,
    /// What this closure captured, some of [`Tree::captures`]. The variables are those of the function around it.
    pub captured: List,
    /// The closure reads what it captured through a reference to itself.
    pub is_captured_by_reference: bool,
    /// What the compiler makes out of an `async` block, for instance. It can stop, go on later, or be dropped instead.
    pub is_coroutine: bool,
}

impl Default for Tree {
    fn default() -> Tree {
        Tree {
            exprs: Vec::new(),
            adjustments: Vec::new(),
            values: Vec::new(),
            fields: Vec::new(),
            types: Vec::new(),
            blocks: Vec::new(),
            statements: Vec::new(),
            arms: Vec::new(),
            pats: Vec::new(),
            pat_list: Vec::new(),
            pat_fields: Vec::new(),
            knowns: Vec::new(),
            intervals: Vec::new(),
            captures: Vec::new(),
            looks: Vec::new(),
            capture_steps: Vec::new(),
            written: Vec::new(),
            vars: 0,
            names: Vec::new(),
            parameters: Vec::new(),
            result: Ty(0),
            value: ExprId(0),
            is_function: true,
            checks_overflow: false,
            has_unsized_arguments: false,
            captured: List::default(),
            is_captured_by_reference: false,
            is_coroutine: false,
        }
    }
}

impl Tree {
    /// Makes room for another body.
    pub fn clear(&mut self) {
        self.exprs.clear();
        self.adjustments.clear();
        self.values.clear();
        self.fields.clear();
        self.types.clear();
        self.blocks.clear();
        self.statements.clear();
        self.arms.clear();
        self.pats.clear();
        self.pat_list.clear();
        self.pat_fields.clear();
        self.knowns.clear();
        self.intervals.clear();
        self.captures.clear();
        self.looks.clear();
        self.capture_steps.clear();
        self.written.clear();
        self.vars = 0;
        self.names.clear();
        self.parameters.clear();
        self.captured = List::default();
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Parameter {
    pub ty: Ty,
    pub pat: Option<PatId>,
}

/// The type of a pattern is compared with a written one.
#[derive(Clone, Copy, Debug)]
pub struct Written {
    /// The number of the type in the body.
    pub ty: u32,
    pub variance: Variance,
}

#[derive(Clone, Copy, Debug)]
pub struct Expr {
    pub kind: Kind,
    /// Before the adjustments.
    pub ty: Ty,
    /// Some of [`Tree::adjustments`], the innermost first.
    pub adjustments: List,
}

#[derive(Clone, Copy, Debug)]
pub struct Adjustment {
    pub kind: Adjust,
    /// The type behind it.
    pub ty: Ty,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Borrowing {
    Shared,
    Unique,
    /// See [`crate::body::Borrow::TwoPhase`].
    TwoPhase,
    /// See [`crate::body::Borrow::Captured`].
    Captured,
}

#[derive(Clone, Copy, Debug)]
pub enum Adjust {
    NeverToAny,
    Deref,
    /// Through `Deref` or `DerefMut`. The types are those of the reference to the value and of the one that comes back.
    Overloaded {
        callee: Constant,
        is_mutable: bool,
        argument: Ty,
        reference: Ty,
    },
    Borrow(Borrowing),
    RawBorrow(bool),
    /// The kind is the one of [`crate::body::Cast`].
    Pointer(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Operator {
    Add,
    Sub,
    Mul,
    /// These three return the result and whether it is wrong.
    AddFlagged,
    SubFlagged,
    MulFlagged,
    Div,
    Rem,
    BitXor,
    BitAnd,
    BitOr,
    Shl,
    Shr,
    Equal,
    Less,
    LessEqual,
    NotEqual,
    GreaterEqual,
    Greater,
    Not,
    Negate,
    /// The length of what a pointer to a slice points to.
    Metadata,
}

#[derive(Clone, Copy, Debug)]
pub enum Callee {
    /// A function that is known by its name. The number is the one of a type in the body, if the program wrote some of its
    /// arguments.
    Named(Constant, Option<u32>),
    Value(ExprId),
}

#[derive(Clone, Copy, Debug)]
pub enum Casting {
    /// The kind is the one of [`crate::body::Cast`].
    Plain(u8),
    /// Of an enum: the type of the discriminant, and how that is cast.
    Enum(u8, Ty),
    /// Only a coercion of the operand.
    Coercion,
}

#[derive(Clone, Copy, Debug)]
pub enum Kind {
    /// A literal, function, constant or constant parameter, with the number of the type that the program wrote for it.
    Constant(Constant, Option<u32>),
    /// The value of a `static`: the constant is its address, and the type is the one of the address.
    Static(Constant, Ty),
    ThreadLocal(Ty),
    Variable(Var),
    Call(Callee, List),
    /// `f(a, b)` through one of the `Fn` traits. The type is the one of the tuple of the arguments.
    CallValue {
        callee: Constant,
        on: ExprId,
        arguments: List,
        tuple: Ty,
    },
    /// `a[b]` or `*a` through a trait: a call that returns a reference of this type.
    Overloaded {
        callee: Constant,
        arguments: List,
        reference: Ty,
    },
    /// Stores a value behind a pointer and drops nothing there, as `write_via_move` does.
    Write {
        pointer: ExprId,
        value: ExprId,
        /// For `write_box_via_move`, the fields in the box that lead to the value. Then the box is the result.
        fields: Option<(Step, Step)>,
    },
    /// A struct or a variant, with the number of the type that the program wrote.
    Struct {
        variant: u32,
        /// Some of [`Tree::fields`].
        fields: List,
        base: Option<ExprId>,
        /// Of all fields, if there is a base. Some of [`Tree::types`].
        types: List,
        written: Option<u32>,
        is_union: bool,
        /// Whether `&` in its fields makes something live as long as the whole. `Self::Variant(&f())` does not, for
        /// instance.
        extends: bool,
    },
    Tuple(List),
    Array(List),
    Repeat {
        value: ExprId,
        /// How many elements the array has, unless that depends on parameters.
        len: Option<u64>,
    },
    Unary(Operator, ExprId),
    Binary(Operator, ExprId, ExprId),
    /// `offset_of!(T, a.b)`: the offset of `a`, and that of `b` in it. The program did not write them as expressions, so
    /// they are no scopes.
    AddOffsets(ExprId, ExprId),
    /// `*a` without a trait.
    Deref(ExprId),
    /// `&&` or `||`.
    Logical {
        is_and: bool,
        left: ExprId,
        right: ExprId,
    },
    Assign(ExprId, ExprId),
    AssignOperator(Operator, ExprId, ExprId),
    /// The number is the one of the type in the body, if the program wrote regions in it.
    Cast(Casting, ExprId, Option<u32>),
    /// An expression whose temporaries end with it.
    Group(ExprId),
    Borrow(Borrowing, ExprId),
    RawBorrow(bool, ExprId),
    /// Only in conditions and guards.
    Let(PatId, ExprId),
    If {
        condition: ExprId,
        then: ExprId,
        otherwise: Option<ExprId>,
        /// Since edition 2024, temporaries of the condition end before `else`.
        ends_early: bool,
    },
    Loop(BlockId),
    Match {
        value: ExprId,
        /// Some of [`Tree::arms`].
        arms: List,
        /// The program did not write the arms, as for `?`, so one that nothing reaches is no news.
        is_quiet: bool,
    },
    Block(BlockId),
    /// The variant is that of an enum, which only [`std::mem::offset_of`] and captured places name.
    Field(ExprId, u32),
    Index(ExprId, ExprId),
    /// Out of a loop or a labelled block.
    Break(ExprId, Option<ExprId>),
    Continue(ExprId),
    Return(Option<ExprId>),
    /// The coroutine stops and hands out the value. The value of this is what it gets when it goes on.
    Yield(ExprId),
    /// Also for coroutines, and for closures that return some.
    Closure {
        /// See [`crate::body::Value::Closure`].
        body: u32,
        /// Some of [`Tree::captures`].
        captures: List,
        /// Places that the closure only looks at. Some of [`Tree::looks`].
        looks: List,
    },
}

/// A place that a closure captures, seen from outside or inside.
#[derive(Clone, Copy, Debug)]
pub struct Capture {
    pub var: Var,
    /// Some of [`Tree::capture_steps`].
    pub steps: List,
    /// The type of the place.
    pub ty: Ty,
    /// How it is borrowed, and the type of the reference.
    pub borrow: Option<(Borrowing, Ty)>,
    pub is_mutable: bool,
}

/// A closure matches on a place without using anything of it.
#[derive(Clone, Copy, Debug)]
pub struct Look {
    pub var: Var,
    pub steps: List,
    pub is_let: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CaptureStep {
    Deref,
    /// The variant is that of an enum.
    Field {
        variant: Option<u32>,
        field: u32,
        ty: Ty,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct Block {
    /// Some of [`Tree::statements`].
    pub statements: List,
    pub value: Option<ExprId>,
    /// Something breaks out of it.
    pub is_target: bool,
    /// Since edition 2024, temporaries of the value at the end do not outlive the block.
    pub ends_early: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Statement {
    Expr(ExprId),
    Let {
        pat: PatId,
        value: Option<ExprId>,
        otherwise: Option<BlockId>,
        /// `super let`: the variable lives as long as the value of the block.
        is_super: bool,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
}

#[derive(Clone, Copy, Debug)]
pub struct Pat {
    pub kind: PatKind,
    /// Of the values that it matches.
    pub ty: Ty,
    /// Some of [`Tree::written`].
    pub written: List,
}

/// A value to compare with. For [`Compare::Str`] and [`Compare::Bytes`], the constant is a reference to it.
#[derive(Clone, Copy, Debug)]
pub struct Known {
    pub constant: Constant,
    /// Of an integer, a `char` or a `bool`. For [`Compare::Bytes`], how many elements there are.
    pub bits: u128,
    /// Has the order of the values of the type, also for floating-point numbers. For [`Compare::Bytes`], how many bytes
    /// there are.
    pub order: u128,
}

/// Some neighbouring values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Interval {
    /// The ends that the program wrote.
    pub ends: [Option<Constant>; 2],
    /// See [`Known::order`]. An end that is not written is that of the type, for floating-point numbers an infinity.
    pub order: [u128; 2],
    /// The last value belongs to it.
    pub is_closed: bool,
    /// All values belong to it, so there is nothing to test.
    pub is_everything: bool,
}

impl Interval {
    pub fn contains(&self, order: u128) -> bool {
        self.order[0] <= order && self.reaches(order)
    }

    pub fn overlaps(&self, other: &Interval) -> bool {
        self.reaches(other.order[0]) && other.reaches(self.order[0])
    }

    fn reaches(&self, order: u128) -> bool {
        order < self.order[1] || order == self.order[1] && self.is_closed
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Compare {
    Bool,
    /// Also for `char`.
    Integer,
    Float,
    Str,
    /// The elements of an array or slice, all at once.
    Bytes,
    /// With `==` for a type of the compiler.
    Other,
}

#[derive(Clone, Copy, Debug)]
pub enum PatKind {
    Wild,
    Never,
    Bind {
        var: Var,
        /// Of the variable.
        ty: Ty,
        is_mutable: bool,
        /// By reference, and how.
        by_reference: Option<Borrowing>,
        /// The program says `ref`. Otherwise the type of the value decides.
        is_written_by_reference: bool,
        /// Alternatives may declare the same variable again.
        is_first: bool,
        inner: Option<PatId>,
    },
    /// Some of [`Tree::pat_fields`].
    Variant(u32, List),
    Fields(List),
    Deref {
        inner: PatId,
        /// The program says `&`. Otherwise the type of the value decides.
        is_written: bool,
    },
    Constant(Compare, KnownId),
    Range(IntervalId),
    /// Of an array or slice: some of [`Tree::pat_list`] in front of `..`, what is in the middle, and those behind.
    Slice {
        before: List,
        middle: Option<Option<PatId>>,
        after: List,
        /// A constant, whose elements are compared all at once, as [`Compare::Bytes`].
        whole: Option<KnownId>,
    },
    /// Some of [`Tree::pat_list`].
    Or(List),
}

/// An expression at one stage: alone, or with some of its adjustments, or with everything that ends with it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Node {
    pub expr: ExprId,
    stage: u16,
}

/// What an expression is at one stage.
#[derive(Clone, Copy, Debug)]
pub enum View {
    /// The expression with everything that ends with it.
    Scope(Node),
    NeverToAny(Node),
    Deref(Node),
    Borrow(Borrowing, Node),
    RawBorrow(bool, Node),
    Pointer(u8, Node),
    /// The call that dereferences something.
    CallDeref(Constant, Node),
    /// The call behind [`Kind::Overloaded`].
    CallPlace(Constant, List),
    /// The value has to be of a type that the program wrote.
    Ascribed(u32, Node),
    /// The address of a `static`.
    Address(Constant),
    /// The address of a thread-local variable.
    ThreadLocal,
    /// The arguments of [`Kind::CallValue`].
    Arguments(List),
    Is(Kind),
}

/// Three stages for each adjustment, three for the expression itself.
const STAGES: u16 = 3;
const SCOPE: u16 = u16::MAX;

impl Node {
    #[inline]
    pub fn of(expr: ExprId) -> Node {
        Node { expr, stage: SCOPE }
    }

    /// The expression without its adjustments.
    #[inline]
    pub fn bare(expr: ExprId) -> Node {
        Node { expr, stage: 0 }
    }

    /// Something that belongs to an expression and is not one that the program wrote.
    #[inline]
    pub fn inside(self) -> Node {
        Node { stage: self.stage + 1, ..self }
    }

    #[inline]
    fn level(self) -> usize {
        (self.stage / STAGES) as usize
    }

    #[inline]
    fn below(self) -> Node {
        Node { stage: (self.stage / STAGES - 1) * STAGES, ..self }
    }
}

/// So many adjustments can stand beside one expression.
pub const MOST_ADJUSTMENTS: usize = (SCOPE / STAGES) as usize - 2;

impl Tree {
    #[inline]
    pub fn expr(&self, id: ExprId) -> &Expr {
        &self.exprs[id.index()]
    }

    #[inline]
    pub fn pat(&self, id: PatId) -> &Pat {
        &self.pats[id.index()]
    }

    /// The type of an expression with all its adjustments.
    #[inline]
    pub fn type_of(&self, id: ExprId) -> Ty {
        let expr = self.expr(id);
        expr.adjustments.of(&self.adjustments).last().map_or(expr.ty, |last| last.ty)
    }

    #[inline]
    pub fn view(&self, node: Node) -> View {
        let expr = self.expr(node.expr);
        if node.stage == SCOPE {
            return View::Scope(Node { stage: expr.adjustments.len as u16 * STAGES, ..node });
        }
        if node.stage >= STAGES {
            let adjustment = &expr.adjustments.of(&self.adjustments)[node.level() - 1];
            let below = node.below();
            return match adjustment.kind {
                Adjust::NeverToAny => View::NeverToAny(below),
                Adjust::Deref => View::Deref(below),
                Adjust::Overloaded { callee, is_mutable, .. } => match node.stage % STAGES {
                    0 => View::Deref(node.inside()),
                    1 => View::CallDeref(callee, node.inside()),
                    _ => View::Borrow(if is_mutable { Borrowing::Unique } else { Borrowing::Shared }, below),
                },
                Adjust::Borrow(kind) => View::Borrow(kind, below),
                Adjust::RawBorrow(is_mutable) => View::RawBorrow(is_mutable, below),
                Adjust::Pointer(kind) => View::Pointer(kind, below),
            };
        }
        match (expr.kind, node.stage) {
            (Kind::Static(..) | Kind::ThreadLocal(_) | Kind::Overloaded { .. }, 0) => View::Deref(node.inside()),
            (Kind::Static(constant, _), _) => View::Address(constant),
            (Kind::ThreadLocal(_), _) => View::ThreadLocal,
            (Kind::Overloaded { callee, arguments, .. }, _) => View::CallPlace(callee, arguments),
            (Kind::Cast(_, _, Some(written)), 0) => View::Ascribed(written, node.inside()),
            (Kind::CallValue { arguments, .. }, 1) => View::Arguments(arguments),
            (kind, _) => View::Is(kind),
        }
    }

    #[inline]
    pub fn type_at(&self, node: Node) -> Ty {
        let expr = self.expr(node.expr);
        if node.stage == SCOPE {
            return self.type_of(node.expr);
        }
        if node.stage >= STAGES {
            let adjustment = &expr.adjustments.of(&self.adjustments)[node.level() - 1];
            return match (adjustment.kind, node.stage % STAGES) {
                (Adjust::Overloaded { reference, .. }, 1) => reference,
                (Adjust::Overloaded { argument, .. }, 2) => argument,
                _ => adjustment.ty,
            };
        }
        match (expr.kind, node.stage) {
            (Kind::Static(_, address) | Kind::ThreadLocal(address), 1) => address,
            (Kind::Overloaded { reference, .. }, 1) => reference,
            (Kind::CallValue { tuple, .. }, 1) => tuple,
            _ => expr.ty,
        }
    }
}
