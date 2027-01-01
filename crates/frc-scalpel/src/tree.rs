//! The syntax tree of a file: nodes of 12 bytes, each before its children (plan §9.3).
//!
//! A node knows the token that says most about it, such as the name of an item or the sign of an operator, and how many
//! nodes there are in its subtree. So its first child is the node behind it, and its next sibling comes `size` nodes later.
//! No node knows a place in the array, and a tree can be moved or copied without a change.
//!
//! Attributes and documentation are the first children of what they belong to, and a visibility follows them. What the
//! other children mean is said at each [`NodeKind`]. Brackets mean that a child can be missing.

use crate::token::{Kind, Tokens};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum NodeKind {
    /// Inner attributes, items.
    File,

    /// `/// text`, with [`INNER`] for `//! text`.
    Doc,
    /// `#[path]`: a [`Path`](NodeKind::Path), and then a [`Group`](NodeKind::Group), an expression or nothing. With
    /// [`INNER`] for `#![…]` and [`UNSAFE`] for `#[unsafe(…)]`.
    Attr,
    /// Brackets whose content only a macro or an attribute understands. The token is the opening one.
    Group,
    /// `pub`, and what stands in its brackets as a path. With [`IN`] for `pub(in path)`.
    Visibility,
    /// `impl(crate)` before a trait or `mut(crate)` before a field. A path, with [`IN`] as above.
    Restriction,
    /// `as name`, with the token of the name.
    Rename,
    /// `"C"` in `extern "C"`, or the word `extern` without a string behind it.
    Abi,

    // Items. The token is that of the name, if there is one, and else the word that says what it is.
    /// `extern crate name`, [`Rename`](NodeKind::Rename).
    ExternCrate,
    /// A [`UseTree`](NodeKind::UseTree).
    Use,
    /// [path], and then what the flags say: [`GLOB`] for `*`, [`NESTED`] for more trees in brackets, and else [rename].
    /// Without a path, [`GLOBAL`] says that there is a `::` before the bracket or the star.
    UseTree,
    /// Type, [expression]. With [`MUT`], [`SAFE`], [`UNSAFE`].
    Static,
    /// [Generics], type, [where], [expression], [where]. With [`DEFAULT`].
    Const,
    /// `const { … }` in the place of an item: a block.
    ConstItem,
    /// [ABI], [generics], parameters, [output], [where], [block]. With [`CONST`], [`ASYNC`], [`GEN`], [`SAFE`], [`UNSAFE`],
    /// [`DEFAULT`], [`FINAL`].
    Fn,
    /// Inner attributes, items. With [`LOADED`] if there are brackets, and [`UNSAFE`].
    Mod,
    /// `extern "C" { … }`: ABI, inner attributes, items. With [`UNSAFE`].
    ForeignMod,
    /// [Generics], [bounds], [where], [type], [where]. With [`DEFAULT`].
    TypeAlias,
    /// [Generics], [where], variants.
    Enum,
    /// Fields of the kind that the flags [`NAMED`] and [`TUPLE`] say, [expression].
    Variant,
    /// [Generics], [where], fields as for a variant, [where].
    Struct,
    /// [Generics], [where], fields.
    Union,
    /// [Restriction], type, [expression]. The token is the name or, in `struct A(u8)`, the first one of the type. With
    /// [`UNSAFE`].
    Field,
    /// [Restriction], [generics], [bounds], [where], inner attributes, items. With [`CONST`], [`UNSAFE`], [`AUTO`].
    Trait,
    /// [Generics], [bounds], [where]. With [`CONST`].
    TraitAlias,
    /// [Generics], [path, if there is [`OF_TRAIT`]], type, [where], inner attributes, items. With [`CONST`], [`UNSAFE`],
    /// [`DEFAULT`], [`NEGATIVE`].
    Impl,
    /// `path!(…)` everywhere: path, group. The token is the `!`. With [`MACRO_STATEMENT`] if it makes statements, as it does
    /// unless it is the value of a block.
    MacroCall,
    /// `macro_rules! name { … }`: a group.
    MacroRules,
    /// `macro name { … }` or `macro name(…) { … }`: one or two groups.
    MacroDef,

    // What belongs to signatures.
    /// Parameters between `<` and `>`.
    Generics,
    /// Bounds: lifetimes.
    LifetimeParam,
    /// [Bounds], [type].
    TypeParam,
    /// Type, [constant].
    ConstParam,
    /// Predicates.
    Where,
    /// `'a: 'b`: the lifetimes behind the `:`. The token is the first one.
    WhereLifetime,
    /// [Binder], type, bounds. The token is the `:`.
    WhereType,
    /// `for<'a>`: parameters.
    Binder,
    /// Lifetimes, trait bounds and `use<…>`.
    Bounds,
    /// [Binder], path. With [`MAYBE`], [`NEGATIVE`], [`CONST`], [`MAYBE_CONST`], [`ASYNC`], [`PAREN`].
    TraitBound,
    /// `use<'a, T>`: lifetimes and paths.
    UseBound,
    Lifetime,
    /// [Pattern], [type]. With [`NAMED`] if there is a pattern, [`TYPED`] if there is a type, [`CONST`].
    Param,
    /// `self`: [lifetime], [type]. With [`REF`], [`PIN`], [`MUT`], [`TYPED`].
    SelfParam,
    /// `-> type`.
    Output,

    /// Names with `::` between them. The token is the first name, and [`GLOBAL`] says that a `::` stands before it.
    ///
    /// Without [`SEGMENTS`] there are [`Node::count`] names, each two tokens after the one before, and a child is the
    /// arguments of the last one. With it, each name is a child. That is so if there are arguments before the last name.
    Path,
    /// A name and its [arguments].
    Segment,
    /// `<type as path>::path`: type, [path, if there is [`OF_TRAIT`]], path.
    QPath,
    /// `<…>`: lifetimes, types, constants, [`AssocArg`](NodeKind::AssocArg)s.
    Args,
    /// `(A, B) -> C`: types, [output]. In unstable syntax also parameters.
    ParenArgs,
    /// `(..)`.
    ElidedArgs,
    /// `Item = u8` or `Item: Copy`: [arguments], and then a type, constant or bounds.
    AssocArg,
    /// An expression in the place of a type.
    ConstArg,

    // Types. A path, a qualified path or a macro call can be one too.
    ParenType,
    TupleType,
    NeverType,
    InferType,
    /// Type. With [`MUT`].
    PtrType,
    /// [Lifetime], type. With [`MUT`], [`PIN`].
    RefType,
    SliceType,
    /// Type, expression.
    ArrayType,
    /// [Binder], [ABI], parameters, [output]. With [`SAFE`], [`UNSAFE`].
    FnType,
    /// Bounds without a node around them, as in the next one.
    ImplType,
    /// Bounds. With [`DYN`] if the word is there.
    DynType,
    /// `...` as the type of a parameter.
    VariadicType,
    /// `unsafe<'a> type`: binder, type.
    UnsafeBinder,

    // Patterns. A path, a qualified path, a literal, `-` before a literal or a macro call can be one too.
    WildPat,
    /// A name that may be bound: [pattern]. With [`REF`], [`REF_MUT`], [`PIN`] and [`MUT`].
    IdentPat,
    /// [Low], [high]. With [`LOW`], [`HIGH`], [`CLOSED`], and [`DOTS`] for `...`.
    RangePat,
    /// Pattern. With [`MUT`], [`PIN`].
    RefPat,
    ParenPat,
    TuplePat,
    SlicePat,
    /// `..`.
    RestPat,
    /// Patterns with `|` between them, or only before the first one.
    OrPat,
    /// Path, fields. With [`REST`].
    StructPat,
    /// Pattern. With [`SHORT`] there is none, and the flags of a name say how it is bound.
    FieldPat,
    /// Path, patterns.
    TupleStructPat,
    NeverPat,
    /// Pattern, expression.
    GuardPat,

    // Expressions. A path, a qualified path or a macro call can be one too. As a statement they have [`SEMI`] if a `;`
    // follows.
    /// A number, character, string, `true` or `false`.
    Literal,
    Paren,
    Tuple,
    Array,
    /// `[value; length]`.
    Repeat,
    /// [Label], [type], inner attributes, statements. With [`UNSAFE`], [`CONST`], [`TRY`], or [`ASYNC`] and [`GEN`] with
    /// [`MOVE`] and [`USE`].
    Block,
    Not,
    Neg,
    Deref,
    /// Expression. With [`MUT`], [`RAW`], [`PIN`].
    AddrOf,
    /// Two expressions. The token says what is done.
    Binary,
    /// `=`.
    Assign,
    /// `+=` and the like.
    AssignOp,
    /// Expression, type.
    Cast,
    /// [Low], [high]. With [`LOW`], [`HIGH`], [`CLOSED`].
    Range,
    /// `f(a)`: function, arguments.
    Call,
    /// `x.f(a)`: receiver, [`Args`](NodeKind::Args) if there is [`TURBOFISH`], arguments. The token is the name.
    MethodCall,
    /// The token is the name or number. In `x.0.1`, `0.1` is one token, and [`SECOND`] says that `1` is meant.
    FieldAccess,
    Index,
    Try,
    Await,
    /// `x.use`.
    UseValue,
    /// Expression, block, [block or if].
    If,
    /// [Label], expression, block.
    While,
    /// [Label], block.
    Loop,
    /// [Label], pattern, expression, block. With [`ASYNC`] for `for await`.
    For,
    Label,
    /// Expression, inner attributes, arms. With [`POSTFIX`] for `x.match`.
    Match,
    /// Pattern, [expression, if there is [`GUARD`]], [expression]. The last one is missing only after `!`.
    Arm,
    /// `let` in a condition: pattern, expression.
    Let,
    /// [Binder], parameters, [output], body. With [`MOVE`], [`USE`], [`ASYNC`], [`GEN`], [`CONST`], [`STATIC`].
    Closure,
    /// [Expression], also of the next ones.
    Return,
    /// [Label], [expression].
    Break,
    Continue,
    /// With [`POSTFIX`] for `x.yield`.
    Yield,
    Yeet,
    Become,
    /// Path, fields. With [`REST`] for `..` at the end, and with [`BASE`] an expression after it.
    StructLiteral,
    /// Expression, or none with [`SHORT`].
    FieldValue,
    /// `_`.
    Underscore,
    /// `k#name(…)`, which only macros of the library write. As an expression, there is one in it, and then [type]. But for
    /// `k#offset_of` and the type `k#field_of`, a type comes first, and the names behind it are read as an expression. The
    /// type `k#pattern_type` is another type and a [pattern], the type `k#gca` an expression, and the pattern `k#deref` a
    /// pattern.
    Internal,

    // Statements. Items and expressions can be one too.
    /// Pattern, [type], [expression], [block]. With [`TYPED`], [`INIT`], [`ELSE`], [`SUPER`].
    LetStatement,
    /// `;`.
    Empty,

    /// The body of a function that has not been read. The token is its `{`.
    Unread,
}

impl NodeKind {
    /// Whether it is always an item. A macro call can be something else.
    pub fn is_item(self) -> bool {
        (NodeKind::ExternCrate as u8..=NodeKind::MacroDef as u8).contains(&(self as u8)) && self != NodeKind::MacroCall
    }
}

pub const CONST: u16 = 1;
pub const ASYNC: u16 = 1 << 1;
pub const GEN: u16 = 1 << 2;
pub const UNSAFE: u16 = 1 << 3;
pub const SAFE: u16 = 1 << 4;
pub const DEFAULT: u16 = 1 << 5;
pub const FINAL: u16 = 1 << 6;
pub const MUT: u16 = 1 << 7;
pub const AUTO: u16 = 1 << 8;
pub const NEGATIVE: u16 = 1 << 9;
pub const OF_TRAIT: u16 = 1 << 10;
pub const LOADED: u16 = 1 << 11;
pub const NAMED: u16 = 1 << 11;
pub const TUPLE: u16 = 1 << 12;
pub const TYPED: u16 = 1 << 12;
pub const PIN: u16 = 1 << 13;

pub const INNER: u16 = 1;
pub const IN: u16 = 1;
pub const DYN: u16 = 1;

pub const GLOBAL: u16 = 1;
pub const GLOB: u16 = 1 << 1;
pub const NESTED: u16 = 1 << 2;
pub const SEGMENTS: u16 = 1 << 3;

pub const MAYBE: u16 = 1 << 4;
pub const MAYBE_CONST: u16 = 1 << 5;
pub const PAREN: u16 = 1 << 6;

pub const REF: u16 = 1;
pub const REF_MUT: u16 = 1 << 1;
pub const SHORT: u16 = 1 << 2;
pub const RAW: u16 = 1 << 2;
pub const REST: u16 = 1;
pub const BASE: u16 = 1 << 1;

pub const LOW: u16 = 1;
pub const HIGH: u16 = 1 << 1;
pub const CLOSED: u16 = 1 << 2;
pub const DOTS: u16 = 1 << 3;

pub const MOVE: u16 = 1 << 5;
pub const USE: u16 = 1 << 6;
pub const STATIC: u16 = 1 << 8;
pub const TRY: u16 = 1 << 8;
pub const POSTFIX: u16 = 1;
pub const TURBOFISH: u16 = 1;
pub const GUARD: u16 = 1;
pub const INIT: u16 = 1;
pub const ELSE: u16 = 1 << 1;
pub const SUPER: u16 = 1 << 2;

pub const MACRO_STATEMENT: u16 = 1;

/// A `;` follows the statement.
pub const SEMI: u16 = 1 << 14;
/// The node belongs to what is left of its token when the first sign is gone, as the second `&` of `&&x` does.
pub const SECOND: u16 = 1 << 15;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Node {
    pub kind: NodeKind,
    /// How many names a path has, up to 255. 0 for all others.
    pub count: u8,
    pub flags: u16,
    pub token: u32,
    /// How many nodes the subtree has, with this one.
    pub size: u32,
}

const _: () = assert!(size_of::<Node>() == 12);

impl Node {
    #[inline]
    pub fn has(&self, flag: u16) -> bool {
        self.flags & flag != 0
    }
}

/// The places of the children of a node, first to last.
pub fn children(nodes: &[Node], node: usize) -> impl Iterator<Item = usize> + '_ {
    let end = node + nodes[node].size as usize;
    let mut next = node + 1;
    std::iter::from_fn(move || {
        let child = (next < end).then_some(next)?;
        next += nodes[child].size as usize;
        Some(child)
    })
}

/// The children without attributes and documentation.
pub fn parts(nodes: &[Node], node: usize) -> impl Iterator<Item = usize> + '_ {
    children(nodes, node).filter(|&child| !matches!(nodes[child].kind, NodeKind::Attr | NodeKind::Doc))
}

/// A tree as text, one node in a line, for tests and for people.
pub fn dump(nodes: &[Node], tokens: &Tokens, text: &crate::text::Text) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    let mut ends: Vec<usize> = Vec::new();
    for (at, node) in nodes.iter().enumerate() {
        while ends.last().is_some_and(|&end| end <= at) {
            ends.pop();
        }
        let token = tokens.list[node.token as usize];
        let written = if token.kind == Kind::Eof { "" } else { tokens.text(text, node.token) };
        let written: String = written.chars().take(40).collect();
        _ = write!(out, "{:width$}{:?}", "", node.kind, width = ends.len() * 2);
        if node.flags != 0 {
            _ = write!(out, " {:#x}", node.flags);
        }
        if node.count != 0 {
            _ = write!(out, " x{}", node.count);
        }
        _ = writeln!(out, " {written:?}");
        ends.push(at + node.size as usize);
    }
    out
}
