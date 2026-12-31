//! The parser (plan §9.3): from the tokens of a file to its [`tree`](crate::tree).
//!
//! It follows the parser of rustc decision by decision (`rustc_parse/src/parser/mod.rs` and its neighbours at 6f5af70d5,
//! MIT or Apache-2.0), but knows none of its ways to go on after an error. A token that does not fit ends the parse, and
//! the file goes to rustc. So does the little unstable syntax that is not known here ([`Why::Unknown`]). Other unstable
//! syntax is parsed and noted, because the standard library uses it, and whether the crate may use it is not a question
//! for a parser.
//!
//! Tokens can also come from a macro. What a `$x` stood for is a group then, and stays one thing whatever is around it:
//! `$a * 2` with `1 + 1` is `(1 + 1) * 2`. In such groups, and in what a macro is called with, rustc does not guess what a
//! wrong text was meant to be, so that a part of it that fits just ends there ([`Parser::recovers`]).
//!
//! What rustc finds wrong with the finished tree is not found here, such as a function without a body outside of a trait
//! (see `rustc_ast_passes/src/ast_validation.rs`).

mod expr;
mod item;
pub mod meta;
mod pat;
mod path;
mod ty;

use std::ops::Range;

use crate::lex::{Edition, hash_of};
use crate::text::Text;
use crate::token::{Fragment, Kind, Token, Tokens, View, Word};
use crate::tree::{Node, NodeKind, SECOND};

/// Why a parse ended before its end.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// The token does not fit.
    Token,
    /// Unstable syntax that this parser does not know, such as `reuse a::b;` and `k#name`.
    Unknown,
    /// Brackets and signs inside of each other, more than [`DEEPEST`]. rustc has no limit, but takes its time.
    Depth,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stop {
    pub why: Why,
    pub token: u32,
}

pub type Parsed<T = ()> = Result<T, Stop>;

/// Unstable syntax, by the name of the feature that allows it.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Gate {
    AssociatedConstEquality,
    AsyncForLoop,
    AsyncTraitBounds,
    AutoTraits,
    CfgCTypes,
    CfgContractChecks,
    CfgOverflowChecks,
    CfgRelocationModel,
    CfgSanitize,
    CfgSanitizerCfi,
    CfgTargetCompact,
    CfgTargetHasAtomic,
    CfgTargetHasReliableF16F128,
    CfgTargetHasReliableF16b,
    CfgTargetHasThreads,
    CfgTargetObjectFormat,
    CfgTargetThreadLocal,
    CfgUbChecks,
    CfgVersion,
    ClosureLifetimeBinder,
    ConstBlockItems,
    ConstClosures,
    ConstTraitImpl,
    Coroutines,
    DeclMacro,
    DefaultFieldValues,
    ErgonomicClones,
    ExplicitTailCalls,
    FinalAssociatedFunctions,
    FmtDebug,
    FunctionArgConstGenerics,
    GenBlocks,
    GenericConstItems,
    GcaMinConstItems,
    GuardPatterns,
    ImplRestriction,
    InternalSyntax,
    MacroGuardMatcher,
    MacroMetavarExpr,
    MacroMetavarExprConcat,
    MinSpecialization,
    MoreQualifiedPaths,
    MutRef,
    MutRestriction,
    NamedFnTraitParameters,
    NegativeBounds,
    NegativeImpls,
    NeverPatterns,
    PinErgonomics,
    PostfixMatch,
    ReturnTypeNotation,
    Specialization,
    SuperLet,
    TraitAlias,
    TryBlocks,
    TryBlocksHeterogeneous,
    UnnamedEnumVariants,
    UnsafeBinders,
    UnsafeFields,
    WhereClauseAttrs,
    YeetExpr,
    YieldExpr,
}

impl Gate {
    /// Whether only what is left after expansion counts. For the others, a condition that takes the code away is no excuse.
    pub fn is_late(self) -> bool {
        use Gate::{AutoTraits, DeclMacro, MinSpecialization, NegativeImpls, Specialization, TraitAlias, TryBlocks};
        matches!(
            self,
            AutoTraits | DeclMacro | MinSpecialization | NegativeImpls | Specialization | TraitAlias | TryBlocks
        )
    }

    /// Whether the features of a crate allow this, if it has those that `has` knows. Some are a part of others.
    pub fn is_allowed(self, mut has: impl FnMut(Gate) -> bool) -> bool {
        let others: &[Gate] = match self {
            Gate::AssociatedConstEquality => return has(Gate::GcaMinConstItems),
            Gate::MinSpecialization => &[Gate::Specialization],
            Gate::YieldExpr => &[Gate::Coroutines, Gate::GenBlocks],
            _ => &[],
        };
        has(self) || others.iter().any(|&other| has(other))
    }

    /// The name in `#![feature(…)]`.
    pub fn feature(self) -> String {
        let mut name = String::new();
        for letter in format!("{self:?}").chars() {
            if letter.is_uppercase() && !name.is_empty() {
                name.push('_');
            }
            name.extend(letter.to_lowercase());
        }
        name
    }
}

/// Something parsed.
#[derive(Default)]
pub struct Tree {
    pub nodes: Vec<Node>,
    /// Where unstable syntax starts, in the order in which it was understood.
    pub gates: Vec<(Gate, u32)>,
}

/// How deep the parser goes. One level needs up to 1.5 KB of stack.
pub const DEEPEST: u32 = 1000;

/// Parses a file. With `bodies`, also what is in its functions. Else each body is one [`NodeKind::Unread`], and [`body`]
/// parses it.
pub fn file(text: &Text, tokens: &Tokens, edition: Edition, bodies: bool) -> Parsed<Tree> {
    // A tree has about half as many nodes as the file has tokens.
    let memory = Tree { nodes: Vec::with_capacity(tokens.list.len() / 2), gates: Vec::new() };
    let mut parser = Parser::new(tokens.view(text), edition, 0, memory);
    parser.bodies = bodies;
    let file = parser.open(NodeKind::File, 0);
    parser.inner_attributes()?;
    while parser.kind != Kind::Eof {
        parser.item(item::Place::Module)?;
    }
    parser.close(file);
    Ok(parser.tree)
}

/// Parses the body of a function that starts at this `{`, as [`file`] would have done.
pub fn body(text: &Text, tokens: &Tokens, edition: Edition, brace: u32) -> Parsed<Tree> {
    let size = tokens.partner(brace) - brace;
    let memory = Tree { nodes: Vec::with_capacity(size as usize / 2), gates: Vec::new() };
    let mut parser = Parser::new(tokens.view(text), edition, brace, memory);
    parser.block_expr()?;
    Ok(parser.tree)
}

/// Where a macro is called, which decides what its result is read as.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Slot {
    Items,
    TraitItems,
    ImplItems,
    ForeignItems,
    Statements,
    Expr,
    /// An expression where there can also be none, such as an argument that `#[cfg]` can take away. That is for procedural
    /// macros. One with rules has to make an expression there, so this is [`Slot::Expr`] for it.
    MaybeExpr,
    Type,
    Pattern,
}

/// Parses what a macro made for a call in this place, up to the [`Kind::Eof`] at the end. The result has no root: each item
/// or statement is a tree of its own, one behind the other. After `parse_ast_fragment` in `rustc_expand/src/expand.rs`
/// and `ParserAnyMacro::make` in `rustc_expand/src/mbe/macro_rules.rs` at 6f5af70d5 (MIT or Apache-2.0).
pub fn made(tokens: View, slot: Slot) -> Parsed<Tree> {
    let memory = Tree { nodes: Vec::with_capacity(tokens.list.len() / 2), gates: Vec::new() };
    // Each token has its own edition here.
    let mut parser = Parser::new(tokens, Edition::E2024, 0, memory);
    let place = match slot {
        Slot::TraitItems => item::Place::Trait,
        Slot::ImplItems => item::Place::Impl,
        Slot::ForeignItems => item::Place::Foreign,
        _ => item::Place::Module,
    };
    match slot {
        Slot::Items | Slot::TraitItems | Slot::ImplItems | Slot::ForeignItems => {
            while parser.kind != Kind::Eof {
                parser.item(place)?;
            }
        }
        Slot::Statements => {
            while parser.kind != Kind::Eof {
                parser.statement()?;
            }
        }
        Slot::Expr => {
            parser.expr()?;
            // `macro_rules! a { () => { b(); } }` can be called for a value. rustc has a lint for it.
            parser.eat(Kind::Semi);
        }
        Slot::MaybeExpr if parser.kind == Kind::Eof => {}
        Slot::MaybeExpr => parser.expr()?,
        Slot::Type => parser.ty()?,
        Slot::Pattern => parser.guarded_pattern()?,
    }
    if parser.kind == Kind::Eof { Ok(parser.tree) } else { parser.fail() }
}

/// Parses a file that is one expression, as `include!` can take it.
pub fn expression(text: &Text, tokens: &Tokens, edition: Edition) -> Parsed<Tree> {
    let mut parser = Parser::new(tokens.view(text), edition, 0, Tree::default());
    parser.expr()?;
    if parser.kind == Kind::Eof { Ok(parser.tree) } else { parser.fail() }
}

/// An argument of a macro of the compiler: the token of its name, if it has one, and its value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Argument {
    pub name: Option<u32>,
    pub node: usize,
}

/// Parses the arguments of a macro of the compiler, from its bracket on: expressions with `,` between them. With
/// `has_names`, there can be `name =` before one. Their nodes stand one behind the other.
pub fn arguments(tokens: View, edition: Edition, group: u32, has_names: bool) -> Parsed<(Tree, Vec<Argument>)> {
    let end = tokens.partner(group);
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    parser.bump();
    let mut found = Vec::new();
    while parser.at != end {
        let name = (has_names && parser.at_name() && parser.ahead(1).kind == Kind::Eq).then_some(parser.at);
        if name.is_some() {
            parser.bump();
            parser.bump();
        }
        found.push(Argument { name, node: parser.here() });
        parser.expr()?;
        if !parser.eat(Kind::Comma) {
            break;
        }
    }
    if parser.at == end { Ok((parser.tree, found)) } else { parser.fail() }
}

/// The arguments of `asm!`.
#[derive(Default)]
pub struct Assembly {
    pub tree: Tree,
    pub arguments: Vec<AssemblyArgument>,
}

pub struct AssemblyArgument {
    /// The nodes of its attributes, one behind the other. They can only be conditions.
    pub attributes: Range<usize>,
    pub what: Operand,
    pub nodes: Vec<usize>,
}

/// What the nodes of an [`AssemblyArgument`] are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operand {
    Text,
    /// What goes in or comes out, or the block of a `label`. There is nothing for `_` and for options.
    Value,
    Constant,
    /// The path of a function or `static`.
    Symbol,
}

/// Parses the arguments of `asm!` and its relatives, from its bracket on. With `is_global`, there are no registers.
///
/// After `parse_asm_args` in `rustc_parse/src/parser/asm.rs` at 6f5af70d5 (MIT or Apache-2.0).
pub fn assembly(tokens: View, edition: Edition, group: u32, is_global: bool) -> Parsed<Assembly> {
    let end = tokens.partner(group);
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    parser.bump();
    let mut arguments: Vec<AssemblyArgument> = Vec::new();
    while parser.at != end || arguments.is_empty() {
        let first = parser.here();
        parser.outer_attributes()?;
        let attributes = first..parser.here();
        let mut nodes = Vec::new();
        let what = if arguments.is_empty() { Operand::Text } else { parser.asm_operand(is_global, &mut nodes)? };
        if what == Operand::Text {
            // After the first of the others, no text can come.
            if arguments.last().is_some_and(|last| last.what != Operand::Text) {
                return parser.fail();
            }
            nodes.push(parser.here());
            parser.expr()?;
        }
        arguments.push(AssemblyArgument { attributes, what, nodes });
        if !parser.eat(Kind::Comma) {
            break;
        }
    }
    if parser.at == end { Ok(Assembly { tree: parser.tree, arguments }) } else { parser.fail() }
}

/// Where a part of what a macro is called with ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct End {
    /// The first token that does not belong to it, or not as a whole.
    pub at: u32,
    /// What is left of that token, if its first sign belongs to the part, as in `Vec<Vec<u8>>` for `Vec<$x>`.
    pub rest: Option<Kind>,
    /// What the token that opens the group says about its content.
    pub flags: u8,
}

/// Finds the end of what `$x` takes, which starts at this token. The tree is only of use for this, and its memory for the
/// next one. After `parse_nonterminal` in `rustc_parse/src/parser/nonterminal.rs` at 6f5af70d5 (MIT or Apache-2.0).
pub(crate) fn part(tokens: View, at: u32, fragment: Fragment, memory: &mut Tree) -> Parsed<End> {
    memory.nodes.clear();
    memory.gates.clear();
    if let Some(flags) = flags_of_one(tokens.list, at, fragment) {
        return Ok(End { at: at + 1, rest: None, flags });
    }
    let tree = std::mem::take(memory);
    // Each token has its own edition here.
    let mut parser = Parser::new(tokens, Edition::E2024, at, tree);
    parser.recovers = false;
    let result = parser.part(fragment);
    let end = End { at: parser.at, rest: parser.split.then_some(parser.kind), flags: parser.flags_of(fragment) };
    *memory = parser.tree;
    result.map(|()| end)
}

/// Many parts are one token. If it is a name that no rule speaks of or a literal, and the next one can only end the part,
/// this is what [`Parser::flags_of`] says of it.
#[inline]
fn flags_of_one(list: &[Token], at: u32, fragment: Fragment) -> Option<u8> {
    use crate::token::{IS_LITERAL, IS_PATH, IS_STRING};
    let [token, next, ..] = list[at as usize..] else { return None };
    let ends = matches!(next.kind, Kind::Comma | Kind::Semi | Kind::FatArrow | Kind::CloseGroup | Kind::Eof);
    if !ends && !next.kind.is_close() {
        return None;
    }
    let is_name = token.kind == Kind::Ident && token.word() == Word::None;
    let is_literal = token.kind.is_literal() && token.suffix() == 0;
    match fragment {
        Fragment::Expr | Fragment::Expr2021 | Fragment::ExprInferred if is_literal => Some(IS_LITERAL | IS_STRING),
        Fragment::Expr | Fragment::Expr2021 | Fragment::ExprInferred if is_name => Some(0),
        Fragment::Ty if is_name => Some(IS_PATH),
        _ => None,
    }
}

const PIN: u32 = hash_of("pin");
const BUILTIN: u32 = hash_of("builtin");

/// Rules that depend on what is around an expression.
type Rules = u8;
/// It is a statement, or could be one: `{ … } - 1` is two of them.
const STATEMENT: Rules = 1;
/// A `{` belongs to what comes later, as in `if x {`.
const NO_STRUCT: Rules = 1 << 1;
/// It is an argument between `<` and `>`.
const GENERIC: Rules = 1 << 2;
/// `let` can stand here.
const LET: Rules = 1 << 3;

struct Parser<'t> {
    tokens: View<'t>,
    /// That of all tokens without a mark.
    edition: Edition,
    bodies: bool,
    /// Whether rustc would guess here what a wrong text was meant to be, so that some texts are errors that would else just
    /// end before the next token.
    recovers: bool,
    /// The next token.
    at: u32,
    /// Its kind, or that of what is left of it.
    kind: Kind,
    /// Whether its first sign is gone: `>>` ends two lists.
    split: bool,
    rules: Rules,
    depth: u32,
    /// How many `let` there were in the condition so far.
    lets: u32,
    /// Whether rustc would have reported an error and gone on. Only [`meta`] uses it.
    is_wrong: bool,
    tree: Tree,
}

impl<'t> Parser<'t> {
    /// A parser that starts at this token, with an empty tree.
    fn new(tokens: View<'t>, edition: Edition, at: u32, tree: Tree) -> Parser<'t> {
        Parser {
            tokens,
            edition,
            bodies: true,
            recovers: true,
            at,
            kind: tokens.list[at as usize].kind,
            split: false,
            rules: 0,
            depth: 0,
            lets: 0,
            is_wrong: false,
            tree,
        }
    }

    // Tokens.

    #[inline]
    fn index(&self, distance: u32) -> usize {
        ((self.at + distance) as usize).min(self.tokens.list.len() - 1)
    }

    /// A token further on. There is always one, because the last one repeats.
    #[inline]
    fn ahead(&self, distance: u32) -> Token {
        self.tokens.list[self.index(distance)]
    }

    /// The edition of a token. In what a macro made, each one has its own.
    #[inline]
    fn edition_at(&self, index: usize) -> Edition {
        self.tokens.marks.get(index).map_or(self.edition, |mark| mark.edition())
    }

    /// The edition of the next token.
    #[inline]
    fn edition(&self) -> Edition {
        self.edition_at(self.at as usize)
    }

    /// Whether a macro had `$x` where the next token stands, and the token is a name or lifetime.
    fn is_from_fragment(&self) -> bool {
        self.tokens.marks.get(self.at as usize).is_some_and(|mark| mark.is_fragment())
    }

    /// The word that the next token is.
    #[inline]
    fn word(&self) -> Word {
        self.tokens.list[self.at as usize].word()
    }

    #[inline]
    fn bump(&mut self) {
        self.at += 1;
        self.kind = self.tokens.list[self.at as usize].kind;
        self.split = false;
    }

    /// Goes to a token behind the next one.
    #[inline]
    fn go_to(&mut self, at: u32) {
        self.at = at;
        self.kind = self.tokens.list[at as usize].kind;
        self.split = false;
    }

    #[inline]
    fn eat(&mut self, kind: Kind) -> bool {
        let is = self.kind == kind;
        if is {
            self.bump();
        }
        is
    }

    #[inline]
    fn eat_word(&mut self, word: Word) -> bool {
        let is = self.word() == word;
        if is {
            self.bump();
        }
        is
    }

    #[inline]
    fn expect(&mut self, kind: Kind) -> Parsed {
        if self.eat(kind) { Ok(()) } else { self.fail() }
    }

    fn expect_word(&mut self, word: Word) -> Parsed {
        if self.eat_word(word) { Ok(()) } else { self.fail() }
    }

    /// Takes one sign, also if more signs are joined to it.
    #[inline]
    fn eat_sign(&mut self, sign: Kind) -> bool {
        if self.kind == sign {
            self.bump();
            return true;
        }
        match after_first(self.kind) {
            Some((first, rest)) if first == sign => {
                self.kind = rest;
                self.split = true;
                true
            }
            _ => false,
        }
    }

    fn expect_sign(&mut self, sign: Kind) -> Parsed {
        if self.eat_sign(sign) { Ok(()) } else { self.fail() }
    }

    /// `+` or `+=`.
    #[inline]
    fn at_plus(&self) -> bool {
        matches!(self.kind, Kind::Plus | Kind::PlusEq)
    }

    /// What rustc takes for a wrong `->` behind a function pointer.
    #[inline]
    fn at_wrong_arrow(&self) -> bool {
        matches!(self.kind, Kind::Colon | Kind::FatArrow)
    }

    /// Whether the last token was a `+`.
    fn is_after_plus(&self) -> bool {
        self.split && self.tokens.list[self.at as usize].kind == Kind::PlusEq
            || !self.split && self.at > 0 && self.tokens.list[self.at as usize - 1].kind == Kind::Plus
    }

    #[cold]
    fn fail<T>(&self) -> Parsed<T> {
        // `builtin # name(…)` is syntax for macros of the library.
        let is_builtin = || {
            self.kind == Kind::Pound && self.at > 0 && self.tokens.list[self.at as usize - 1].hash() == Some(BUILTIN)
        };
        // `k#fn` is a keyword in every edition. How far on it can stand and still be the reason depends on what comes before
        // it, as in `extern "C" k#fn`.
        let is_forced = || self.tokens.list.iter().any(|token| token.kind == Kind::ForcedKeyword);
        let why = if is_builtin() || is_forced() { Why::Unknown } else { Why::Token };
        Err(Stop { why, token: self.at })
    }

    #[cold]
    fn unknown<T>(&self) -> Parsed<T> {
        Err(Stop { why: Why::Unknown, token: self.at })
    }

    #[inline]
    fn enter(&mut self) -> Parsed {
        self.depth += 1;
        if self.depth > DEEPEST { Err(Stop { why: Why::Depth, token: self.at }) } else { Ok(()) }
    }

    #[inline]
    fn leave(&mut self) {
        self.depth -= 1;
    }

    /// Notes unstable syntax that starts here.
    fn gate(&mut self, gate: Gate) {
        self.tree.gates.push((gate, self.at));
    }

    // What macros put in for `$x`.

    /// Whether the next token starts a group with such a fragment.
    #[inline]
    fn opens(&self, is_wanted: impl Fn(Fragment) -> bool) -> bool {
        self.kind == Kind::OpenGroup && self.tokens.list[self.at as usize].opens(is_wanted)
    }

    /// Parses the group that comes next. Its content decides nothing about what is around it, nor the other way round.
    fn inside<T>(&mut self, part: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        let end = self.tokens.partner(self.at);
        let recovers = std::mem::replace(&mut self.recovers, false);
        self.enter()?;
        self.bump();
        let result = part(self)?;
        // What fitted `$x` in the first place can end elsewhere now, because the words around it have another edition.
        if self.at != end {
            return self.fail();
        }
        self.bump();
        self.leave();
        self.recovers = recovers;
        Ok(result)
    }

    /// Whether all tokens since this one are a group.
    fn is_one_group(&self, first: u32) -> bool {
        self.tokens.list[first as usize].kind == Kind::OpenGroup && self.tokens.partner(first) + 1 == self.at
    }

    /// Whether `{` or `$x:block` stands so far on.
    #[inline]
    fn is_block(&self, distance: u32) -> bool {
        let token = self.ahead(distance);
        token.kind == Kind::OpenBrace || token.opens(|fragment| fragment == Fragment::Block)
    }

    /// What `$x` takes when a macro is called.
    fn part(&mut self, fragment: Fragment) -> Parsed {
        match fragment {
            Fragment::Item => self.item(item::Place::Module),
            Fragment::Block => self.block(),
            Fragment::Stmt => self.statement_of_macro(),
            Fragment::PatParam | Fragment::PatInferred | Fragment::Pat => {
                if fragment == Fragment::Pat {
                    self.pattern()?
                } else {
                    self.simple_pattern()?
                }
                // Behind a pattern, `@` is an error, and `||` is a wrong `|`.
                let is_group = || self.tokens.list[self.at as usize - 1].fragment().is_some_and(Fragment::is_pat);
                let is_wrong = match self.kind {
                    Kind::At => !is_group(),
                    Kind::OrOr => fragment == Fragment::Pat,
                    _ => false,
                };
                if is_wrong { self.fail() } else { Ok(()) }
            }
            Fragment::Expr | Fragment::Expr2021 | Fragment::ExprInferred => self.expr(),
            Fragment::Literal => self.literal_with_sign(),
            Fragment::Meta => {
                let node = self.open(NodeKind::Attr, self.at);
                self.attribute_content(node)
            }
            Fragment::Path => self.path(path::Style::Type),
            Fragment::Ty => {
                let is_group = self.opens(|fragment| fragment == Fragment::Ty);
                self.ty()?;
                if is_group {
                    return Ok(());
                }
                let is_wrong = self.at_plus() || self.at_wrong_arrow() && self.wants_arrow(0, true);
                if is_wrong { self.fail() } else { Ok(()) }
            }
            Fragment::Vis => self.visibility(true).map(|_| ()),
            Fragment::Guard => self.guard(),
        }
    }

    /// What a group with this part of the text says about its content.
    fn flags_of(&self, fragment: Fragment) -> u8 {
        use crate::token::{IS_LITERAL, IS_PATH, IS_STRING};
        let Some(root) = self.tree.nodes.first() else { return 0 };
        match root.kind {
            NodeKind::Literal if fragment.is_expr() => IS_LITERAL | IS_STRING,
            NodeKind::Neg if fragment.is_expr() => {
                let mut parts = crate::tree::parts(&self.tree.nodes, 0);
                let is_literal = parts.next().is_some_and(|part| self.kind_of(part) == NodeKind::Literal);
                if is_literal { IS_LITERAL } else { 0 }
            }
            NodeKind::Path if fragment == Fragment::Ty => IS_PATH,
            _ => 0,
        }
    }

    // Names.

    /// Whether a word is a keyword where this token stands, and so not a name.
    #[inline]
    fn is_reserved(&self, word: Word, index: usize) -> bool {
        is_reserved(word, || self.edition_at(index))
    }

    /// Whether a token is a name that anything could have.
    #[inline]
    fn is_name_at(&self, index: usize) -> bool {
        let token = self.tokens.list[index];
        match token.kind {
            Kind::Ident => !self.is_reserved(token.word(), index),
            Kind::RawIdent => true,
            _ => false,
        }
    }

    /// The same for a token further on.
    #[inline]
    fn is_name(&self, distance: u32) -> bool {
        self.is_name_at(self.index(distance))
    }

    #[inline]
    fn at_name(&self) -> bool {
        self.is_name_at(self.at as usize)
    }

    /// Takes a name and returns its token.
    #[inline]
    fn name(&mut self) -> Parsed<u32> {
        if self.at_name() {
            self.bump();
            Ok(self.at - 1)
        } else if self.kind == Kind::ForcedKeyword {
            self.unknown()
        } else {
            self.fail()
        }
    }

    /// A name or `_`.
    fn name_or_underscore(&mut self) -> Parsed<u32> {
        if self.eat_word(Word::Underscore) { Ok(self.at - 1) } else { self.name() }
    }

    /// Whether `pin const` or `pin mut` stands so far on. In all other places, `pin` is a name.
    #[inline]
    fn is_pinned(&self, distance: u32) -> bool {
        matches!(self.ahead(distance + 1).word(), Word::Const | Word::Mut)
            && self.ahead(distance).kind == Kind::Ident
            && self.ahead(distance).hash() == Some(PIN)
    }

    /// Whether a token so far on can be the start of a path.
    #[inline]
    fn starts_path(&self, distance: u32) -> bool {
        let token = self.ahead(distance);
        match token.kind {
            Kind::Ident | Kind::RawIdent => is_in_paths(token.word()) || self.is_name(distance),
            Kind::PathSep | Kind::Lt | Kind::Shl => true,
            _ => token.opens(|fragment| fragment == Fragment::Path),
        }
    }

    /// Whether the next token can start a path. It can be half of one, and no half of a sign starts a path but `<`.
    #[inline]
    fn at_path(&self) -> bool {
        match self.kind {
            Kind::Ident | Kind::RawIdent => is_in_paths(self.word()) || self.at_name(),
            Kind::PathSep | Kind::Lt | Kind::Shl => true,
            _ => self.opens(|fragment| fragment == Fragment::Path),
        }
    }

    /// An argument of `asm!` that is no text. If there is none, it returns [`Operand::Text`].
    fn asm_operand(&mut self, is_global: bool, found: &mut Vec<usize>) -> Parsed<Operand> {
        let tokens = self.tokens;
        let word = |this: &Self| if this.kind == Kind::Ident { tokens.text(this.at) } else { "" };
        if matches!(word(self), "options" | "clobber_abi") {
            self.bump();
            if self.kind != Kind::OpenParen {
                return self.fail();
            }
            self.go_to(tokens.partner(self.at) + 1);
            return Ok(Operand::Value);
        }
        let has_name = matches!(self.kind, Kind::Ident | Kind::RawIdent) && self.ahead(1).kind == Kind::Eq;
        if has_name {
            self.bump();
            self.bump();
        }
        let what = word(self);
        match what {
            "in" | "out" | "lateout" | "inout" | "inlateout" if !is_global => {
                self.bump();
                let is_register =
                    matches!(self.ahead(1).kind, Kind::Ident | Kind::Str) && self.ahead(2).kind == Kind::CloseParen;
                if self.kind != Kind::OpenParen || !is_register {
                    return self.fail();
                }
                self.go_to(self.at + 3);
                let is_output = matches!(what, "out" | "lateout");
                if !is_output || !self.eat_word(Word::Underscore) {
                    found.push(self.here());
                    self.expr()?;
                }
                if what.starts_with("in")
                    && what != "in"
                    && self.eat(Kind::FatArrow)
                    && !self.eat_word(Word::Underscore)
                {
                    found.push(self.here());
                    self.expr()?;
                }
            }
            "label" if !is_global => {
                self.bump();
                found.push(self.here());
                self.block()?;
            }
            "const" | "sym" => {
                self.bump();
                let node = self.here();
                found.push(node);
                self.expr()?;
                if what == "sym" && !matches!(self.kind_of(node), NodeKind::Path | NodeKind::QPath) {
                    return self.fail();
                }
                return Ok(if what == "sym" { Operand::Symbol } else { Operand::Constant });
            }
            _ if has_name => return self.fail(),
            _ => return Ok(Operand::Text),
        }
        Ok(Operand::Value)
    }

    // Nodes.

    #[inline]
    fn here(&self) -> usize {
        self.tree.nodes.len()
    }

    /// The flag of a node that belongs to the next token.
    #[inline]
    fn half(&self) -> u16 {
        if self.split { SECOND } else { 0 }
    }

    /// Starts a node. [`Parser::close`] ends it.
    #[inline]
    fn open(&mut self, kind: NodeKind, token: u32) -> usize {
        self.tree.nodes.push(Node { kind, count: 0, flags: 0, token, size: 1 });
        self.tree.nodes.len() - 1
    }

    #[inline]
    fn close(&mut self, node: usize) {
        self.tree.nodes[node].size = (self.tree.nodes.len() - node) as u32;
    }

    /// Adds a node without children.
    #[inline]
    fn leaf(&mut self, kind: NodeKind, token: u32, flags: u16) {
        self.tree.nodes.push(Node { kind, count: 0, flags, token, size: 1 });
    }

    /// Puts a node around everything from `start` on. It must be closed if more is to belong to it.
    #[inline]
    fn wrap(&mut self, start: usize, kind: NodeKind, token: u32, flags: u16) {
        let size = (self.tree.nodes.len() - start) as u32 + 1;
        self.tree.nodes.insert(start, Node { kind, count: 0, flags, token, size });
    }

    #[inline]
    fn flag(&mut self, node: usize, flags: u16) {
        self.tree.nodes[node].flags |= flags;
    }

    #[inline]
    fn kind_of(&self, node: usize) -> NodeKind {
        self.tree.nodes[node].kind
    }

    /// Makes the attributes from `start` on children of the node behind them.
    #[inline]
    fn adopt(&mut self, start: usize, node: usize) {
        if start < node {
            self.tree.nodes[start..=node].rotate_right(1);
            self.close(start);
        }
    }

    // Lists.

    /// What is between two brackets, with `,` between the parts and maybe one behind the last. Returns how many parts there
    /// are and whether there is a last `,`.
    fn list(&mut self, open: Kind, mut part: impl FnMut(&mut Self) -> Parsed) -> Parsed<(u32, bool)> {
        self.expect(open)?;
        let close = open.partner().expect("it opens something");
        let mut count = 0;
        loop {
            if self.eat(close) {
                return Ok((count, count > 0));
            }
            part(self)?;
            count += 1;
            if !self.eat(Kind::Comma) {
                self.expect(close)?;
                return Ok((count, false));
            }
        }
    }

    /// Brackets of any kind, whose content is not parsed.
    fn group(&mut self) -> Parsed {
        if !self.kind.is_open() {
            return self.fail();
        }
        self.leaf(NodeKind::Group, self.at, 0);
        self.go_to(self.tokens.partner(self.at) + 1);
        Ok(())
    }
}

/// Whether a word is a keyword, and so not a name. That of some words depends on the edition.
#[inline]
pub(crate) fn is_reserved(word: Word, edition: impl FnOnce() -> Edition) -> bool {
    match word {
        Word::None
        | Word::Unicode
        | Word::Auto
        | Word::Default
        | Word::Raw
        | Word::Reuse
        | Word::Safe
        | Word::Union => false,
        Word::Async | Word::Await | Word::Dyn | Word::Try => edition() >= Edition::E2018,
        Word::Gen => edition() >= Edition::E2024,
        _ => true,
    }
}

/// Whether an expression can start with a token. After `rustc_ast/src/token.rs` at 6f5af70d5 (MIT or Apache-2.0), as the
/// next one: which calls a macro takes depends on them, so rustc keeps them as they are.
pub(crate) fn begins_expr(token: Token, edition: Edition) -> bool {
    match token.kind {
        Kind::RawIdent => true,
        Kind::Ident => {
            let word = token.word();
            !is_reserved(word, || edition)
                || is_in_paths(word)
                || matches!(
                    word,
                    Word::Async
                        | Word::Box
                        | Word::Break
                        | Word::Const
                        | Word::Continue
                        | Word::Do
                        | Word::False
                        | Word::For
                        | Word::Gen
                        | Word::If
                        | Word::Let
                        | Word::Loop
                        | Word::Match
                        | Word::Move
                        | Word::Return
                        | Word::Safe
                        | Word::Static
                        | Word::True
                        | Word::Try
                        | Word::Unsafe
                        | Word::While
                        | Word::Yield
                )
        }
        Kind::OpenParen
        | Kind::OpenBrace
        | Kind::OpenBracket
        | Kind::Bang
        | Kind::Minus
        | Kind::Star
        | Kind::Or
        | Kind::OrOr
        | Kind::And
        | Kind::AndAnd
        | Kind::DotDot
        | Kind::DotDotDot
        | Kind::DotDotEq
        | Kind::Lt
        | Kind::Shl
        | Kind::PathSep
        | Kind::Lifetime
        | Kind::RawLifetime
        | Kind::Pound => true,
        Kind::OpenGroup => token.opens(|fragment| {
            fragment.is_expr() || matches!(fragment, Fragment::Literal | Fragment::Block | Fragment::Path)
        }),
        kind => kind.is_literal(),
    }
}

/// Whether a type can start with a token.
pub(crate) fn begins_type(token: Token, edition: Edition) -> bool {
    match token.kind {
        Kind::RawIdent => true,
        Kind::Ident => {
            let word = token.word();
            !is_reserved(word, || edition)
                || is_in_paths(word)
                || matches!(
                    word,
                    Word::Underscore
                        | Word::For
                        | Word::Impl
                        | Word::Fn
                        | Word::Unsafe
                        | Word::Extern
                        | Word::Typeof
                        | Word::Dyn
                )
        }
        Kind::OpenParen
        | Kind::OpenBracket
        | Kind::Bang
        | Kind::Star
        | Kind::And
        | Kind::AndAnd
        | Kind::Question
        | Kind::Lifetime
        | Kind::RawLifetime
        | Kind::Lt
        | Kind::Shl
        | Kind::PathSep => true,
        _ => token.opens(|fragment| matches!(fragment, Fragment::Ty | Fragment::Path)),
    }
}

/// The words that can be a part of a path although they are keywords.
#[inline]
pub(crate) fn is_in_paths(word: Word) -> bool {
    matches!(word, Word::Crate | Word::DollarCrate | Word::SelfLower | Word::SelfUpper | Word::Super)
}

/// The first sign of a token, and what is left without it. Only where a single sign can stand before another one.
#[inline]
fn after_first(kind: Kind) -> Option<(Kind, Kind)> {
    Some(match kind {
        Kind::Shr => (Kind::Gt, Kind::Gt),
        Kind::Ge => (Kind::Gt, Kind::Eq),
        Kind::ShrEq => (Kind::Gt, Kind::Ge),
        Kind::Shl => (Kind::Lt, Kind::Lt),
        Kind::Le => (Kind::Lt, Kind::Eq),
        Kind::ShlEq => (Kind::Lt, Kind::Le),
        Kind::LArrow => (Kind::Lt, Kind::Minus),
        Kind::AndAnd => (Kind::And, Kind::And),
        Kind::AndEq => (Kind::And, Kind::Eq),
        Kind::OrOr => (Kind::Or, Kind::Or),
        Kind::OrEq => (Kind::Or, Kind::Eq),
        Kind::PlusEq => (Kind::Plus, Kind::Eq),
        _ => return None,
    })
}
