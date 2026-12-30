//! The parser (plan §9.3): from the tokens of a file to its [`tree`](crate::tree).
//!
//! It follows the parser of rustc decision by decision (`rustc_parse/src/parser/mod.rs` and its neighbours at 6f5af70d5,
//! MIT or Apache-2.0), but knows none of its ways to go on after an error. A token that does not fit ends the parse, and
//! the file goes to rustc. So does the little unstable syntax that is not known here ([`Why::Unknown`]). Other unstable
//! syntax is parsed and noted, because the standard library uses it, and whether the crate may use it is not a question
//! for a parser.
//!
//! What rustc finds wrong with the finished tree is not found here, such as a function without a body outside of a trait
//! (see `rustc_ast_passes/src/ast_validation.rs`).

mod expr;
mod item;
mod pat;
mod path;
mod ty;

use crate::lex::{Edition, hash_of};
use crate::text::Text;
use crate::token::{Kind, Token, Tokens, Word};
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
    FunctionArgConstGenerics,
    GenBlocks,
    GenericConstItems,
    GcaMinConstItems,
    GuardPatterns,
    ImplRestriction,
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
    let mut parser = Parser::new(text, tokens, edition, 0, tokens.list.len() / 2);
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
    let mut parser = Parser::new(text, tokens, edition, brace, size as usize / 2);
    parser.block_expr()?;
    Ok(parser.tree)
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
    text: &'t Text,
    tokens: &'t Tokens,
    edition: Edition,
    bodies: bool,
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
    tree: Tree,
}

impl<'t> Parser<'t> {
    fn new(text: &'t Text, tokens: &'t Tokens, edition: Edition, at: u32, nodes: usize) -> Parser<'t> {
        let tree = Tree { nodes: Vec::with_capacity(nodes), gates: Vec::new() };
        let kind = tokens.list[at as usize].kind;
        Parser { text, tokens, edition, bodies: true, at, kind, split: false, rules: 0, depth: 0, lets: 0, tree }
    }

    // Tokens.

    /// A token further on. There is always one, because the last one repeats.
    #[inline]
    fn ahead(&self, distance: u32) -> Token {
        let list = &self.tokens.list;
        list[((self.at + distance) as usize).min(list.len() - 1)]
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

    /// Whether the last token was a `+`.
    fn is_after_plus(&self) -> bool {
        self.split && self.tokens.list[self.at as usize].kind == Kind::PlusEq
            || !self.split && self.at > 0 && self.tokens.list[self.at as usize - 1].kind == Kind::Plus
    }

    #[cold]
    fn fail<T>(&self) -> Parsed<T> {
        // `k#fn` is a keyword in every edition, and `builtin # name(…)` is syntax for macros of the library.
        let is_builtin = || {
            self.kind == Kind::Pound && self.at > 0 && self.tokens.list[self.at as usize - 1].hash() == Some(BUILTIN)
        };
        let is_forced = |at: usize| self.tokens.list.get(at).is_some_and(|token| token.kind == Kind::ForcedKeyword);
        let is_odd = is_forced(self.at as usize) || is_forced(self.at as usize + 1) || is_builtin();
        Err(Stop { why: if is_odd { Why::Unknown } else { Why::Token }, token: self.at })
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

    /// Whether a word is a keyword in this edition, and so not a name.
    #[inline]
    fn is_reserved(&self, word: Word) -> bool {
        match word {
            Word::None
            | Word::Unicode
            | Word::Auto
            | Word::Default
            | Word::Raw
            | Word::Reuse
            | Word::Safe
            | Word::Union => false,
            Word::Async | Word::Await | Word::Dyn | Word::Try => self.edition >= Edition::E2018,
            Word::Gen => self.edition >= Edition::E2024,
            _ => true,
        }
    }

    /// Whether a token is a name that anything could have.
    #[inline]
    fn is_name(&self, token: Token) -> bool {
        match token.kind {
            Kind::Ident => !self.is_reserved(token.word()),
            Kind::RawIdent => true,
            _ => false,
        }
    }

    #[inline]
    fn at_name(&self) -> bool {
        self.is_name(self.tokens.list[self.at as usize])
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

    /// Whether what stands here can be the start of a path.
    #[inline]
    fn starts_path(&self, token: Token) -> bool {
        matches!(token.kind, Kind::PathSep | Kind::Lt | Kind::Shl) || is_in_paths(token.word()) || self.is_name(token)
    }

    /// Whether the next token can start a path. It can be half of one, and no half of a sign starts a path but `<`.
    #[inline]
    fn at_path(&self) -> bool {
        match self.kind {
            Kind::Ident | Kind::RawIdent => is_in_paths(self.word()) || self.at_name(),
            Kind::PathSep | Kind::Lt | Kind::Shl => true,
            _ => false,
        }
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

/// The words that can be a part of a path although they are keywords.
#[inline]
fn is_in_paths(word: Word) -> bool {
    matches!(word, Word::Crate | Word::SelfLower | Word::SelfUpper | Word::Super)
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
