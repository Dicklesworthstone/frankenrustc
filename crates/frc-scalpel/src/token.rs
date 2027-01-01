//! Tokens of 8 bytes, those that the lexer finds in a file and those that macros make.

use std::ops::Range;
use std::sync::Arc;

use crate::hygiene::Context;
use crate::lex::{Edition, hash_of};
use crate::text::Text;

/// What a token is. Signs that belong together are one token, as in rustc's parser: `>>=` and not `>`, `>`, `=`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum Kind {
    /// A name or a keyword, see [`Token::word`].
    Ident,
    /// `r#name`.
    RawIdent,
    /// `k#name`.
    ForcedKeyword,
    /// `'name`.
    Lifetime,
    /// `'r#name`.
    RawLifetime,

    Int,
    Float,
    Char,
    Byte,
    Str,
    ByteStr,
    CStr,
    RawStr,
    RawByteStr,
    RawCStr,
    /// What documentation says, without the signs of the comment: the raw string that macros get to see in its place.
    DocStr,

    /// `/// text`.
    OuterLineDoc,
    /// `/** text */`.
    OuterBlockDoc,
    /// `//! text`.
    InnerLineDoc,
    /// `/*! text */`.
    InnerBlockDoc,

    OpenParen,
    OpenBracket,
    OpenBrace,
    CloseParen,
    CloseBracket,
    CloseBrace,

    Eq,
    Lt,
    Le,
    EqEq,
    Ne,
    Ge,
    Gt,
    AndAnd,
    OrOr,
    Bang,
    Tilde,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Caret,
    And,
    Or,
    Shl,
    Shr,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    CaretEq,
    AndEq,
    OrEq,
    ShlEq,
    ShrEq,
    At,
    Dot,
    DotDot,
    DotDotDot,
    DotDotEq,
    Comma,
    Semi,
    Colon,
    PathSep,
    RArrow,
    LArrow,
    FatArrow,
    Pound,
    Dollar,
    Question,

    /// Starts what a `$x` of a macro stands for, see [`Token::fragment`]. No text belongs to it.
    OpenGroup,
    CloseGroup,

    /// Stands after the last token.
    Eof,
}

impl Kind {
    pub fn is_literal(self) -> bool {
        (Kind::Int as u8..=Kind::DocStr as u8).contains(&(self as u8))
    }

    /// Comments that count as attributes.
    pub fn is_doc(self) -> bool {
        (Kind::OuterLineDoc as u8..=Kind::InnerBlockDoc as u8).contains(&(self as u8))
    }

    pub fn is_open(self) -> bool {
        matches!(self, Kind::OpenParen | Kind::OpenBracket | Kind::OpenBrace)
    }

    pub fn is_close(self) -> bool {
        matches!(self, Kind::CloseParen | Kind::CloseBracket | Kind::CloseBrace)
    }

    /// Everything else that is written, such as `>>=` and `$`.
    pub fn is_sign(self) -> bool {
        (Kind::Eq as u8..=Kind::Question as u8).contains(&(self as u8))
    }

    /// How a sign or bracket is written.
    pub fn sign(self) -> &'static str {
        match self {
            Kind::OpenParen => "(",
            Kind::OpenBracket => "[",
            Kind::OpenBrace => "{",
            Kind::CloseParen => ")",
            Kind::CloseBracket => "]",
            Kind::CloseBrace => "}",
            Kind::Eq => "=",
            Kind::Lt => "<",
            Kind::Le => "<=",
            Kind::EqEq => "==",
            Kind::Ne => "!=",
            Kind::Ge => ">=",
            Kind::Gt => ">",
            Kind::AndAnd => "&&",
            Kind::OrOr => "||",
            Kind::Bang => "!",
            Kind::Tilde => "~",
            Kind::Plus => "+",
            Kind::Minus => "-",
            Kind::Star => "*",
            Kind::Slash => "/",
            Kind::Percent => "%",
            Kind::Caret => "^",
            Kind::And => "&",
            Kind::Or => "|",
            Kind::Shl => "<<",
            Kind::Shr => ">>",
            Kind::PlusEq => "+=",
            Kind::MinusEq => "-=",
            Kind::StarEq => "*=",
            Kind::SlashEq => "/=",
            Kind::PercentEq => "%=",
            Kind::CaretEq => "^=",
            Kind::AndEq => "&=",
            Kind::OrEq => "|=",
            Kind::ShlEq => "<<=",
            Kind::ShrEq => ">>=",
            Kind::At => "@",
            Kind::Dot => ".",
            Kind::DotDot => "..",
            Kind::DotDotDot => "...",
            Kind::DotDotEq => "..=",
            Kind::Comma => ",",
            Kind::Semi => ";",
            Kind::Colon => ":",
            Kind::PathSep => "::",
            Kind::RArrow => "->",
            Kind::LArrow => "<-",
            Kind::FatArrow => "=>",
            Kind::Pound => "#",
            Kind::Dollar => "$",
            Kind::Question => "?",
            _ => "",
        }
    }

    /// The bracket that closes this one.
    pub fn partner(self) -> Option<Kind> {
        Some(match self {
            Kind::OpenParen => Kind::CloseParen,
            Kind::OpenBracket => Kind::CloseBracket,
            Kind::OpenBrace => Kind::CloseBrace,
            _ => return None,
        })
    }
}

macro_rules! words {
    ($($name:ident $text:literal,)*) => {
        /// The words that mean something to the parser. Some of them are keywords in some places or editions only.
        #[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
        #[repr(u8)]
        pub enum Word {
            /// Any other name.
            None,
            $($name,)*
            /// A name with letters that normalization (NFC) may change, so that two spellings can be the same name.
            Unicode,
            /// `$crate`, which only macros write: the crate that the macro comes from.
            DollarCrate,
        }

        pub(crate) const WORDS: &[(&str, Word)] = &[$(($text, Word::$name),)*];

        impl Word {
            const fn from_number(number: u8) -> Word {
                const ALL: &[Word] = &[Word::None, $(Word::$name,)* Word::Unicode, Word::DollarCrate];
                ALL[number as usize]
            }
        }
    };
}

// Words of up to eight bytes only: the lexer compares them as one number.
words! {
    Underscore "_", Abstract "abstract", As "as", Async "async", Auto "auto", Await "await", Become "become", Box "box",
    Break "break", Const "const", Continue "continue", Crate "crate", Default "default", Do "do", Dyn "dyn", Else "else",
    Enum "enum", Extern "extern", False "false", Final "final", Fn "fn", For "for", Gen "gen", If "if", Impl "impl",
    In "in", Let "let", Loop "loop", Macro "macro", Match "match", Mod "mod", Move "move", Mut "mut", Override "override",
    Priv "priv", Pub "pub", Raw "raw", Ref "ref", Return "return", Reuse "reuse", Safe "safe", SelfLower "self",
    SelfUpper "Self", Static "static", Struct "struct", Super "super", Trait "trait", True "true", Try "try",
    Type "type", Typeof "typeof", Union "union", Unsafe "unsafe", Unsized "unsized", Use "use", Virtual "virtual",
    Where "where", While "while", Yield "yield",
}

/// What a `$x` of a macro can stand for, where the parser has to take it as one thing. Names, lifetimes and `tt` are not
/// among them, because they are put into the result as they are.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum Fragment {
    Item,
    Block,
    Stmt,
    /// `$x:pat_param`.
    PatParam,
    /// `$x:pat` before edition 2021, which means the same.
    PatInferred,
    /// `$x:pat`, with `|` between alternatives.
    Pat,
    Expr,
    /// `$x:expr_2021`.
    Expr2021,
    /// `$x:expr` before edition 2024, which means the same.
    ExprInferred,
    Literal,
    Meta,
    Path,
    Ty,
    Vis,
    Guard,
}

impl Fragment {
    const ALL: [Fragment; 15] = [
        Fragment::Item,
        Fragment::Block,
        Fragment::Stmt,
        Fragment::PatParam,
        Fragment::PatInferred,
        Fragment::Pat,
        Fragment::Expr,
        Fragment::Expr2021,
        Fragment::ExprInferred,
        Fragment::Literal,
        Fragment::Meta,
        Fragment::Path,
        Fragment::Ty,
        Fragment::Vis,
        Fragment::Guard,
    ];

    #[inline]
    pub fn is_expr(self) -> bool {
        matches!(self, Fragment::Expr | Fragment::Expr2021 | Fragment::ExprInferred)
    }

    #[inline]
    pub fn is_pat(self) -> bool {
        matches!(self, Fragment::PatParam | Fragment::PatInferred | Fragment::Pat)
    }
}

/// Of a group with an expression: it is a literal, or one with `-` before it.
pub(crate) const IS_LITERAL: u8 = 1 << 7;
/// Of a group with an expression: it is a literal. rustc calls them all strings here.
pub(crate) const IS_STRING: u8 = 1 << 6;
/// Of a group with a type: it is a path.
pub(crate) const IS_PATH: u8 = 1 << 7;

/// One token. Where it stands is in [`Tokens::starts`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Token {
    pub kind: Kind,
    /// For names, the number of a [`Word`]. For raw strings, how many `#` there are. For numbers, the base. For groups, the
    /// number of a [`Fragment`] and what else is known about it.
    pub(crate) detail: u8,
    /// Bytes. For literals only those of the suffix, for documentation 0, because these can be long.
    pub(crate) short: u16,
    /// For names, a number made from their text. For literals and documentation, how long the whole token is. For
    /// brackets, how many tokens the partner is away.
    pub(crate) payload: u32,
}

impl Token {
    /// A literal of the compiler's own whose text nobody knows here. It is empty, which no other one is.
    pub(crate) fn unknown(kind: Kind) -> Token {
        debug_assert!(kind.is_literal());
        Token { kind, detail: 0, short: 0, payload: 0 }
    }

    pub fn is_unknown(self) -> bool {
        // Documentation can say nothing.
        self.kind.is_literal() && self.kind != Kind::DocStr && self.payload == 0
    }

    /// The word that a name is. `None` for raw names, and for everything else.
    #[inline]
    pub fn word(self) -> Word {
        if self.kind == Kind::Ident { Word::from_number(self.detail) } else { Word::None }
    }

    /// The word in a lifetime: `static` for `'static`.
    #[inline]
    pub(crate) fn word_of_lifetime(self) -> Word {
        if self.kind == Kind::Lifetime { Word::from_number(self.detail) } else { Word::None }
    }

    /// What is in a group, if this is one of its brackets.
    #[inline]
    pub fn fragment(self) -> Option<Fragment> {
        let is_bracket = matches!(self.kind, Kind::OpenGroup | Kind::CloseGroup);
        is_bracket.then(|| Fragment::ALL[usize::from(self.detail & 15)])
    }

    /// Whether both or neither are brackets of a group, and these groups say the same of what is in them.
    pub fn is_group_like(self, other: Token) -> bool {
        self.fragment() == other.fragment() && (self.fragment().is_none() || self.detail == other.detail)
    }

    /// Whether this starts a group with this fragment.
    #[inline]
    pub(crate) fn opens(self, is_wanted: impl Fn(Fragment) -> bool) -> bool {
        self.kind == Kind::OpenGroup && self.fragment().is_some_and(is_wanted)
    }

    #[inline]
    pub fn is(self, word: Word) -> bool {
        self.kind == Kind::Ident && self.detail == word as u8
    }

    /// The hash of a name, without `r#`, `k#` or the quote of a lifetime. It depends on nothing but the bytes.
    pub fn hash(self) -> Option<u32> {
        self.has_name().then_some(self.payload)
    }

    /// How many `#` stand before a raw string.
    pub fn hashes(self) -> u8 {
        let is_raw = matches!(self.kind, Kind::RawStr | Kind::RawByteStr | Kind::RawCStr | Kind::DocStr);
        if is_raw { self.detail } else { 0 }
    }

    /// The bytes of a literal's suffix, such as `u8`.
    pub fn suffix(self) -> usize {
        if self.kind.is_literal() { usize::from(self.short) } else { 0 }
    }

    #[inline]
    pub(crate) fn len(self) -> u32 {
        let is_long = (Kind::Int as u8..=Kind::InnerBlockDoc as u8).contains(&(self.kind as u8));
        if is_long { self.payload } else { u32::from(self.short) }
    }

    /// What stands after the last token.
    pub(crate) const EOF: Token = Token::sign(Kind::Eof);

    /// A sign or bracket that no text belongs to.
    pub(crate) const fn sign(kind: Kind) -> Token {
        Token { kind, detail: 0, short: 0, payload: 0 }
    }

    /// The token for a name of ASCII letters that is short enough.
    pub(crate) fn name(name: &str) -> Token {
        let word = WORDS.iter().find(|(text, _)| *text == name).map_or(Word::None, |&(_, word)| word);
        Token { kind: Kind::Ident, detail: word as u8, short: name.len() as u16, payload: hash_of(name) }
    }

    /// `$crate`, made of the token for `crate`.
    pub fn dollar_crate(self) -> Token {
        Token { detail: Word::DollarCrate as u8, ..self }
    }

    /// A bracket of a group. `is_literal` and `is_string` are said of expressions, `is_path` of types.
    pub fn group(kind: Kind, fragment: Fragment, [is_literal, is_string, is_path]: [bool; 3]) -> Token {
        let flag = |is: bool, flag: u8| if is { flag } else { 0 };
        let flags = flag(is_literal, IS_LITERAL) | flag(is_string, IS_STRING) | flag(is_path, IS_PATH);
        Token { detail: fragment as u8 | flags, ..Token::sign(kind) }
    }

    /// Whether brackets around other tokens start with this one, or it starts what stands for `$x`.
    #[inline]
    pub(crate) fn is_open(self) -> bool {
        self.kind.is_open() || self.kind == Kind::OpenGroup
    }

    #[inline]
    pub(crate) fn is_close(self) -> bool {
        self.kind.is_close() || self.kind == Kind::CloseGroup
    }

    /// Whether this is a name, a keyword or a lifetime.
    #[inline]
    pub(crate) fn has_name(self) -> bool {
        self.kind as u8 <= Kind::RawLifetime as u8
    }
}

/// Something in a file that this lexer or [`crate::item`] does not take. rustc rejects nearly all of them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum What {
    /// Not the start of any token.
    Character,
    /// A block comment that does not end.
    Comment,
    /// A string or character that does not end.
    Unterminated,
    /// A character literal without a character or with more than one.
    CharacterCount,
    /// An escape that does not exist, or not in this kind of literal.
    Escape,
    /// A character that must not stand in this kind of literal or documentation, such as a lone `\r`.
    Content,
    /// `name"`, `name'` or `name#`, from edition 2021. `#"` and `##` from edition 2024.
    Prefix,
    /// A raw string that does not start or end as it should.
    RawString,
    /// A number without digits, with digits outside of its base, or with an empty exponent.
    Number,
    /// `_` as a suffix.
    Suffix,
    /// `r#self` and the like, or a lifetime that starts with a digit.
    Name,
    /// `'a😀#` before edition 2021. rustc takes it if the character is an emoji.
    OddLifetime,
    /// A bracket without its partner.
    Bracket,
    /// Marks that change the direction of text. rustc denies them by default.
    Direction,
    /// Front matter, which rustc has as an unstable feature.
    FrontMatter,
    /// A name, suffix or file that is longer than our fields allow. rustc takes these.
    TooLong,
    /// No item that we know.
    Item,
}

/// Where a file departs from what we take.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fault {
    pub what: What,
    /// The byte where the token starts. For escapes and the like, where the fault itself is.
    pub at: u32,
}

/// The tokens of a file. After the last one stands one more of the kind [`Kind::Eof`].
#[derive(Default)]
pub struct Tokens {
    pub list: Vec<Token>,
    /// The first byte of each token.
    pub starts: Vec<u32>,
    /// In the order in which they were found. If there is one, nothing else here can be relied on.
    pub faults: Vec<Fault>,
}

impl Tokens {
    /// The bytes of a token.
    pub fn place(&self, token: u32) -> Range<usize> {
        let start = self.starts[token as usize];
        start as usize..(start + self.list[token as usize].len()) as usize
    }

    pub fn text<'t>(&self, text: &'t Text, token: u32) -> &'t str {
        &text.as_str()[self.place(token)]
    }

    /// Whether nothing stands between this token and the next one.
    pub fn touches_next(&self, token: u32) -> bool {
        self.starts.get(token as usize + 1).is_some_and(|&next| next as usize == self.place(token).end)
    }

    /// The partner of a bracket.
    #[inline]
    pub fn partner(&self, bracket: u32) -> u32 {
        partner_in(&self.list, bracket)
    }

    /// These tokens as the parser reads them, with their text.
    pub fn view<'t>(&'t self, text: &'t Text) -> View<'t> {
        self.view_in(Texts::One(0, text))
    }

    /// The same if the starts count from the first of all texts on.
    pub fn view_in<'t>(&'t self, texts: Texts<'t>) -> View<'t> {
        let sources = Sources { texts, made: "" };
        View { list: &self.list, starts: &self.starts, marks: &[], places: &[], first: 0, sources }
    }
}

#[inline]
fn partner_in(list: &[Token], bracket: u32) -> u32 {
    let token = list[bracket as usize];
    if token.is_open() { bracket + token.payload } else { bracket - token.payload }
}

/// Whether something follows a sign without a space. Macros of the compiler and of other crates get to know it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Spacing {
    /// White space follows, or it is not known.
    Alone,
    /// Another sign follows.
    Joint,
    /// Something else follows.
    JointHidden,
}

/// What a token brings along from where it was written. The tokens that a macro makes come from many places.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Mark(u32);

impl Mark {
    const FRAGMENT: u32 = 1 << 31;

    pub fn new(context: Context, edition: Edition, spacing: Spacing) -> Mark {
        debug_assert!(context.0 < Context::COUNT);
        Mark(context.0 | (edition as u32) << 27 | (spacing as u32) << 29)
    }

    #[inline]
    pub fn context(self) -> Context {
        Context(self.0 & (Context::COUNT - 1))
    }

    /// The edition of the file where the token was written, or of the macro that wrote it.
    #[inline]
    pub fn edition(self) -> Edition {
        [Edition::E2015, Edition::E2018, Edition::E2021, Edition::E2024][(self.0 >> 27 & 3) as usize]
    }

    pub fn spacing(self) -> Spacing {
        match self.0 >> 29 & 3 {
            0 => Spacing::Alone,
            1 => Spacing::Joint,
            _ => Spacing::JointHidden,
        }
    }

    /// Whether this is a name or lifetime that stands where a macro had `$x`.
    #[inline]
    pub fn is_fragment(self) -> bool {
        self.0 & Mark::FRAGMENT != 0
    }

    /// The mark of the same name or lifetime where it stands for `$x`. See [`Stream::push_fragment`].
    pub fn as_fragment(self) -> Mark {
        Mark(self.0 | Mark::FRAGMENT)
    }

    /// The mark of anything else at the same place.
    pub(crate) fn as_no_fragment(self) -> Mark {
        Mark(self.0 & !Mark::FRAGMENT)
    }

    pub(crate) fn with_spacing(self, spacing: Spacing) -> Mark {
        Mark(self.0 & !(3 << 29) | (spacing as u32) << 29)
    }

    #[inline]
    pub(crate) fn with_context(self, context: Context) -> Mark {
        Mark(self.0 & !(Context::COUNT - 1) | context.0)
    }

    pub(crate) fn with_edition(self, edition: Edition) -> Mark {
        Mark(self.0 & !(3 << 27) | (edition as u32) << 27)
    }
}

impl std::fmt::Debug for Mark {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let fragment = if self.is_fragment() { " from $x" } else { "" };
        write!(f, "{:?} {:?} {:?}{fragment}", self.context(), self.edition(), self.spacing())
    }
}

/// A text, and the position of its first byte among those of all texts.
pub type Source = (u32, Arc<Text>);

/// The texts of files, by their positions.
#[derive(Clone, Copy)]
pub enum Texts<'t> {
    One(u32, &'t Text),
    /// In the order of their positions.
    All(&'t [Source]),
}

/// From here on, positions belong to text that is in no file, because a macro made it.
pub const MADE: u32 = 1 << 31;

/// The texts that tokens come from, by their positions.
#[derive(Clone, Copy)]
pub struct Sources<'t> {
    pub texts: Texts<'t>,
    /// What starts at [`MADE`].
    pub made: &'t str,
}

impl<'t> Sources<'t> {
    pub fn text(self, place: Range<usize>) -> &'t str {
        if place.start >= MADE as usize {
            return &self.made[place.start - MADE as usize..place.end - MADE as usize];
        }
        let (from, text) = match self.texts {
            Texts::One(from, text) => (from, text),
            Texts::All(texts) => {
                let after = texts.partition_point(|&(from, _)| from as usize <= place.start);
                let (from, text) = &texts[after - 1];
                (*from, &**text)
            }
        };
        &text.as_str()[place.start - from as usize..place.end - from as usize]
    }
}

/// Tokens as the parser reads them: those of a file, or what a macro gets or makes. The last one is [`Kind::Eof`].
#[derive(Clone, Copy)]
pub struct View<'t> {
    pub list: &'t [Token],
    pub starts: &'t [u32],
    /// One for each token, or none if all of them stand in a file of one edition.
    pub marks: &'t [Mark],
    /// See [`Stream::places`]. The numbers are those of a list in which this view starts at `first`.
    places: &'t [(u32, Context)],
    first: u32,
    pub sources: Sources<'t>,
}

impl<'t> View<'t> {
    /// The bytes of a token.
    pub fn place(self, token: u32) -> Range<usize> {
        let start = self.starts[token as usize];
        start as usize..(start + self.list[token as usize].len()) as usize
    }

    pub fn text(self, token: u32) -> &'t str {
        self.sources.text(self.place(token))
    }

    /// Who wrote what stands here. For a name that stands for `$x`, that is who wrote `$x`, and the mark says who wrote the
    /// name.
    pub fn writer(self, token: u32) -> Context {
        let Some(mark) = self.marks.get(token as usize) else { return Context::ROOT };
        let place = || self.places.binary_search_by_key(&(self.first + token), |place| place.0).ok();
        mark.is_fragment().then(place).flatten().map_or(mark.context(), |at| self.places[at].1)
    }

    /// The partner of a bracket.
    #[inline]
    pub fn partner(self, bracket: u32) -> u32 {
        partner_in(self.list, bracket)
    }

    /// Whether the next token starts where this one ends.
    pub(crate) fn touches_next(self, token: u32) -> bool {
        self.starts.get(token as usize + 1).is_some_and(|&next| next as usize == self.place(token).end)
    }
}

/// A list of tokens that grows, as a macro gets or makes them.
#[derive(Default, Clone)]
pub struct Stream {
    pub list: Vec<Token>,
    pub starts: Vec<u32>,
    pub marks: Vec<Mark>,
    /// Who wrote the `$x` of each name and lifetime that stands for one, in the order of the tokens.
    places: Vec<(u32, Context)>,
}

/// Those of some tokens, when the first of them becomes number `to`.
fn moved(places: &[(u32, Context)], tokens: Range<usize>, to: usize) -> impl Iterator<Item = (u32, Context)> {
    let from = places.partition_point(|place| (place.0 as usize) < tokens.start);
    let those = places[from..].iter().take_while(move |place| (place.0 as usize) < tokens.end);
    those.map(move |&(at, context)| ((at as usize - tokens.start + to) as u32, context))
}

impl Stream {
    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    pub fn clear(&mut self) {
        self.truncate(0);
    }

    pub fn truncate(&mut self, len: usize) {
        self.list.truncate(len);
        self.starts.truncate(len);
        self.marks.truncate(len);
        self.places.truncate(self.places.partition_point(|place| (place.0 as usize) < len));
    }

    #[inline]
    pub fn push(&mut self, token: Token, start: u32, mark: Mark) {
        self.list.push(token);
        self.starts.push(start);
        self.marks.push(mark);
    }

    /// Adds a name or lifetime that stands for a `$x`, which `writer` wrote.
    pub fn push_fragment(&mut self, token: Token, start: u32, mark: Mark, writer: Context) {
        self.places.push((self.len() as u32, writer));
        self.push(token, start, mark.as_fragment());
    }

    /// Adds some tokens of a list where all have a mark.
    #[inline]
    pub fn copy(&mut self, from: View, tokens: Range<usize>) {
        let len = self.len();
        // Most of the time it is a single token.
        if tokens.len() == 1 {
            let mark = from.marks[tokens.start];
            self.push(from.list[tokens.start], from.starts[tokens.start], mark);
            if !mark.is_fragment() {
                return;
            }
        } else {
            self.list.extend_from_slice(&from.list[tokens.clone()]);
            self.starts.extend_from_slice(&from.starts[tokens.clone()]);
            self.marks.extend_from_slice(&from.marks[tokens.clone()]);
        }
        if !from.places.is_empty() {
            let first = from.first as usize;
            self.places.extend(moved(from.places, first + tokens.start..first + tokens.end, len));
        }
    }

    /// Adds some of its own tokens once more.
    pub fn repeat(&mut self, tokens: Range<usize>) {
        let places: Vec<_> = moved(&self.places, tokens.clone(), self.len()).collect();
        self.places.extend(places);
        self.list.extend_from_within(tokens.clone());
        self.starts.extend_from_within(tokens.clone());
        self.marks.extend_from_within(tokens);
    }

    /// Links two brackets with each other.
    #[inline]
    pub fn link(&mut self, open: usize, close: usize) {
        let distance = (close - open) as u32;
        self.list[open].payload = distance;
        self.list[close].payload = distance;
    }

    /// Some of the tokens. The last one has to be [`Kind::Eof`] if a parser is to read them.
    pub fn view<'t>(&'t self, tokens: Range<usize>, sources: Sources<'t>) -> View<'t> {
        View {
            list: &self.list[tokens.clone()],
            starts: &self.starts[tokens.clone()],
            first: tokens.start as u32,
            places: &self.places,
            marks: &self.marks[tokens],
            sources,
        }
    }
}

const _: () = assert!(size_of::<Token>() == 8);
