//! Tokens of 8 bytes.

use std::ops::Range;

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

    /// Stands after the last token.
    Eof,
}

impl Kind {
    pub fn is_literal(self) -> bool {
        (Kind::Int as u8..=Kind::RawCStr as u8).contains(&(self as u8))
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
            /// A name with letters outside of ASCII. Two spellings can be the same name after normalization (NFC).
            Unicode,
        }

        pub(crate) const WORDS: &[(&str, Word)] = &[$(($text, Word::$name),)*];

        impl Word {
            const fn from_number(number: u8) -> Word {
                const ALL: &[Word] = &[Word::None, $(Word::$name,)* Word::Unicode];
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

/// One token. Where it stands is in [`Tokens::starts`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Token {
    pub kind: Kind,
    /// For names, the number of a [`Word`]. For raw strings, how many `#` there are. For numbers, the base.
    pub(crate) detail: u8,
    /// Bytes. For literals only those of the suffix, for documentation 0, because these can be long.
    pub(crate) short: u16,
    /// For names, a number made from their text. For literals and documentation, how long the whole token is. For
    /// brackets, how many tokens the partner is away.
    pub(crate) payload: u32,
}

impl Token {
    /// The word that a name is. `None` for raw names, and for everything else.
    #[inline]
    pub fn word(self) -> Word {
        if self.kind == Kind::Ident { Word::from_number(self.detail) } else { Word::None }
    }

    #[inline]
    pub fn is(self, word: Word) -> bool {
        self.kind == Kind::Ident && self.detail == word as u8
    }

    /// The hash of a name, without `r#`, `k#` or the quote of a lifetime. It depends on nothing but the bytes.
    pub fn hash(self) -> Option<u32> {
        ((self.kind as u8) <= Kind::RawLifetime as u8).then_some(self.payload)
    }

    /// How many `#` stand before a raw string.
    pub fn hashes(self) -> u8 {
        if matches!(self.kind, Kind::RawStr | Kind::RawByteStr | Kind::RawCStr) { self.detail } else { 0 }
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
        let token = self.list[bracket as usize];
        if token.kind.is_open() { bracket + token.payload } else { bracket - token.payload }
    }
}

const _: () = assert!(size_of::<Token>() == 8);
