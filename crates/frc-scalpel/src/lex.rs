//! The lexer.
//!
//! It decides as rustc does, and follows these files at 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0):
//! `rustc_lexer/src/lib.rs` for where a token ends, `rustc_parse/src/lexer/mod.rs` for editions and for what makes a
//! literal wrong, `Token::glue` in `rustc_ast/src/token.rs` for signs that belong together, and version 0.0.8 of
//! `rustc-literal-escaper` for escapes. Unlike rustc it takes one pass, looks at eight bytes at a time in names, strings
//! and comments, and makes no symbols: a name gets the hash of its bytes, and a table gets it once somebody asks.

use crate::text::{PADDING, Text};
use crate::token::{Fault, Kind, Token, Tokens, WORDS, What, Word};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Edition {
    E2015,
    E2018,
    E2021,
    E2024,
}

/// Finds the tokens of a file.
pub fn lex(text: &Text, edition: Edition) -> Tokens {
    let mut lexer = Lexer {
        text: text.padded(),
        bytes: text.padded().as_bytes(),
        end: text.len(),
        edition,
        open: Vec::with_capacity(64),
        out: Tokens::default(),
    };
    if lexer.end > i32::MAX as usize {
        lexer.fault(What::TooLong, 0);
        lexer.end = 0;
    }
    // There is hardly a file with more than one token per three bytes, and memory that is not touched costs nothing.
    lexer.out.list.reserve(lexer.end / 3 + 16);
    lexer.out.starts.reserve(lexer.end / 3 + 16);
    lexer.check_directions();
    let start = lexer.after_shebang();
    lexer.run(start);
    lexer.out
}

/// The hash of a name, as [`Token::hash`] gives it.
pub const fn hash_of(name: &str) -> u32 {
    let bytes = name.as_bytes();
    let (mut hash, mut at) = (0, 0);
    while at < bytes.len() {
        let (mut word, mut place) = (0, 0);
        while place < 8 && at + place < bytes.len() {
            word |= (bytes[at + place] as u64) << (8 * place);
            place += 1;
        }
        hash = mix(hash, word);
        at += 8;
    }
    (hash >> 32) as u32
}

const ONES: u64 = 0x0101_0101_0101_0101;
const TOPS: u64 = 0x8080_8080_8080_8080;

#[inline]
const fn mix(hash: u64, word: u64) -> u64 {
    (hash.rotate_left(26) ^ word).wrapping_mul(MULTIPLIER)
}

/// How many of the low bytes of `word` are ASCII letters, digits or `_`, before the first that is not.
#[inline]
const fn name_run(word: u64) -> usize {
    run_to(word, b'z')
}

/// As [`name_run`], but only with the letters up to `last`, in both cases. There are none if it is the byte before `a`.
#[inline]
const fn run_to(word: u64, last: u8) -> usize {
    let low = word & !TOPS;
    // Adding moves a byte's top bit from 0 to 1 at one bound. No sum leaves its byte, because all are below 0x80 before.
    let lower = low | (0x20 * ONES);
    let letters = (lower + (0x80 - b'a' as u64) * ONES) & !(lower + (0x7f - last as u64) * ONES);
    let digits = (low + (0x80 - b'0' as u64) * ONES) & !(low + (0x7f - b'9' as u64) * ONES);
    let underscores = !((low ^ (b'_' as u64 * ONES)) + 0x7f * ONES);
    let stops = !((letters | digits | underscores) & !word) & TOPS;
    stops.trailing_zeros() as usize / 8
}

/// Marks the bytes of `word` that equal `byte`. The lowest mark is right. Marks above it can be wrong.
#[inline]
const fn marks(word: u64, byte: u8) -> u64 {
    let rest = word ^ (byte as u64 * ONES);
    rest.wrapping_sub(ONES) & !rest & TOPS
}

/// A table without collisions for the words that the parser knows.
struct Keywords {
    multiplier: u64,
    texts: [u64; 256],
    words: [u8; 256],
}

impl Keywords {
    /// The number of the [`Word`] with these bytes, or 0. `hash` is that of a name of up to eight bytes.
    #[inline]
    fn word(&self, hash: u64, bytes: u64) -> u8 {
        let slot = (hash >> 56) as usize;
        if self.texts[slot] == bytes { self.words[slot] } else { 0 }
    }
}

static KEYWORD_TABLE: Keywords = KEYWORDS;
const MULTIPLIER: u64 = KEYWORDS.multiplier;

const KEYWORDS: Keywords = {
    let mut multiplier: u64 = 0x9e37_79b9_7f4a_7c15;
    'search: loop {
        let mut table = Keywords { multiplier, texts: [0; 256], words: [0; 256] };
        let mut next = 0;
        while next < WORDS.len() {
            let (text, word) = WORDS[next];
            let bytes = text.as_bytes();
            assert!(bytes.len() <= 8);
            let (mut number, mut at) = (0, 0);
            while at < bytes.len() {
                number |= (bytes[at] as u64) << (8 * at);
                at += 1;
            }
            let slot = (number.wrapping_mul(multiplier) >> 56) as usize;
            if table.texts[slot] != 0 {
                multiplier = multiplier.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(2) | 1;
                continue 'search;
            }
            table.texts[slot] = number;
            table.words[slot] = word as u8;
            next += 1;
        }
        break table;
    }
};

/// What a literal may hold.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Text,
    Bytes,
    /// Text and bytes, but no zero.
    C,
}

struct Name {
    end: usize,
    hash: u32,
    word: u8,
}

struct Lexer<'t> {
    text: &'t str,
    /// Ends with [`PADDING`] zero bytes.
    bytes: &'t [u8],
    /// Where the text ends and the padding starts.
    end: usize,
    edition: Edition,
    /// The brackets that wait for their partner.
    open: Vec<u32>,
    out: Tokens,
}

impl Lexer<'_> {
    #[inline]
    fn word_at(&self, at: usize) -> u64 {
        // Close to the end this reads padding. Behind it there is nothing, and no caller goes there.
        self.bytes.get(at..).and_then(|rest| rest.first_chunk()).map_or(0, |bytes| u64::from_le_bytes(*bytes))
    }

    #[inline]
    fn byte(&self, at: usize) -> u8 {
        self.bytes.get(at).copied().unwrap_or(0)
    }

    fn char_at(&self, at: usize) -> Option<char> {
        self.text[at..self.end.max(at)].chars().next()
    }

    #[cold]
    fn fault(&mut self, what: What, at: usize) {
        self.out.faults.push(Fault { what, at: at as u32 });
    }

    #[inline]
    fn push(&mut self, start: usize, kind: Kind, detail: u8, short: usize, payload: u32) {
        self.out.list.push(Token { kind, detail, short: short as u16, payload });
        self.out.starts.push(start as u32);
    }

    /// The first of these bytes from `at` on, or the end of the text.
    #[inline]
    fn find<const N: usize>(&self, mut at: usize, wanted: [u8; N]) -> usize {
        while at < self.end {
            let word = self.word_at(at);
            let found = wanted.iter().fold(0, |found, &byte| found | marks(word, byte));
            if found != 0 {
                return (at + found.trailing_zeros() as usize / 8).min(self.end);
            }
            at += 8;
        }
        self.end
    }

    /// rustc denies marks that change the direction of text, in literals and in comments. Nowhere else can one stand.
    fn check_directions(&mut self) {
        if self.text.is_ascii() {
            return;
        }
        let mut at = self.find(0, [0xe2]);
        while at < self.end {
            // U+202A to U+202E, and U+2066 to U+2069.
            if matches!((self.byte(at + 1), self.byte(at + 2)), (0x80, 0xaa..=0xae) | (0x81, 0xa6..=0xa9)) {
                self.fault(What::Direction, at);
                return;
            }
            at = self.find(at + 1, [0xe2]);
        }
    }

    /// Where the file starts. A first line that begins with `#!` does not belong to it, unless the next token is `[`.
    fn after_shebang(&mut self) -> usize {
        if !self.text.starts_with("#!") {
            return 0;
        }
        let mut at = 2;
        loop {
            at = self.after_space(at);
            match (self.byte(at), self.byte(at + 1), self.byte(at + 2), self.byte(at + 3)) {
                // Documentation counts as a token.
                (b'/', b'/', b'!', _) => break,
                (b'/', b'/', b'/', third) if third != b'/' => break,
                (b'/', b'/', ..) => at = self.find(at, *b"\n"),
                (b'/', b'*', b'!', _) => break,
                (b'/', b'*', b'*', third) if third != b'*' && third != b'/' => break,
                (b'/', b'*', ..) => at = self.block_comment_end(at).unwrap_or(self.end),
                (b'[', ..) => return 0,
                _ => break,
            }
        }
        self.find(2, *b"\n")
    }

    fn after_space(&self, mut at: usize) -> usize {
        while let Some(space) = self.char_at(at).filter(|&c| is_space(c)) {
            at += space.len_utf8();
        }
        at
    }

    /// The end of the block comment that starts at `at`.
    fn block_comment_end(&self, at: usize) -> Option<usize> {
        let mut depth = 1;
        let mut at = at + 2;
        loop {
            at = self.find(at, *b"*/");
            if at >= self.end {
                return None;
            }
            match (self.byte(at), self.byte(at + 1)) {
                (b'/', b'*') => {
                    depth += 1;
                    at += 2;
                }
                (b'*', b'/') => {
                    depth -= 1;
                    at += 2;
                    if depth == 0 {
                        return Some(at);
                    }
                }
                _ => at += 1,
            }
        }
    }

    /// The name that starts at `at`. Its first byte has been looked at.
    #[inline]
    fn name(&self, at: usize) -> Name {
        let word = self.word_at(at);
        let run = name_run(word);
        if run < 8 && self.byte(at + run) < 0x80 {
            let word = word & !(u64::MAX << (8 * run));
            let hash = mix(0, word);
            return Name { end: at + run, hash: (hash >> 32) as u32, word: KEYWORD_TABLE.word(hash, word) };
        }
        self.long_name(at)
    }

    fn long_name(&self, start: usize) -> Name {
        let (mut at, mut hash) = (start, 0);
        loop {
            let word = self.word_at(at);
            let run = name_run(word);
            at += run;
            if run == 8 {
                hash = mix(hash, word);
                continue;
            }
            if run > 0 {
                hash = mix(hash, word & !(u64::MAX << (8 * run)));
            }
            break;
        }
        if self.byte(at) >= 0x80 && self.char_at(at).is_some_and(unicode_ident::is_xid_continue) {
            let rest = self.text[at..self.end].find(|c| !unicode_ident::is_xid_continue(c));
            let end = rest.map_or(self.end, |len| at + len);
            let text = &self.text[start..end];
            let word = if text.chars().all(stays_as_it_is) { Word::None } else { Word::Unicode };
            return Name { end, hash: hash_of(text), word: word as u8 };
        }
        // The parser knows no longer words.
        let word = match at - start {
            len @ 0..8 => KEYWORD_TABLE.word(hash, self.word_at(start) & !(u64::MAX << (8 * len))),
            8 => KEYWORD_TABLE.word(hash, self.word_at(start)),
            _ => 0,
        };
        Name { end: at, hash: (hash >> 32) as u32, word }
    }

    fn starts_name(&self, at: usize) -> bool {
        match self.byte(at) {
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => true,
            0x80.. => self.char_at(at).is_some_and(unicode_ident::is_xid_start),
            _ => false,
        }
    }

    /// Adds a literal and takes the suffix behind it. Returns where that ends.
    fn literal(&mut self, start: usize, end: usize, kind: Kind, detail: u8) -> usize {
        let after = if self.starts_name(end) { self.name(end).end } else { end };
        if after - end > usize::from(u16::MAX) {
            self.fault(What::TooLong, end);
        }
        if after - end == 1 && self.byte(end) == b'_' {
            self.fault(What::Suffix, end);
        }
        self.push(start, kind, detail, after - end, (after - start) as u32);
        after
    }

    fn run(&mut self, mut at: usize) {
        if self.text[self.after_space(at)..].starts_with("---") {
            self.fault(What::FrontMatter, at);
            at = self.end;
        }
        while at < self.end {
            let next = self.byte(at + 1);
            macro_rules! sign {
                ($kind:ident, $len:literal) => {{
                    self.push(at, Kind::$kind, 0, $len, 0);
                    at += $len;
                }};
            }
            match self.byte(at) {
                b'\n' => {
                    // Mostly the indentation of the next line follows.
                    at += 1;
                    while self.word_at(at) == 0x20 * ONES {
                        at += 8;
                    }
                    let spaces = self.word_at(at) ^ (0x20 * ONES);
                    at += spaces.trailing_zeros() as usize / 8;
                }
                b' ' | b'\t' | b'\r' | 0x0b | 0x0c => at += 1,
                b'a' | b'd'..=b'j' | b'l'..=b'q' | b's'..=b'z' | b'A'..=b'Z' | b'_' => at = self.plain_name(at),
                b'b' | b'c' | b'k' | b'r' => {
                    at = match next {
                        b'"' | b'\'' | b'#' | b'r' => self.prefixed(at),
                        _ => self.plain_name(at),
                    }
                }
                b'0'..=b'9' => at = self.number(at),
                b'"' => at = self.string(at, at + 1, Kind::Str, Mode::Text),
                b'\'' => at = self.lifetime_or_char(at),
                b'/' => match next {
                    b'/' => at = self.line_comment(at),
                    b'*' => at = self.block_comment(at),
                    b'=' => sign!(SlashEq, 2),
                    _ => sign!(Slash, 1),
                },
                b'(' => at = self.open(at, Kind::OpenParen),
                b'[' => at = self.open(at, Kind::OpenBracket),
                b'{' => at = self.open(at, Kind::OpenBrace),
                b')' => at = self.close(at, Kind::CloseParen),
                b']' => at = self.close(at, Kind::CloseBracket),
                b'}' => at = self.close(at, Kind::CloseBrace),
                b',' => sign!(Comma, 1),
                b';' => sign!(Semi, 1),
                b':' => match next {
                    b':' => sign!(PathSep, 2),
                    _ => sign!(Colon, 1),
                },
                b'.' => match (next, self.byte(at + 2)) {
                    (b'.', b'.') => sign!(DotDotDot, 3),
                    (b'.', b'=') => sign!(DotDotEq, 3),
                    (b'.', _) => sign!(DotDot, 2),
                    _ => sign!(Dot, 1),
                },
                b'=' => match next {
                    b'=' => sign!(EqEq, 2),
                    b'>' => sign!(FatArrow, 2),
                    _ => sign!(Eq, 1),
                },
                b'<' => match (next, self.byte(at + 2)) {
                    (b'<', b'=') => sign!(ShlEq, 3),
                    (b'<', _) => sign!(Shl, 2),
                    (b'=', _) => sign!(Le, 2),
                    (b'-', _) => sign!(LArrow, 2),
                    _ => sign!(Lt, 1),
                },
                b'>' => match (next, self.byte(at + 2)) {
                    (b'>', b'=') => sign!(ShrEq, 3),
                    (b'>', _) => sign!(Shr, 2),
                    (b'=', _) => sign!(Ge, 2),
                    _ => sign!(Gt, 1),
                },
                b'&' => match next {
                    b'&' => sign!(AndAnd, 2),
                    b'=' => sign!(AndEq, 2),
                    _ => sign!(And, 1),
                },
                b'|' => match next {
                    b'|' => sign!(OrOr, 2),
                    b'=' => sign!(OrEq, 2),
                    _ => sign!(Or, 1),
                },
                b'-' => match next {
                    b'>' => sign!(RArrow, 2),
                    b'=' => sign!(MinusEq, 2),
                    _ => sign!(Minus, 1),
                },
                b'!' if next == b'=' => sign!(Ne, 2),
                b'!' => sign!(Bang, 1),
                b'+' if next == b'=' => sign!(PlusEq, 2),
                b'+' => sign!(Plus, 1),
                b'*' if next == b'=' => sign!(StarEq, 2),
                b'*' => sign!(Star, 1),
                b'%' if next == b'=' => sign!(PercentEq, 2),
                b'%' => sign!(Percent, 1),
                b'^' if next == b'=' => sign!(CaretEq, 2),
                b'^' => sign!(Caret, 1),
                b'#' => {
                    if matches!(next, b'#' | b'"') && self.edition >= Edition::E2024 {
                        self.fault(What::Prefix, at);
                    }
                    sign!(Pound, 1);
                }
                b'@' => sign!(At, 1),
                b'~' => sign!(Tilde, 1),
                b'?' => sign!(Question, 1),
                b'$' => sign!(Dollar, 1),
                0x80.. => at = self.beyond_ascii(at),
                _ => {
                    self.fault(What::Character, at);
                    at += 1;
                }
            }
        }
        if let Some(&bracket) = self.open.last() {
            self.fault(What::Bracket, self.out.starts[bracket as usize] as usize);
        }
        self.push(self.end, Kind::Eof, 0, 0, 0);
    }

    fn beyond_ascii(&mut self, at: usize) -> usize {
        match self.char_at(at) {
            Some(space) if is_space(space) => at + space.len_utf8(),
            Some(first) if unicode_ident::is_xid_start(first) => self.plain_name(at),
            first => {
                self.fault(What::Character, at);
                at + first.map_or(1, char::len_utf8)
            }
        }
    }

    #[inline]
    fn plain_name(&mut self, start: usize) -> usize {
        let name = self.name(start);
        self.push_name(start, Kind::Ident, &name);
        if matches!(self.byte(name.end), b'"' | b'\'' | b'#') && self.edition >= Edition::E2021 {
            self.fault(What::Prefix, start);
        }
        name.end
    }

    #[inline]
    fn push_name(&mut self, start: usize, kind: Kind, name: &Name) {
        let len = name.end - start;
        if len > usize::from(u16::MAX) {
            self.fault(What::TooLong, start);
        }
        self.push(start, kind, name.word, len, name.hash);
    }

    /// A name or literal that starts with `b`, `c`, `k` or `r`.
    fn prefixed(&mut self, start: usize) -> usize {
        let has_new_prefixes = self.edition >= Edition::E2021;
        let [first, second, third] = [0, 1, 2].map(|place| self.byte(start + place));
        match (first, second, third) {
            (b'r', b'#', _) if self.starts_name(start + 2) => self.raw_name(start, start + 2, Kind::RawIdent),
            (b'k', b'#', _) if has_new_prefixes && self.starts_name(start + 2) => {
                let name = self.name(start + 2);
                self.push_name(start, Kind::ForcedKeyword, &name);
                name.end
            }
            (b'r', b'#' | b'"', _) => self.raw_string(start, start + 1, Kind::RawStr, Mode::Text),
            (b'b', b'\'', _) => self.char_literal(start, start + 2, Kind::Byte, Mode::Bytes),
            (b'b', b'"', _) => self.string(start, start + 2, Kind::ByteStr, Mode::Bytes),
            (b'b', b'r', b'#' | b'"') => self.raw_string(start, start + 2, Kind::RawByteStr, Mode::Bytes),
            (b'c', b'"', _) if has_new_prefixes => self.string(start, start + 2, Kind::CStr, Mode::C),
            (b'c', b'r', b'#' | b'"') if has_new_prefixes => self.raw_string(start, start + 2, Kind::RawCStr, Mode::C),
            _ => self.plain_name(start),
        }
    }

    /// `r#name` or `'r#name`, where the name itself starts at `at`.
    fn raw_name(&mut self, start: usize, at: usize, kind: Kind) -> usize {
        let name = self.name(at);
        if matches!(&self.text[at..name.end], "_" | "self" | "Self" | "super" | "crate") {
            self.fault(What::Name, start);
        }
        self.push_name(start, kind, &name);
        name.end
    }

    /// Takes a number that has only digits, or `0x` and digits, and is short. Leaves all others to `long_number`.
    #[inline]
    fn number(&mut self, start: usize) -> usize {
        let word = self.word_at(start);
        let (base, end) = if word as u16 == u16::from_le_bytes(*b"0x") {
            let digits = word >> 16;
            // An underscore in front may be the only thing there is.
            if digits as u8 == b'_' {
                return self.long_number(start);
            }
            (16, start + 2 + run_to(digits, b'f'))
        } else {
            (10, start + run_to(word, b'a' - 1))
        };
        let goes_on = matches!(self.byte(end), b'.' | b'_' | b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Z' | 0x80..);
        if goes_on || end == start + 2 && base == 16 {
            return self.long_number(start);
        }
        self.push(start, Kind::Int, base, 0, (end - start) as u32);
        end
    }

    fn long_number(&mut self, start: usize) -> usize {
        let digits = |lexer: &Self, mut at: usize| {
            let from = at;
            let mut some = false;
            while let digit @ (b'0'..=b'9' | b'_') = lexer.byte(at) {
                some |= digit != b'_';
                at += 1;
            }
            (at, some, from)
        };
        let (mut at, mut base, mut is_right) = (start, 10, true);
        let mut is_whole = false;
        match (self.byte(start), self.byte(start + 1)) {
            (b'0', prefix @ (b'b' | b'o')) => {
                base = if prefix == b'b' { 2 } else { 8 };
                let (end, some, from) = digits(self, start + 2);
                // Without digits, rustc looks no further and takes what follows as a suffix.
                is_whole = !some;
                is_right = some && self.bytes[from..end].iter().all(|&digit| digit == b'_' || digit - b'0' < base);
                at = end;
            }
            (b'0', b'x') => {
                base = 16;
                at += 2;
                let mut some = false;
                while let digit @ (b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F' | b'_') = self.byte(at) {
                    some |= digit != b'_';
                    at += 1;
                }
                is_whole = !some;
                is_right = some;
            }
            _ => (at, ..) = digits(self, start),
        }
        let mut kind = Kind::Int;
        let exponent = |lexer: &Self, at: usize| {
            let sign = usize::from(matches!(lexer.byte(at), b'+' | b'-'));
            let (end, some, _) = digits(lexer, at + sign);
            (end, some)
        };
        match self.byte(at) {
            _ if is_whole => {}
            // `1..2` is a range, and `1.max(2)` a call.
            b'.' if self.byte(at + 1) != b'.' && !self.starts_name(at + 1) => {
                kind = Kind::Float;
                at += 1;
                if self.byte(at).is_ascii_digit() {
                    (at, ..) = digits(self, at);
                    if matches!(self.byte(at), b'e' | b'E') {
                        (at, is_right) = exponent(self, at + 1);
                    }
                }
            }
            b'e' | b'E' => {
                kind = Kind::Float;
                (at, is_right) = exponent(self, at + 1);
            }
            _ => {}
        }
        if !is_right || (kind == Kind::Float && base != 10) {
            self.fault(What::Number, start);
        }
        self.literal(start, at, kind, base)
    }

    /// A string with escapes. Its content starts at `at`.
    fn string(&mut self, start: usize, mut at: usize, kind: Kind, mode: Mode) -> usize {
        let content = at;
        loop {
            at = self.find(at, *b"\"\\\r");
            if at >= self.end {
                self.fault(What::Unterminated, start);
                return self.end;
            }
            match self.byte(at) {
                b'"' => break,
                b'\\' => at = self.escape(at, mode, true),
                _ => {
                    self.fault(What::Content, at);
                    at += 1;
                }
            }
        }
        self.check_content(content, at, mode);
        self.literal(start, at + 1, kind, 0)
    }

    /// Bytes hold only ASCII, and C strings no zero.
    #[inline]
    fn check_content(&mut self, from: usize, to: usize, mode: Mode) {
        let wrong = match mode {
            Mode::Text => return,
            Mode::Bytes => self.bytes[from..to].iter().position(|byte| !byte.is_ascii()),
            Mode::C => self.bytes[from..to].iter().position(|&byte| byte == 0),
        };
        if let Some(place) = wrong {
            self.fault(What::Content, from + place);
        }
    }

    /// Goes past the escape that starts at `at`. A wrong one ends behind its backslash.
    fn escape(&mut self, at: usize, mode: Mode, in_string: bool) -> usize {
        let hex = |byte: u8| (byte as char).to_digit(16);
        let end = match self.byte(at + 1) {
            b'n' | b'r' | b't' | b'\\' | b'\'' | b'"' => Some(at + 2),
            b'0' if mode != Mode::C => Some(at + 2),
            b'x' => match (hex(self.byte(at + 2)), hex(self.byte(at + 3))) {
                (Some(high), Some(low)) => match (mode, high * 16 + low) {
                    (Mode::Text, 0x80..) | (Mode::C, 0) => None,
                    _ => Some(at + 4),
                },
                _ => None,
            },
            b'u' if mode != Mode::Bytes => self
                .unicode_escape(at + 2)
                .filter(|&(_, value)| char::from_u32(value).is_some() && (value != 0 || mode != Mode::C))
                .map(|(end, _)| end),
            // Skips the end of the line and the white space at the start of the next ones.
            b'\n' if in_string => {
                let space = self.bytes[at + 2..].iter().take_while(|byte| matches!(byte, b' ' | b'\t' | b'\n' | b'\r'));
                Some(at + 2 + space.count())
            }
            _ => None,
        };
        end.unwrap_or_else(|| {
            self.fault(What::Escape, at);
            // rustc finds the end of the string before it looks at escapes.
            at + 1
        })
    }

    /// The number in `{1F_600}`, which starts at `at`, and where the escape ends.
    fn unicode_escape(&self, at: usize) -> Option<(usize, u32)> {
        if self.byte(at) != b'{' {
            return None;
        }
        let (mut value, mut digits) = (0, 0);
        let mut at = at + 1;
        loop {
            match self.byte(at) {
                b'_' if digits > 0 => {}
                b'}' if digits > 0 => return Some((at + 1, value)),
                byte => {
                    value = value * 16 + (byte as char).to_digit(16)?;
                    digits += 1;
                    if digits > 6 {
                        return None;
                    }
                }
            }
            at += 1;
        }
    }

    /// A raw string whose `#` or quote stands at `at`.
    fn raw_string(&mut self, start: usize, mut at: usize, kind: Kind, mode: Mode) -> usize {
        let hashes = self.bytes[at..].iter().take_while(|&&byte| byte == b'#').count();
        at += hashes;
        if self.byte(at) != b'"' || hashes > 255 {
            self.fault(What::RawString, start);
            return self.end;
        }
        at += 1;
        let content = at;
        loop {
            at = self.find(at, *b"\"\r");
            if at >= self.end {
                self.fault(What::RawString, start);
                return self.end;
            }
            if self.byte(at) == b'\r' {
                self.fault(What::Content, at);
            } else if self.bytes[at + 1..].iter().take(hashes).all(|&byte| byte == b'#') {
                break;
            }
            at += 1;
        }
        self.check_content(content, at, mode);
        self.literal(start, at + 1 + hashes, kind, hashes as u8)
    }

    fn lifetime_or_char(&mut self, start: usize) -> usize {
        let at = start + 1;
        let first = self.byte(at);
        let len = if first < 0x80 { 1 } else { self.char_at(at).map_or(1, char::len_utf8) };
        let is_digit = first.is_ascii_digit();
        if self.byte(at + len) == b'\'' {
            return self.char_literal(start, at, Kind::Char, Mode::Text);
        }
        if !(is_digit || self.starts_name(at)) {
            return match self.odd_lifetime(start, at) {
                Some(end) => end,
                None => self.char_literal(start, at, Kind::Char, Mode::Text),
            };
        }
        if first == b'r' && self.byte(at + 1) == b'#' && self.starts_name(at + 2) && self.edition >= Edition::E2021 {
            let end = self.raw_name(start, at + 2, Kind::RawLifetime);
            if self.byte(end) == b'\'' {
                self.fault(What::CharacterCount, start);
            }
            return end;
        }
        let name = self.name(at);
        match self.byte(name.end) {
            0x80.. if !is_digit => {
                if let Some(end) = self.odd_lifetime(start, name.end) {
                    return end;
                }
            }
            b'\'' => {
                self.fault(What::CharacterCount, start);
                self.push(start, Kind::Char, 0, 0, (name.end + 1 - start) as u32);
                return name.end + 1;
            }
            b'#' if self.edition >= Edition::E2021 => self.fault(What::Prefix, start),
            _ => {}
        }
        if is_digit {
            self.fault(What::Name, start);
        }
        self.push_name(start, Kind::Lifetime, &name);
        name.end
    }

    /// Before 2021, rustc takes `'a😀#`. It sees an unknown prefix, which is only a lint there, and forgets the emoji, which it
    /// reports in all other names. We do not know which characters are emoji, so rustc has to read a file with such a
    /// lifetime. `from` is where it stops being a name. Returns where the lifetime ends, if it is one.
    #[cold]
    fn odd_lifetime(&mut self, start: usize, from: usize) -> Option<usize> {
        let is_part = |c: char| c.is_ascii_alphanumeric() || c == '_' || !c.is_ascii() && !is_space(c);
        let mut end = from;
        while let Some(c) = self.char_at(end).filter(|&c| is_part(c)) {
            end += c.len_utf8();
        }
        if self.edition >= Edition::E2021 || end == from || self.byte(end) != b'#' {
            return None;
        }
        self.fault(What::OddLifetime, start);
        self.push(start, Kind::Lifetime, 0, end - start, 0);
        Some(end)
    }

    /// A character in quotes, which starts at `at`.
    fn char_literal(&mut self, start: usize, at: usize, kind: Kind, mode: Mode) -> usize {
        let end = match (self.byte(at), self.char_at(at)) {
            (b'\\', _) => self.escape(at, mode, false),
            (0x80.., Some(char)) => {
                if mode == Mode::Bytes {
                    self.fault(What::Content, at);
                }
                at + char.len_utf8()
            }
            (first, _) => {
                if matches!(first, b'\n' | b'\t' | b'\r' | b'\'') {
                    self.fault(What::Content, at);
                }
                at + 1
            }
        };
        if self.byte(end) == b'\'' {
            return self.literal(start, end + 1, kind, 0);
        }
        // Wrong in any case. rustc looks for the closing quote in the same line, up to what may be a comment.
        let mut end = at;
        loop {
            match self.byte(end) {
                b'\'' => break,
                b'\\' => end += 2,
                b'\n' if self.byte(end + 1) == b'\'' => end += 1,
                byte if byte == b'/' || byte == b'\n' || end >= self.end => {
                    self.fault(What::Unterminated, start);
                    return self.end;
                }
                _ => end += 1,
            }
        }
        self.fault(What::CharacterCount, start);
        self.literal(start, end + 1, kind, 0)
    }

    fn line_comment(&mut self, start: usize) -> usize {
        let end = self.find(start + 2, *b"\n");
        let kind = match (self.byte(start + 2), self.byte(start + 3)) {
            (b'!', _) => Kind::InnerLineDoc,
            (b'/', third) if third != b'/' => Kind::OuterLineDoc,
            _ => return end,
        };
        self.documentation(start, end, kind)
    }

    fn block_comment(&mut self, start: usize) -> usize {
        let Some(end) = self.block_comment_end(start) else {
            self.fault(What::Comment, start);
            return self.end;
        };
        let kind = match (self.byte(start + 2), self.byte(start + 3)) {
            (b'!', _) => Kind::InnerBlockDoc,
            (b'*', third) if third != b'*' && third != b'/' => Kind::OuterBlockDoc,
            _ => return end,
        };
        self.documentation(start, end, kind)
    }

    fn documentation(&mut self, start: usize, end: usize, kind: Kind) -> usize {
        if self.bytes[start..end].contains(&b'\r') {
            self.fault(What::Content, self.find(start, *b"\r"));
        }
        self.push(start, kind, 0, 0, (end - start) as u32);
        end
    }

    #[inline]
    fn open(&mut self, at: usize, kind: Kind) -> usize {
        self.open.push(self.out.list.len() as u32);
        self.push(at, kind, 0, 1, 0);
        at + 1
    }

    #[inline]
    fn close(&mut self, at: usize, kind: Kind) -> usize {
        let place = self.out.list.len() as u32;
        let partner = self.open.pop_if(|&mut open| self.out.list[open as usize].kind.partner() == Some(kind));
        let away = partner.map_or(0, |open| place - open);
        match partner {
            Some(open) => self.out.list[open as usize].payload = away,
            None => self.fault(What::Bracket, at),
        }
        self.push(at, kind, 0, 1, away);
        at + 1
    }
}

/// Whether normalization (NFC) leaves a letter alone, whatever is around it. Says so only for the letters of ASCII and of the
/// most common scripts. Unicode promises that this never changes.
fn stays_as_it_is(letter: char) -> bool {
    matches!(
        letter,
        '\0'..='\u{7f}'
            | '\u{aa}' | '\u{b5}' | '\u{ba}'
            // Latin, Greek and Cyrillic.
            | '\u{c0}'..='\u{2af}'
            | '\u{370}'..='\u{373}' | '\u{376}' | '\u{377}' | '\u{37b}'..='\u{37d}' | '\u{37f}' | '\u{386}'
            | '\u{388}'..='\u{482}' | '\u{48a}'..='\u{52f}'
            | '\u{1e00}'..='\u{1eff}'
            // Kana, the common Chinese characters and Hangul.
            | '\u{3041}'..='\u{3096}' | '\u{30a1}'..='\u{30fa}' | '\u{4e00}'..='\u{9fff}' | '\u{ac00}'..='\u{d7a3}'
    )
}

/// `Pattern_White_Space` of Unicode, which never changes.
fn is_space(c: char) -> bool {
    matches!(c, '\t'..='\r' | ' ' | '\u{85}' | '\u{200e}' | '\u{200f}' | '\u{2028}' | '\u{2029}')
}

// The longest look ahead is in `escape`: a word that starts at the last byte of the text.
const _: () = assert!(PADDING >= 16);

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(text: &str, edition: Edition) -> (Vec<(Kind, String)>, Vec<What>) {
        let text = Text::from_str(text);
        let tokens = lex(&text, edition);
        let list = (0..tokens.list.len() as u32 - 1)
            .map(|token| (tokens.list[token as usize].kind, tokens.text(&text, token).to_owned()));
        (list.collect(), tokens.faults.iter().map(|fault| fault.what).collect())
    }

    fn right(text: &str, edition: Edition) -> Vec<(Kind, String)> {
        let (list, faults) = kinds(text, edition);
        assert_eq!(faults, [], "{text:?}");
        list
    }

    fn assert_kinds(text: &str, edition: Edition, wanted: &[(Kind, &str)]) {
        let found = right(text, edition);
        let found: Vec<_> = found.iter().map(|(kind, text)| (*kind, text.as_str())).collect();
        assert_eq!(found, wanted, "{text:?} in {edition:?}");
    }

    #[test]
    fn names_end_where_a_slow_search_says() {
        // Every byte at every place of a word, against the definition.
        for place in 0..8 {
            for byte in 0..=255u8 {
                let mut bytes = *b"aZ_09zAb";
                bytes[place] = byte;
                let is_part = byte.is_ascii_alphanumeric() || byte == b'_';
                assert_eq!(name_run(u64::from_le_bytes(bytes)), if is_part { 8 } else { place }, "{bytes:?}");
            }
        }
    }

    #[test]
    fn a_hash_depends_on_the_text_only() {
        let names =
            ["a", "abcdefg", "abcdefgh", "abcdefghi", "abcdefghijklmnopq", "größe", "fn", "continue", "naïveté_x"];
        for name in names {
            for text in [
                format!("{name} "),
                format!("  {name}+1"),
                format!("x;{name}"),
                format!("'{name}"),
                format!("r#{name}"),
            ] {
                let text = Text::from_str(&text);
                let tokens = lex(&text, Edition::E2024);
                assert_eq!(tokens.faults, [], "{}", text.as_str());
                let hashes: Vec<_> = tokens.list.iter().filter_map(|token| token.hash()).collect();
                assert!(hashes.contains(&hash_of(name)), "{} in {:?}", name, text.as_str());
            }
        }
        assert_ne!(hash_of("ab"), hash_of("ba"));
        assert_ne!(hash_of("abcdefghi"), hash_of("abcdefgh"));
    }

    #[test]
    fn only_letters_that_may_change_make_a_name_uncertain() {
        for (text, word) in [
            ("größe", Word::None),
            ("ẕ0", Word::None),
            ("имя", Word::None),
            ("名前", Word::None),
            ("이름", Word::None),
            // The accent is a letter of its own, or the sign is another way to write `Å`.
            ("e\u{301}", Word::Unicode),
            ("\u{212b}", Word::Unicode),
            ("ক", Word::Unicode),
        ] {
            assert_eq!(lex(&Text::from_str(text), Edition::E2024).list[0].word(), word, "{text}");
        }
    }

    #[test]
    fn every_known_word_is_known() {
        for &(text, word) in WORDS {
            let tokens = lex(&Text::from_str(text), Edition::E2024);
            assert_eq!(tokens.list[0].word(), word, "{text}");
            let longer = lex(&Text::from_str(&format!("{text}x r#{text}y")), Edition::E2024);
            assert!(longer.list.iter().all(|token| token.word() == Word::None), "{text}");
        }
    }

    #[test]
    fn lifetimes_and_characters() {
        use Kind::*;
        assert_kinds(
            "'a 'a' 'ab, '\\'' '\"' 'é' '\\u{1F_600}' 'static 'é",
            Edition::E2021,
            &[
                (Lifetime, "'a"),
                (Char, "'a'"),
                (Lifetime, "'ab"),
                (Comma, ","),
                (Char, "'\\''"),
                (Char, "'\"'"),
                (Char, "'é'"),
                (Char, "'\\u{1F_600}'"),
                (Lifetime, "'static"),
                (Lifetime, "'é"),
            ],
        );
        assert_kinds("b'x' b'\\xff' b'\\''", Edition::E2015, &[(Byte, "b'x'"), (Byte, "b'\\xff'"), (Byte, "b'\\''")]);
        assert_kinds("'r#in", Edition::E2021, &[(RawLifetime, "'r#in")]);
        assert_kinds("'r#in", Edition::E2018, &[(Lifetime, "'r"), (Pound, "#"), (Ident, "in")]);
    }

    #[test]
    fn numbers_ranges_and_calls() {
        use Kind::*;
        assert_kinds(
            "1..2 1.max 1. 1.5e-3f32 0x1f_u8 1e5 0b10 1._x 0 x.0.1",
            Edition::E2024,
            &[
                (Int, "1"),
                (DotDot, ".."),
                (Int, "2"),
                (Int, "1"),
                (Dot, "."),
                (Ident, "max"),
                (Float, "1."),
                (Float, "1.5e-3f32"),
                (Int, "0x1f_u8"),
                (Float, "1e5"),
                (Int, "0b10"),
                (Int, "1"),
                (Dot, "."),
                (Ident, "_x"),
                (Int, "0"),
                (Ident, "x"),
                (Dot, "."),
                (Float, "0.1"),
            ],
        );
        let tokens = lex(&Text::from_str("1.5e-3f32 0x1f 7u8"), Edition::E2024);
        assert_eq!(tokens.list.iter().map(|token| token.suffix()).collect::<Vec<_>>(), [3, 0, 2, 0]);
    }

    #[test]
    fn short_numbers_are_read_like_long_ones() {
        const BYTES: &[u8] = b"019_xbeafFgu.+ ";
        let mut taken = 0;
        for len in 0..5 {
            for number in 0..BYTES.len().pow(len) {
                let rest = (0..len).map(|place| BYTES[number / BYTES.len().pow(place) % BYTES.len()] as char);
                let rest: String = rest.collect();
                for front in ["0", "7", "0x", "0x123", "12345", "0x12345"] {
                    let text = Text::from_str(&format!("{front}{rest}"));
                    let read = |number: fn(&mut Lexer, usize) -> usize| {
                        let bytes = text.padded().as_bytes();
                        let (edition, open, out) = (Edition::E2021, Vec::new(), Tokens::default());
                        let mut lexer = Lexer { text: text.padded(), bytes, end: text.len(), edition, open, out };
                        (number(&mut lexer, 0), lexer.out.list, lexer.out.starts, lexer.out.faults)
                    };
                    let long = read(|lexer, at| lexer.long_number(at));
                    taken += usize::from(long.1[0].kind == Kind::Int && long.1[0].short == 0);
                    assert_eq!(read(|lexer, at| lexer.number(at)), long, "{}", text.as_str());
                }
            }
        }
        assert!(taken > 10_000, "{taken}");
    }

    #[test]
    fn strings_and_their_prefixes() {
        use Kind::*;
        assert_kinds(
            "\"a\\\\\"b\"\" r#\"x\"y\"#s br##\"a\"#\"## b\"\\xff\" \"\\\n   c\"",
            Edition::E2015,
            &[
                // A name right behind a string is its suffix.
                (Str, r#""a\\"b"#),
                (Str, r#""""#),
                (RawStr, r###"r#"x"y"#s"###),
                (RawByteStr, r###"br##"a"#"##"###),
                (ByteStr, r#"b"\xff""#),
                (Str, "\"\\\n   c\""),
            ],
        );
        assert_kinds(
            r##"c"a" cr#"b"# k#fn r#fn"##,
            Edition::E2021,
            &[(CStr, r#"c"a""#), (RawCStr, r##"cr#"b"#"##), (ForcedKeyword, "k#fn"), (RawIdent, "r#fn")],
        );
        // Older editions know no other prefixes, and take them for names.
        assert_kinds(
            r##"c"a" k#fn z"b" #"c"#"##,
            Edition::E2018,
            &[
                (Ident, "c"),
                (Str, r#""a""#),
                (Ident, "k"),
                (Pound, "#"),
                (Ident, "fn"),
                (Ident, "z"),
                (Str, r#""b""#),
                (Pound, "#"),
                (Str, r#""c""#),
                (Pound, "#"),
            ],
        );
    }

    #[test]
    fn signs_are_as_long_as_possible() {
        let signs = "= < <= == != >= > && || ! ~ + - * / % ^ & | << >> += -= *= /= %= ^= &= |= <<= >>= @ . .. ... ..= , ; \
                     : :: -> <- => # $ ?";
        for sign in signs.split_whitespace() {
            let found = right(sign, Edition::E2024);
            assert_eq!(found.len(), 1, "{sign}: {found:?}");
        }
        use Kind::*;
        assert_kinds(
            "....a&&&b>>>=c-->d",
            Edition::E2024,
            &[
                (DotDotDot, "..."),
                (Dot, "."),
                (Ident, "a"),
                (AndAnd, "&&"),
                (And, "&"),
                (Ident, "b"),
                (Shr, ">>"),
                (Ge, ">="),
                (Ident, "c"),
                (Minus, "-"),
                (RArrow, "->"),
                (Ident, "d"),
            ],
        );
    }

    #[test]
    fn comments_vanish_and_documentation_stays() {
        use Kind::*;
        let text = "//! a\n/// b\n//// c\n// d\n/** e */ /*** f */ /**/ /*! g */ /* /* h */ */ x/***/";
        assert_kinds(
            text,
            Edition::E2024,
            &[
                (InnerLineDoc, "//! a"),
                (OuterLineDoc, "/// b"),
                (OuterBlockDoc, "/** e */"),
                (InnerBlockDoc, "/*! g */"),
                (Ident, "x"),
            ],
        );
    }

    #[test]
    fn a_first_line_for_the_system_is_skipped() {
        for (text, wanted) in
            [("#!/usr/bin/env run\nx", 1), ("#! /* a */ // b\n [allow(x)] y", 9), ("#!\n/// a\nx", 2), ("#![x]", 5)]
        {
            assert_eq!(right(text, Edition::E2021).len(), wanted, "{text:?}");
        }
    }

    #[test]
    fn brackets_know_their_partners() {
        let text = Text::from_str("a(b[c]{d}())e");
        let tokens = lex(&text, Edition::E2024);
        assert_eq!(tokens.faults, []);
        for bracket in 0..tokens.list.len() as u32 {
            let kind = tokens.list[bracket as usize].kind;
            if kind.is_open() {
                let partner = tokens.partner(bracket);
                assert_eq!(Some(tokens.list[partner as usize].kind), kind.partner());
                assert_eq!(tokens.partner(partner), bracket);
            }
        }
        assert_eq!(tokens.text(&text, tokens.partner(1)), ")");
        assert_eq!(tokens.partner(1), 11);
    }

    #[test]
    fn rustc_has_to_look_at_a_lifetime_with_an_emoji() {
        let first =
            |text, edition| lex(&Text::from_str(text), edition).faults.first().map(|fault| (fault.what, fault.at));
        for text in ["x 'a😀#", "x 'aE😀br#;", "x '😀#!", "x '😀b1#"] {
            assert_eq!(first(text, Edition::E2018), Some((What::OddLifetime, 2)), "{text}");
            // From 2021 on, a prefix that does not exist is an error.
            assert!(first(text, Edition::E2021).is_some_and(|(what, _)| what != What::OddLifetime), "{text}");
        }
        for text in ["'a😀 #", "'1😀#", "'a😀'#", "a😀#", "'+#"] {
            assert!(first(text, Edition::E2018).is_some_and(|(what, _)| what != What::OddLifetime), "{text}");
        }
        assert_eq!(first("'a # 'é# '😀'#", Edition::E2018), None);
    }

    #[test]
    fn what_rustc_rejects_is_a_fault() {
        use What::*;
        for (text, edition, what) in [
            ("a \u{1} b", Edition::E2024, Character),
            ("a ` b", Edition::E2024, Character),
            ("x /* /* */", Edition::E2024, Comment),
            ("\"a", Edition::E2024, Unterminated),
            ("\"a\\", Edition::E2024, Escape),
            ("'+\nb", Edition::E2024, Unterminated),
            ("'+x'", Edition::E2024, CharacterCount),
            ("'ab'", Edition::E2024, CharacterCount),
            ("'\t'", Edition::E2024, Content),
            ("\"\\q\"", Edition::E2024, Escape),
            ("\"\\x80\"", Edition::E2024, Escape),
            ("\"\\u{110000}\"", Edition::E2024, Escape),
            ("\"\\u{D800}\"", Edition::E2024, Escape),
            ("\"\\u{1234567}\"", Edition::E2024, Escape),
            ("b\"\\u{61}\"", Edition::E2024, Escape),
            ("b\"é\"", Edition::E2024, Content),
            ("c\"\\0\"", Edition::E2024, Escape),
            ("\"a\rb\"", Edition::E2024, Content),
            ("/// a\rb", Edition::E2024, Content),
            ("a\"b\"", Edition::E2021, Prefix),
            ("a#", Edition::E2021, Prefix),
            ("#\"b\"#", Edition::E2024, Prefix),
            ("##", Edition::E2024, Prefix),
            ("r##\"a\"#", Edition::E2024, RawString),
            ("r#\"", Edition::E2024, RawString),
            ("r#+", Edition::E2024, RawString),
            ("0b12", Edition::E2024, Number),
            ("0x", Edition::E2024, Number),
            ("0x1.5", Edition::E2024, Number),
            ("1e", Edition::E2024, Number),
            ("\"a\"_", Edition::E2024, Suffix),
            ("r#self", Edition::E2024, Name),
            ("'1a", Edition::E2024, Name),
            ("(a]", Edition::E2024, Bracket),
            ("a}", Edition::E2024, Bracket),
            ("{", Edition::E2024, Bracket),
            ("// \u{202e} a", Edition::E2024, Direction),
            ("---\na\n---\n", Edition::E2024, FrontMatter),
        ] {
            let (_, faults) = kinds(text, edition);
            assert_eq!(faults.first(), Some(&what), "{text:?} in {edition:?}: {faults:?}");
        }
    }

    #[test]
    fn no_text_makes_it_panic() {
        // Pieces that start something, in every order. Most of the results are wrong programs.
        let pieces = [
            "'", "\"", "\\", "r", "#", "b", "c", "/", "*", "é", "\u{202e}", "{", "}", "0x", "1e", ".", "\r", "\n",
            "\0", "k",
        ];
        for first in pieces {
            for second in pieces {
                for third in pieces {
                    for fourth in pieces {
                        let text = Text::from_str(&[first, second, third, fourth].concat());
                        for edition in [Edition::E2015, Edition::E2024] {
                            let tokens = lex(&text, edition);
                            assert_eq!(tokens.list.len(), tokens.starts.len());
                            let mut last = 0;
                            for token in 0..tokens.list.len() as u32 {
                                let place = tokens.place(token);
                                assert!(last <= place.start && place.end <= text.len(), "{:?}", text.as_str());
                                assert!(text.as_str().get(place.clone()).is_some(), "{:?}", text.as_str());
                                last = place.end;
                            }
                        }
                    }
                }
            }
        }
    }
}
