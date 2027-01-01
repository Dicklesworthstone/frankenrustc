//! Compares how Scalpel reads the text of `format_args!` with `rustc_parse_format`, on random texts.

use frc_scalpel::format::{Align, Argument, Count, Hex, How, Part, Sign, Which, parts};
use rustc_parse_format::{self as theirs, Alignment, DebugHex, ParseMode, Piece, Position};

use super::groups::Random;

/// What texts are made of. Most of these mean something at some place behind a `{`.
const PIECES: &[&str] = &[
    "{",
    "{",
    "{",
    "{",
    "}",
    "}",
    "}",
    "}",
    "{}",
    "{:",
    "{:",
    "{:",
    "{a:",
    "{0:",
    ":",
    "a",
    "_",
    "_b",
    "é",
    "b1",
    "r#a",
    "0",
    "1",
    "42",
    "65535",
    "65536",
    "99999999999999999999",
    "$",
    "$",
    ".",
    ".",
    ".*",
    "*",
    "<",
    ">",
    "^",
    "+",
    "-",
    "#",
    "?",
    "?",
    "x",
    "X",
    "x?",
    "X?",
    "o",
    "b",
    "e",
    "E",
    "p",
    "d",
    " ",
    " ",
    "\n",
    "\u{a0}",
    "\u{2028}",
    "🦀",
    "\u{301}",
    "{{",
    "}}",
    ",",
    "=",
    "\\",
    "\"",
];

/// What can stand in an argument, in this order. Each part can also be left out.
const ARGUMENT: &[&[&str]] = &[
    &["a", "0", "7", "_b", "é"],
    &[" "],
    &[":"],
    &["<", ">", "^", "*<", "}>", "{^", "0>", "é<", "<<"],
    &["+", "-"],
    &["#"],
    &["0"],
    &["5", "12", "1$", "0$", "w$", "é$"],
    &[".3", ".*", ".2$", ".p$", ".0", "."],
    &["?", "x?", "X?", "x", "X", "o", "b", "e", "E", "p"],
    &[" ", "\n"],
];

/// A text that is right more often than not.
fn text(random: &mut Random) -> String {
    let mut text = String::new();
    for _ in 0..=random.below(3) {
        if random.below(4) == 0 {
            text += PIECES[random.below(PIECES.len())];
            continue;
        }
        text += "{";
        for part in ARGUMENT {
            if random.below(40) == 0 {
                text += PIECES[random.below(PIECES.len())];
            }
            if random.below(2) == 0 {
                text += part[random.below(part.len())];
            }
        }
        text += "}";
    }
    text
}

/// The same in our terms, or `None` if rustc complains about it.
fn read_by_rustc(text: &str) -> Option<Vec<Part<'_>>> {
    let mut parser = theirs::Parser::new(text, None, None, false, ParseMode::Format);
    let mut found = Vec::new();
    for piece in parser.by_ref() {
        found.push(match piece {
            Piece::Lit(text) => Part::Text(text),
            Piece::NextArgument(argument) => Part::Argument(of_rustc(&argument)?),
        });
    }
    parser.errors.is_empty().then_some(found)
}

fn of_rustc<'t>(argument: &theirs::Argument<'t>) -> Option<Argument<Which<'t>>> {
    let theirs::Argument { position, format, .. } = argument;
    let count = |count: &theirs::Count<'t>| match *count {
        theirs::Count::CountIs(number) => Some(Count::Is(number)),
        theirs::Count::CountIsName(name, _) => Some(Count::Of(Which::Name(name))),
        theirs::Count::CountIsParam(number) => Some(Count::Of(Which::Number(number as u16))),
        theirs::Count::CountIsStar(number) => Some(Count::Of(Which::Next(number as u32))),
        theirs::Count::CountImplied => None,
    };
    Some(Argument {
        what: match *position {
            Position::ArgumentImplicitlyIs(number) => Which::Next(number as u32),
            Position::ArgumentIs(number) => Which::Number(number as u16),
            Position::ArgumentNamed(name) => Which::Name(name),
        },
        fill: format.fill,
        align: match format.align {
            Alignment::AlignLeft => Some(Align::Left),
            Alignment::AlignRight => Some(Align::Right),
            Alignment::AlignCenter => Some(Align::Center),
            Alignment::AlignUnknown => None,
        },
        sign: format.sign.map(|sign| match sign {
            theirs::Sign::Plus => Sign::Plus,
            theirs::Sign::Minus => Sign::Minus,
        }),
        is_alternate: format.alternate,
        has_zeros: format.zero_pad,
        hex: format.debug_hex.map(|hex| match hex {
            DebugHex::Lower => Hex::Lower,
            DebugHex::Upper => Hex::Upper,
        }),
        width: count(&format.width),
        precision: count(&format.precision),
        how: match format.ty {
            "" => How::Display,
            "?" => How::Debug,
            "x" => How::LowerHex,
            "X" => How::UpperHex,
            "o" => How::Octal,
            "b" => How::Binary,
            "e" => How::LowerExp,
            "E" => How::UpperExp,
            "p" => How::Pointer,
            // The parser takes any word here, and `format_args!` complains.
            _ => return None,
        },
    })
}

/// Texts that are read in another way, and how many of all are right and have an argument.
pub fn compare(count: usize, seed: u64) -> (Vec<String>, usize) {
    let (mut wrong, mut with_argument) = (Vec::new(), 0);
    let mut random = Random(seed | 1);
    for _ in 0..count {
        let text = match random.below(2) {
            0 => (0..=random.below(9)).map(|_| PIECES[random.below(PIECES.len())]).collect(),
            _ => text(&mut random),
        };
        let (ours, theirs) = (parts(&text), read_by_rustc(&text));
        if ours != theirs {
            wrong.push(format!("{text:?}: {ours:?}, and {theirs:?} in rustc"));
        } else if ours.is_some_and(|parts| parts.iter().any(|part| matches!(part, Part::Argument(_)))) {
            with_argument += 1;
        }
    }
    (wrong, with_argument)
}
