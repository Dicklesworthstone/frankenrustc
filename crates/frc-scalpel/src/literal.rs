//! What literals stand for.
//!
//! After `LitKind::from_token_lit` in `rustc_ast/src/literal.rs`, and for `concat!` after
//! `rustc_builtin_macros/src/concat.rs`, at 6f5af70d5 (MIT or Apache-2.0).

use std::borrow::Cow;

use crate::token::{Kind, View};

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Meaning<'t> {
    Text(Cow<'t, str>),
    Bytes(Cow<'t, [u8]>),
    /// With the zero at its end.
    CText(Vec<u8>),
    Byte(u8),
    Char(char),
    Bool(bool),
    /// The type is that of the suffix, or empty.
    Int(u128, &'t str),
    /// The digits without `_`, and the type like that of an integer.
    Float(Cow<'t, str>, &'t str),
}

/// The value of a literal. `None` if the token is none, or if the compiler would complain: about its suffix, or because it
/// is too large.
pub fn value<'t>(tokens: View<'t>, token: u32) -> Option<Meaning<'t>> {
    let (what, text) = (tokens.list[token as usize], tokens.text(token));
    if what.is_unknown() {
        return None;
    }
    let (text, suffix) = text.split_at(text.len() - what.suffix());
    if !suffix.is_empty() && !matches!(what.kind, Kind::Int | Kind::Float) {
        return None;
    }
    // What stands between the quotes, with so many bytes in front of them.
    let quoted = |before: usize| &text[before + 1..text.len() - 1];
    let raw = |before: usize| {
        let around = 1 + usize::from(what.hashes());
        &text[before + around + 1..text.len() - around]
    };
    let is_float = |suffix| matches!(suffix, "f16" | "f32" | "f64" | "f128");
    let digits = || if text.contains('_') { Cow::Owned(text.replace('_', "")) } else { Cow::Borrowed(text) };
    Some(match what.kind {
        Kind::Str => Meaning::Text(unescaped(quoted(0))),
        Kind::RawStr => Meaning::Text(Cow::Borrowed(raw(0))),
        Kind::DocStr => Meaning::Text(Cow::Borrowed(text)),
        Kind::ByteStr => Meaning::Bytes(match quoted(1) {
            text if text.contains('\\') => Cow::Owned(unescaped_bytes(text)),
            text => Cow::Borrowed(text.as_bytes()),
        }),
        Kind::RawByteStr => Meaning::Bytes(Cow::Borrowed(raw(1).as_bytes())),
        Kind::CStr | Kind::RawCStr => {
            let mut bytes = if what.kind == Kind::CStr { unescaped_bytes(quoted(1)) } else { raw(1).into() };
            bytes.push(0);
            Meaning::CText(bytes)
        }
        Kind::Byte => Meaning::Byte(*unescaped_bytes(quoted(1)).first()?),
        Kind::Char => Meaning::Char(unescaped(quoted(0)).chars().next()?),
        Kind::Float => (suffix.is_empty() || is_float(suffix)).then(|| Meaning::Float(digits(), suffix))?,
        Kind::Int => {
            let digits = digits();
            let (base, start) = match digits.get(..2) {
                Some("0x") => (16, 2),
                Some("0o") => (8, 2),
                Some("0b") => (2, 2),
                _ => (10, 0),
            };
            if is_float(suffix) {
                return (base == 10).then_some(Meaning::Float(digits, suffix));
            }
            let bits = suffix.strip_prefix(['i', 'u']);
            let is_right =
                suffix.is_empty() || bits.is_some_and(|bits| matches!(bits, "8" | "16" | "32" | "64" | "128" | "size"));
            let value = u128::from_str_radix(&digits[start..], base).ok()?;
            is_right.then_some(Meaning::Int(value, suffix))?
        }
        Kind::Ident if matches!(text, "true" | "false") => Meaning::Bool(text == "true"),
        _ => return None,
    })
}

/// The text that a string stands for, or `None` if the token is no string. Those of bytes and of C are none.
pub fn string<'t>(tokens: View<'t>, token: u32) -> Option<Cow<'t, str>> {
    if let Some(Meaning::Text(text)) = value(tokens, token) { Some(text) } else { None }
}

/// What `concat!` makes of a literal. `None` if that is wrong, as it is for bytes.
pub fn shown(value: Meaning<'_>) -> Option<String> {
    match value {
        Meaning::Text(text) | Meaning::Float(text, _) => Some(text.into_owned()),
        Meaning::Char(value) => Some(value.to_string()),
        Meaning::Bool(value) => Some(value.to_string()),
        Meaning::Int(value, _) => Some(value.to_string()),
        Meaning::Bytes(_) | Meaning::CText(_) | Meaning::Byte(_) => None,
    }
}

/// A part of what stands between quotes.
enum Part<'t> {
    Plain(&'t str),
    Char(char),
    /// `\x41`. In text it is less than 128.
    Byte(u8),
}

/// Takes the escapes out of a text. The lexer has seen that all of them are right.
fn unescape<'t>(text: &'t str, mut add: impl FnMut(Part<'t>)) {
    let mut rest = text;
    while let Some(at) = rest.find('\\') {
        add(Part::Plain(&rest[..at]));
        let escape = &rest[at + 1..];
        let len = match escape.as_bytes()[0] {
            b'x' => {
                add(Part::Byte(u8::from_str_radix(&escape[1..3], 16).expect("the lexer has seen it")));
                3
            }
            b'u' => {
                let end = escape.find('}').expect("the lexer has seen it");
                let digits = escape[2..end].replace('_', "");
                let value = u32::from_str_radix(&digits, 16).ok().and_then(char::from_u32);
                add(Part::Char(value.expect("the lexer has seen it")));
                end + 1
            }
            // The end of a line, and all white space behind it.
            b'\n' => escape.len() - escape.trim_start_matches([' ', '\t', '\n', '\r']).len(),
            other => {
                add(Part::Char(match other {
                    b'n' => '\n',
                    b'r' => '\r',
                    b't' => '\t',
                    b'0' => '\0',
                    other => char::from(other),
                }));
                1
            }
        };
        rest = &escape[len..];
    }
    add(Part::Plain(rest));
}

fn unescaped(text: &str) -> Cow<'_, str> {
    if !text.contains('\\') {
        return Cow::Borrowed(text);
    }
    let mut made = String::with_capacity(text.len());
    unescape(text, |part| match part {
        Part::Plain(text) => made.push_str(text),
        Part::Char(value) => made.push(value),
        Part::Byte(value) => made.push(char::from(value)),
    });
    Cow::Owned(made)
}

fn unescaped_bytes(text: &str) -> Vec<u8> {
    let mut made = Vec::with_capacity(text.len());
    unescape(text, |part| match part {
        Part::Plain(text) => made.extend_from_slice(text.as_bytes()),
        Part::Char(value) => made.extend_from_slice(value.encode_utf8(&mut [0; 4]).as_bytes()),
        Part::Byte(value) => made.push(value),
    });
    made
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lex::{Edition, lex};
    use crate::text::Text;

    #[test]
    fn literals_mean_what_the_language_says() {
        let text = |text: &'static str| Some(Meaning::Text(text.into()));
        let bytes = |bytes: &'static [u8]| Some(Meaning::Bytes(bytes.into()));
        let c_text = |bytes: &'static [u8]| Some(Meaning::CText(bytes.into()));
        let float = |digits: &'static str, suffix| Some(Meaning::Float(digits.into(), suffix));
        for (written, meaning) in [
            (r#""""#, text("")),
            (r#""a b""#, text("a b")),
            (r#""\n\r\t\0\\\'\"\x41\u{1F_600}é""#, text("\n\r\t\0\\'\"A\u{1f600}é")),
            ("\"a\\\n  \t\n b\\\\\"", text("ab\\")),
            (r##"r"\n""##, text("\\n")),
            (r###"r##"a"#b"##"###, text("a\"#b")),
            (r#""a"suffix"#, None),
            (r#"b"a""#, bytes(b"a")),
            (r#"b"\xfF\n\"""#, bytes(b"\xff\n\"")),
            (r###"br#"\n"a"#"###, bytes(b"\\n\"a")),
            (r#"c"a""#, c_text(b"a\0")),
            (r#"c"é\xff\u{e9}""#, c_text(b"\xc3\xa9\xff\xc3\xa9\0")),
            (r###"cr#"\n"#"###, c_text(b"\\n\0")),
            ("'a'", Some(Meaning::Char('a'))),
            ("'\\''", Some(Meaning::Char('\''))),
            ("'é'", Some(Meaning::Char('é'))),
            ("'a'x", None),
            ("b'a'", Some(Meaning::Byte(b'a'))),
            (r"b'\xfe'", Some(Meaning::Byte(254))),
            ("0x_Fe_u8", Some(Meaning::Int(254, "u8"))),
            ("0b1_01", Some(Meaning::Int(5, ""))),
            ("0o17usize", Some(Meaning::Int(15, "usize"))),
            ("007", Some(Meaning::Int(7, ""))),
            ("340282366920938463463374607431768211455", Some(Meaning::Int(u128::MAX, ""))),
            ("340282366920938463463374607431768211456", None),
            ("1u7", None),
            ("1_0f32", float("10", "f32")),
            ("0x1f32", Some(Meaning::Int(0x1f32, ""))),
            ("1_0.50e1_0", float("10.50e10", "")),
            ("1.0f64", float("1.0", "f64")),
            ("1.0u8", None),
            ("true", Some(Meaning::Bool(true))),
            ("truth", None),
            ("+", None),
        ] {
            let text = Text::from_str(written);
            let tokens = lex(&text, Edition::E2021);
            assert!(tokens.faults.is_empty(), "{written}");
            assert_eq!(value(tokens.view(&text), 0), meaning, "{written}");
        }
    }
}
