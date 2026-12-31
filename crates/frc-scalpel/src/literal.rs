//! What literals stand for.
//!
//! Which suffixes are right, and how `concat!` writes a literal: after `rustc_ast/src/literal.rs` and
//! `rustc_builtin_macros/src/concat.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::borrow::Cow;

use crate::token::{Kind, View};

/// The text that a string stands for, or `None` if the token is no string. Those of bytes and of C are none.
pub fn string<'t>(tokens: View<'t>, token: u32) -> Option<Cow<'t, str>> {
    let (what, text) = (tokens.list[token as usize], tokens.text(token));
    let text = &text[..text.len() - what.suffix()];
    match what.kind {
        Kind::Str => Some(unescaped(&text[1..text.len() - 1])),
        Kind::RawStr => {
            let around = usize::from(what.hashes()) + 1;
            Some(Cow::Borrowed(&text[around + 1..text.len() - around]))
        }
        Kind::DocStr => Some(Cow::Borrowed(text)),
        _ => None,
    }
}

/// What `concat!` makes of a literal. `None` if that is wrong, as it is for bytes, or if the suffix is.
pub fn shown(tokens: View<'_>, token: u32) -> Option<String> {
    if let Some(text) = string(tokens, token) {
        return Some(text.into_owned());
    }
    let (what, text) = (tokens.list[token as usize], tokens.text(token));
    let (text, suffix) = text.split_at(text.len() - what.suffix());
    let is_float = |suffix| matches!(suffix, "f16" | "f32" | "f64" | "f128");
    match what.kind {
        Kind::Char if suffix.is_empty() => Some(unescaped(&text[1..text.len() - 1]).into_owned()),
        Kind::Float => (suffix.is_empty() || is_float(suffix)).then(|| text.replace('_', "")),
        Kind::Int => {
            let digits = text.replace('_', "");
            let (base, start) = match digits.get(..2) {
                Some("0x") => (16, 2),
                Some("0o") => (8, 2),
                Some("0b") => (2, 2),
                _ => (10, 0),
            };
            if is_float(suffix) {
                return (base == 10).then_some(digits);
            }
            let is_int = suffix.strip_prefix(['i', 'u']);
            let is_right = suffix.is_empty()
                || is_int.is_some_and(|bits| matches!(bits, "8" | "16" | "32" | "64" | "128" | "size"));
            let value = u128::from_str_radix(&digits[start..], base).ok()?;
            is_right.then(|| value.to_string())
        }
        Kind::Ident if matches!(text, "true" | "false") => Some(text.to_owned()),
        _ => None,
    }
}

/// What stands between the quotes, without escapes. The lexer has seen that all of them are right.
fn unescaped(text: &str) -> Cow<'_, str> {
    let Some(mut at) = text.find('\\') else { return Cow::Borrowed(text) };
    let mut made = String::with_capacity(text.len());
    let mut rest = text;
    loop {
        made.push_str(&rest[..at]);
        let escape = &rest[at + 1..];
        let (character, len) = match escape.as_bytes()[0] {
            b'n' => (Some('\n'), 1),
            b'r' => (Some('\r'), 1),
            b't' => (Some('\t'), 1),
            b'0' => (Some('\0'), 1),
            b'x' => (u8::from_str_radix(&escape[1..3], 16).ok().map(char::from), 3),
            b'u' => {
                let end = escape.find('}').expect("the lexer has seen it");
                let digits = escape[2..end].replace('_', "");
                (u32::from_str_radix(&digits, 16).ok().and_then(char::from_u32), end + 1)
            }
            b'\n' => (None, escape.len() - escape.trim_start_matches([' ', '\t', '\n', '\r']).len()),
            other => (Some(char::from(other)), 1),
        };
        made.extend(character);
        rest = &escape[len..];
        match rest.find('\\') {
            Some(next) => at = next,
            None => break,
        }
    }
    made.push_str(rest);
    Cow::Owned(made)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lex::{Edition, lex};
    use crate::text::Text;

    #[test]
    fn strings_are_what_the_language_says() {
        for (written, value) in [
            (r#""""#, Some("")),
            (r#""a b""#, Some("a b")),
            (r#""\n\r\t\0\\\'\"\x41\u{1F_600}é""#, Some("\n\r\t\0\\'\"A\u{1f600}é")),
            ("\"a\\\n  \t\n b\\\\\"", Some("ab\\")),
            (r##"r"\n""##, Some("\\n")),
            (r###"r##"a"#b"##"###, Some("a\"#b")),
            (r#""a"suffix"#, Some("a")),
            (r#"b"a""#, None),
            (r#"c"a""#, None),
            ("'a'", None),
            ("1", None),
            ("true", None),
        ] {
            let text = Text::from_str(written);
            let tokens = lex(&text, Edition::E2021);
            assert!(tokens.faults.is_empty(), "{written}");
            assert_eq!(string(tokens.view(&text), 0).as_deref(), value, "{written}");
        }
    }

    #[test]
    fn literals_are_shown_as_concat_writes_them() {
        for (written, value) in [
            ("\"a\\n\"", Some("a\n")),
            ("'\\''", Some("'")),
            ("'é'", Some("é")),
            ("0x_Fe_u8", Some("254")),
            ("0b1_01", Some("5")),
            ("0o17usize", Some("15")),
            ("007", Some("7")),
            ("340282366920938463463374607431768211455", Some("340282366920938463463374607431768211455")),
            ("340282366920938463463374607431768211456", None),
            ("1_0f32", Some("10")),
            ("1_0.50e1_0", Some("10.50e10")),
            ("1.0f64", Some("1.0")),
            ("1u7", None),
            ("1.0u8", None),
            ("'a'x", None),
            ("true", Some("true")),
            ("truth", None),
            ("b'a'", None),
            ("b\"a\"", None),
            ("c\"a\"", None),
        ] {
            let text = Text::from_str(written);
            let tokens = lex(&text, Edition::E2021);
            assert_eq!(shown(tokens.view(&text), 0).as_deref(), value, "{written}");
        }
    }
}
