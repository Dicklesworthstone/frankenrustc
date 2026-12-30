//! What literals stand for.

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
            let sources = [(0, &text)];
            assert_eq!(string(tokens.view(&sources), 0).as_deref(), value, "{written}");
        }
    }
}
