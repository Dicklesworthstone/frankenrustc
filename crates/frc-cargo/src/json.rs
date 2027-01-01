//! Reads JSON (RFC 8259), for what Cargo prints.

use crate::value::{Table, Value};
use std::borrow::Cow;

/// How deep lists and objects may be in each other. A file that somebody made up must not use up the stack.
const DEPTH: u32 = 128;

/// Reads a text that is one value.
pub fn read(text: &str) -> Result<Value<'_>, String> {
    let mut reader = Reader { text, at: 0 };
    let value = reader.value(0)?;
    reader.skip();
    if reader.at == text.len() { Ok(value) } else { Err(reader.wrong("something behind the value")) }
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn wrong(&self, what: &str) -> String {
        format!("JSON, byte {}: {what}", self.at)
    }

    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn skip(&mut self) {
        while let Some(b' ' | b'\t' | b'\n' | b'\r') = self.peek() {
            self.at += 1;
        }
    }

    /// Takes a byte if it is the next one, after white space.
    fn takes(&mut self, byte: u8) -> bool {
        self.skip();
        let is_next = self.peek() == Some(byte);
        self.at += usize::from(is_next);
        is_next
    }

    fn value(&mut self, depth: u32) -> Result<Value<'a>, String> {
        if depth == DEPTH {
            return Err(self.wrong("too deep"));
        }
        self.skip();
        match self.peek() {
            Some(b'{') => {
                self.at += 1;
                let mut table = Table::new();
                if self.takes(b'}') {
                    return Ok(Value::Table(table));
                }
                loop {
                    self.skip();
                    let name = self.string()?;
                    if !self.takes(b':') {
                        return Err(self.wrong("no `:` after a name"));
                    }
                    let value = self.value(depth + 1)?;
                    if table.insert(name, value).is_some() {
                        return Err(self.wrong("a name twice in one object"));
                    }
                    if self.takes(b'}') {
                        return Ok(Value::Table(table));
                    }
                    if !self.takes(b',') {
                        return Err(self.wrong("neither `,` nor `}`"));
                    }
                }
            }
            Some(b'[') => {
                self.at += 1;
                let mut list = Vec::new();
                if self.takes(b']') {
                    return Ok(Value::List(list));
                }
                loop {
                    list.push(self.value(depth + 1)?);
                    if self.takes(b']') {
                        return Ok(Value::List(list));
                    }
                    if !self.takes(b',') {
                        return Err(self.wrong("neither `,` nor `]`"));
                    }
                }
            }
            Some(b'"') => self.string().map(Value::Text),
            Some(b'-' | b'0'..=b'9') => self.number(),
            _ => {
                for (word, value) in
                    [("null", Value::Nothing), ("true", Value::Bool(true)), ("false", Value::Bool(false))]
                {
                    if self.text.as_bytes()[self.at..].starts_with(word.as_bytes()) {
                        self.at += word.len();
                        return Ok(value);
                    }
                }
                Err(self.wrong("no value"))
            }
        }
    }

    fn digits(&mut self) -> Result<(), String> {
        let start = self.at;
        while let Some(b'0'..=b'9') = self.peek() {
            self.at += 1;
        }
        if self.at > start { Ok(()) } else { Err(self.wrong("no digit")) }
    }

    fn number(&mut self) -> Result<Value<'a>, String> {
        let start = self.at;
        self.at += usize::from(self.peek() == Some(b'-'));
        if self.peek() == Some(b'0') {
            self.at += 1;
        } else {
            self.digits()?;
        }
        if self.peek() == Some(b'.') {
            self.at += 1;
            self.digits()?;
        }
        if let Some(b'e' | b'E') = self.peek() {
            self.at += 1;
            self.at += usize::from(matches!(self.peek(), Some(b'+' | b'-')));
            self.digits()?;
        }
        Ok(Value::Word(self.text[start..self.at].into()))
    }

    fn string(&mut self) -> Result<Cow<'a, str>, String> {
        if self.peek() != Some(b'"') {
            return Err(self.wrong("no string"));
        }
        self.at += 1;
        let mut start = self.at;
        let mut changed = String::new();
        loop {
            match self.peek() {
                None => return Err(self.wrong("a string without an end")),
                Some(b'"') => {
                    let rest = &self.text[start..self.at];
                    self.at += 1;
                    return Ok(if changed.is_empty() { rest.into() } else { (changed + rest).into() });
                }
                Some(b'\\') => {
                    changed.push_str(&self.text[start..self.at]);
                    self.at += 1;
                    changed.push(self.escape()?);
                    start = self.at;
                }
                Some(0..=0x1F) => return Err(self.wrong("a control character in a string")),
                Some(_) => self.at += 1,
            }
        }
    }

    /// The character that stands behind a backslash.
    fn escape(&mut self) -> Result<char, String> {
        let byte = self.peek().ok_or_else(|| self.wrong("a string without an end"))?;
        self.at += 1;
        Ok(match byte {
            b'"' | b'\\' | b'/' => char::from(byte),
            b'b' => '\u{8}',
            b'f' => '\u{C}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                let mut code = self.unit()?;
                // Characters above U+FFFF are written as two halves.
                if let 0xD800..=0xDBFF = code
                    && self.text[self.at..].starts_with("\\u")
                {
                    self.at += 2;
                    let low = self.unit()?;
                    let low = low.checked_sub(0xDC00).filter(|low| *low < 0x400);
                    code = 0x1_0000 + ((code - 0xD800) << 10) + low.ok_or_else(|| self.wrong("half a character"))?;
                }
                char::from_u32(code).ok_or_else(|| self.wrong("half a character"))?
            }
            _ => return Err(self.wrong("an unknown escape")),
        })
    }

    fn unit(&mut self) -> Result<u32, String> {
        let digits = self.text.get(self.at..self.at + 4).filter(|digits| digits.bytes().all(|b| b.is_ascii_hexdigit()));
        let unit = digits.and_then(|digits| u32::from_str_radix(digits, 16).ok());
        let unit = unit.ok_or_else(|| self.wrong("no four digits after `\\u`"))?;
        self.at += 4;
        Ok(unit)
    }
}

/// Writes a value so that [`read`] gives the same one again. Every `Word` in it must be a number.
pub fn write(value: &Value, text: &mut String) {
    match value {
        Value::Nothing => text.push_str("null"),
        Value::Bool(yes) => text.push_str(if *yes { "true" } else { "false" }),
        Value::Word(word) => text.push_str(word),
        Value::Text(string) => write_string(string, text),
        Value::List(list) => {
            text.push('[');
            for (n, value) in list.iter().enumerate() {
                text.push_str(if n == 0 { "" } else { "," });
                write(value, text);
            }
            text.push(']');
        }
        Value::Table(table) => {
            text.push('{');
            for (n, (name, value)) in table.iter().enumerate() {
                text.push_str(if n == 0 { "" } else { "," });
                write_string(name, text);
                text.push(':');
                write(value, text);
            }
            text.push('}');
        }
    }
}

fn write_string(string: &str, text: &mut String) {
    text.push('"');
    for character in string.chars() {
        match character {
            '"' | '\\' => text.extend(['\\', character]),
            '\0'..='\x1F' => text.push_str(&format!("\\u{:04x}", u32::from(character))),
            _ => text.push(character),
        }
    }
    text.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_are_what_the_text_says() {
        let text = r#" {"a": [1, -0.5e+3, true, false, null, {}, []], "b\n\"\\\/": "\u00e9\ud83e\udd80 x", "": "é"} "#;
        let value = read(text).expect("valid");
        let list = value.at(&["a"]).and_then(Value::list).expect("a list");
        assert_eq!(list[0].number(), Some(1));
        assert_eq!(list[1], Value::Word("-0.5e+3".into()));
        assert_eq!((list[2].bool(), list[3].bool()), (Some(true), Some(false)));
        assert_eq!(list[4..], [Value::Nothing, Value::Table(Table::new()), Value::List(Vec::new())]);
        assert_eq!(value.at(&["b\n\"\\/"]).and_then(Value::text), Some("é🦀 x"));
        assert_eq!(value.at(&[""]).and_then(Value::text), Some("é"));
        assert_eq!(value.at(&["a", "b"]), None);
    }

    #[test]
    fn what_is_written_is_read_again() {
        let text = r#"{"a":[1,-0.5e+3,true,false,null,{},[]],"b\n\"\\\u0000\u001f":"é🦀/"}"#;
        let value = read(text).expect("valid");
        let mut written = String::new();
        write(&value, &mut written);
        assert_eq!(read(&written).as_ref(), Ok(&value), "{written}");
        assert!(written.is_char_boundary(written.len()) && !written.contains(|c: char| c < ' '), "{written}");
    }

    #[test]
    fn what_is_not_json_is_an_error() {
        let wrong = [
            "",
            "{",
            "[1,]",
            "{\"a\":1,}",
            "{\"a\" 1}",
            "{a:1}",
            "01",
            "1.",
            "-",
            "1e",
            ".5",
            "nul",
            "[1] 2",
            "\"a",
            "\"\u{1}\"",
            "\"\\x\"",
            "\"\\u12\"",
            "\"\\u12g4\"",
            "\"\\ud800\"",
            "\"\\ud800\\u0041\"",
            "\"\\udc00\"",
            "{\"a\":1,\"a\":2}",
            "'a'",
            "\"\\u+123\"",
            "\"\\",
            "\"\\u",
            "é",
            "[é]",
            "\"\\é\"",
            "\"\\u12é\"",
            "\"\\ud83eé",
        ];
        for text in wrong {
            assert!(read(text).is_err(), "{text:?} was taken");
        }
        assert!(read(&"[".repeat(100_000)).is_err());
    }
}
