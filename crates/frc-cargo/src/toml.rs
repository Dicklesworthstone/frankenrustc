//! Reads TOML, for manifests and configuration files.
//!
//! Cargo reads each of these files before we do, and refuses what is not valid. So this reader does not repeat all of its
//! checks: it takes some files that TOML forbids, for example with a table defined in two places. It never guesses: what it
//! has no rule for is an error.

use crate::value::{Table, Value};
use std::borrow::Cow;

/// How deep lists and tables may be in each other.
const DEPTH: u32 = 128;

/// Reads a file.
pub fn read(text: &str) -> Result<Value<'_>, String> {
    let mut reader = Reader { text, at: 0 };
    // A byte order mark is not part of the text.
    reader.at += if text.starts_with('\u{FEFF}') { 3 } else { 0 };
    let mut root = Table::new();
    let mut current = Vec::new();
    loop {
        reader.lines()?;
        if reader.peek().is_none() {
            return Ok(Value::Table(root));
        }
        if reader.takes("[[") {
            current = reader.path()?;
            if !reader.takes("]]") {
                return Err(reader.wrong("no `]]`"));
            }
            let (name, outer) = current.split_last().expect("a path has a name");
            let table = enter(&mut root, outer).ok_or_else(|| reader.wrong("not a table"))?;
            let list = table.entry(name.clone()).or_insert_with(|| Value::List(Vec::new()));
            let Value::List(list) = list else { return Err(reader.wrong("not a list of tables")) };
            list.push(Value::Table(Table::new()));
        } else if reader.takes("[") {
            current = reader.path()?;
            if !reader.takes("]") {
                return Err(reader.wrong("no `]`"));
            }
            enter(&mut root, &current).ok_or_else(|| reader.wrong("not a table"))?;
        } else {
            let table = enter(&mut root, &current).ok_or_else(|| reader.wrong("not a table"))?;
            reader.pair(table, 0)?;
        }
        reader.end_of_line()?;
    }
}

/// The table at the end of a path. Tables on the way are made if there are none, and a list of tables means its last one.
fn enter<'t, 'a>(table: &'t mut Table<'a>, path: &[Cow<'a, str>]) -> Option<&'t mut Table<'a>> {
    path.iter().try_fold(table, |table, name| {
        match table.entry(name.clone()).or_insert_with(|| Value::Table(Table::new())) {
            Value::Table(table) => Some(table),
            Value::List(list) => match list.last_mut() {
                Some(Value::Table(table)) => Some(table),
                _ => None,
            },
            _ => None,
        }
    })
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn wrong(&self, what: &str) -> String {
        let line = self.text.as_bytes().iter().take(self.at).filter(|byte| **byte == b'\n').count() + 1;
        format!("TOML, line {line}: {what}")
    }

    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn rest(&self) -> &'a str {
        self.text.get(self.at..).unwrap_or_default()
    }

    fn spaces(&mut self) {
        while let Some(b' ' | b'\t') = self.peek() {
            self.at += 1;
        }
    }

    fn takes(&mut self, what: &str) -> bool {
        self.spaces();
        let is_next = self.rest().starts_with(what);
        self.at += if is_next { what.len() } else { 0 };
        is_next
    }

    /// Goes to the end of the line, over a comment. Anything else there is an error.
    fn end_of_line(&mut self) -> Result<(), String> {
        self.spaces();
        if self.peek() == Some(b'#') {
            self.at += self.rest().find('\n').unwrap_or(self.rest().len());
        }
        if self.peek().is_none() || self.takes("\n") || self.takes("\r\n") {
            return Ok(());
        }
        Err(self.wrong("something behind the value"))
    }

    /// Goes to the next line with something on it.
    fn lines(&mut self) -> Result<(), String> {
        loop {
            self.spaces();
            match self.peek() {
                Some(b'#' | b'\n' | b'\r') => self.end_of_line()?,
                _ => return Ok(()),
            }
        }
    }

    /// `a."b c".d`
    fn path(&mut self) -> Result<Vec<Cow<'a, str>>, String> {
        let mut path = Vec::new();
        loop {
            self.spaces();
            path.push(match self.peek() {
                Some(b'"') => self.basic()?.into(),
                Some(b'\'') => self.literal()?.into(),
                _ => {
                    let is_bare = |c: char| c.is_ascii_alphanumeric() || c == '-' || c == '_';
                    let rest = self.rest();
                    let name = &rest[..rest.find(|c| !is_bare(c)).unwrap_or(rest.len())];
                    if name.is_empty() {
                        return Err(self.wrong("no name"));
                    }
                    self.at += name.len();
                    name.into()
                }
            });
            if !self.takes(".") {
                return Ok(path);
            }
        }
    }

    /// `a.b = value`
    fn pair(&mut self, table: &mut Table<'a>, depth: u32) -> Result<(), String> {
        let path = self.path()?;
        if !self.takes("=") {
            return Err(self.wrong("no `=` after a name"));
        }
        let value = self.value(depth)?;
        let (name, outer) = path.split_last().expect("a path has a name");
        let table = enter(table, outer).ok_or_else(|| self.wrong("not a table"))?;
        if table.insert(name.clone(), value).is_some() {
            return Err(self.wrong("a name twice in one table"));
        }
        Ok(())
    }

    fn value(&mut self, depth: u32) -> Result<Value<'a>, String> {
        if depth == DEPTH {
            return Err(self.wrong("too deep"));
        }
        self.spaces();
        match self.peek() {
            Some(b'"') => Ok(Value::Text(self.basic()?.into())),
            Some(b'\'') => Ok(Value::Text(self.literal()?.into())),
            Some(b'[') => {
                self.at += 1;
                let mut list = Vec::new();
                loop {
                    self.lines()?;
                    if self.takes("]") {
                        return Ok(Value::List(list));
                    }
                    list.push(self.value(depth + 1)?);
                    self.lines()?;
                    if !self.takes(",") && self.peek() != Some(b']') {
                        return Err(self.wrong("neither `,` nor `]`"));
                    }
                }
            }
            Some(b'{') => {
                self.at += 1;
                let mut table = Table::new();
                loop {
                    self.lines()?;
                    if self.takes("}") {
                        return Ok(Value::Table(table));
                    }
                    self.pair(&mut table, depth + 1)?;
                    self.lines()?;
                    if !self.takes(",") && self.peek() != Some(b'}') {
                        return Err(self.wrong("neither `,` nor `}`"));
                    }
                }
            }
            _ => self.word(),
        }
    }

    /// `true`, `false`, a number or a date.
    fn word(&mut self) -> Result<Value<'a>, String> {
        let is_end = |c: char| matches!(c, ',' | ']' | '}' | '#' | ' ' | '\t' | '\n' | '\r');
        let rest = self.rest();
        let mut end = rest.find(is_end).unwrap_or(rest.len());
        // There may be a space between a date and its time.
        if rest[..end].len() == 10 && rest.as_bytes()[4] == b'-' {
            let time = rest[end..].strip_prefix(' ').filter(|time| time.starts_with(|c: char| c.is_ascii_digit()));
            end += time.map_or(0, |time| 1 + time.find(is_end).unwrap_or(time.len()));
        }
        let word = &rest[..end];
        let value = match word {
            "true" => Value::Bool(true),
            "false" => Value::Bool(false),
            "inf" | "+inf" | "-inf" | "nan" | "+nan" | "-nan" => Value::Word(word.into()),
            _ if word.trim_start_matches(['+', '-']).starts_with(|c: char| c.is_ascii_digit()) => {
                Value::Word(word.into())
            }
            _ => return Err(self.wrong("no value")),
        };
        self.at += end;
        Ok(value)
    }

    /// `'text'` or `'''text'''`, in which a backslash is a backslash.
    fn literal(&mut self) -> Result<&'a str, String> {
        let rest = self.rest();
        let (start, end) = if let Some(text) = rest.strip_prefix("'''") {
            let start = 3 + first_newline(text);
            let end = rest[start..].find("'''").ok_or_else(|| self.wrong("a string without an end"))?;
            // Up to two more quotes belong to the text.
            let more = rest[start + end + 3..].bytes().take(2).take_while(|byte| *byte == b'\'').count();
            self.at += start + end + more + 3;
            (start, start + end + more)
        } else {
            let end = rest[1..].find(['\'', '\n']).filter(|end| rest.as_bytes()[1 + end] == b'\'');
            let end = 1 + end.ok_or_else(|| self.wrong("a string without an end"))?;
            self.at += end + 1;
            (1, end)
        };
        Ok(&rest[start..end])
    }

    /// `"text"` or `"""text"""`, with escapes.
    fn basic(&mut self) -> Result<String, String> {
        let is_long = self.rest().starts_with("\"\"\"");
        self.at += if is_long { 3 } else { 1 };
        self.at += if is_long { first_newline(self.rest()) } else { 0 };
        let mut text = String::new();
        loop {
            let rest = self.rest();
            let end = rest.find(['"', '\\', '\n']).ok_or_else(|| self.wrong("a string without an end"))?;
            text.push_str(&rest[..end]);
            self.at += end;
            match rest.as_bytes()[end] {
                b'"' if !is_long => {
                    self.at += 1;
                    return Ok(text);
                }
                b'"' if rest[end..].starts_with("\"\"\"") => {
                    // Up to two more quotes belong to the text.
                    let more = rest[end + 3..].bytes().take(2).take_while(|byte| *byte == b'"').count();
                    text.push_str(&rest[end..end + more]);
                    self.at += 3 + more;
                    return Ok(text);
                }
                b'\n' if !is_long => return Err(self.wrong("a string without an end")),
                b'\\' => {
                    self.at += 1;
                    if is_long && self.rest().trim_start_matches([' ', '\t', '\r']).starts_with('\n') {
                        // White space after a backslash at the end of a line is not part of the text.
                        self.at += self.rest().len() - self.rest().trim_start_matches([' ', '\t', '\r', '\n']).len();
                    } else {
                        text.push(self.escape()?);
                    }
                }
                byte => {
                    text.push(char::from(byte));
                    self.at += 1;
                }
            }
        }
    }

    /// The character that stands behind a backslash.
    fn escape(&mut self) -> Result<char, String> {
        let kind = self.peek();
        self.at += 1;
        let digits = match kind {
            Some(b'b') => return Ok('\u{8}'),
            Some(b't') => return Ok('\t'),
            Some(b'n') => return Ok('\n'),
            Some(b'f') => return Ok('\u{C}'),
            Some(b'r') => return Ok('\r'),
            Some(b'e') => return Ok('\u{1B}'),
            Some(b'"') => return Ok('"'),
            Some(b'\\') => return Ok('\\'),
            Some(b'x') => 2,
            Some(b'u') => 4,
            Some(b'U') => 8,
            _ => return Err(self.wrong("an unknown escape")),
        };
        let code = self.rest().get(..digits).filter(|code| code.bytes().all(|byte| byte.is_ascii_hexdigit()));
        let c = code.and_then(|code| u32::from_str_radix(code, 16).ok()).and_then(char::from_u32);
        self.at += digits;
        c.ok_or_else(|| self.wrong("no character has this number"))
    }
}

/// How long the line break at the start of a long string is. It is not part of the text.
fn first_newline(text: &str) -> usize {
    if text.starts_with('\n') { 1 } else { 2 * usize::from(text.starts_with("\r\n")) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_are_where_their_headers_say() {
        let text = "
            top = 1 # one
            a.b.\"c d\" = 'x'
            [package]
            name = \"n\"\r
            authors = [
                'A', # the first
                \"B <b@c>\",
            ]
            lints.workspace = true
            [ target . 'cfg(unix)' . dependencies ]
            libc = { version = \"1\", features = [ ], default-features = false }
            [[bin]]
            name = 'one'
            [bin.more]
            x = -1
            [[bin]]
            name = 'two'
            required-features = [\"a\", \"b\"]
            [a.z]";
        let file = read(text).expect("valid");
        let text_at = |path: &[&str]| file.at(path).and_then(Value::text).map(str::to_owned);
        assert_eq!(file.at(&["top"]).and_then(Value::number), Some(1));
        assert_eq!(text_at(&["a", "b", "c d"]).as_deref(), Some("x"));
        assert_eq!(text_at(&["package", "name"]).as_deref(), Some("n"));
        assert_eq!(file.at(&["package", "authors"]).and_then(Value::texts).expect("texts"), ["A", "B <b@c>"]);
        assert_eq!(file.at(&["package", "lints", "workspace"]), Some(&Value::Bool(true)));
        let libc = file.at(&["target", "cfg(unix)", "dependencies", "libc"]).expect("the dependency");
        assert_eq!(libc.at(&["version"]).and_then(Value::text), Some("1"));
        assert_eq!(libc.at(&["features"]), Some(&Value::List(Vec::new())));
        assert_eq!(libc.at(&["default-features"]).and_then(Value::bool), Some(false));
        let bins = file.at(&["bin"]).and_then(Value::list).expect("a list");
        assert_eq!(bins.len(), 2);
        assert_eq!(bins[0].at(&["more", "x"]).and_then(Value::number), Some(-1));
        assert_eq!(bins[1].at(&["name"]).and_then(Value::text), Some("two"));
        assert_eq!(file.at(&["a", "z"]), Some(&Value::Table(Table::new())));
    }

    #[test]
    fn strings_are_what_they_mean() {
        let cases = [
            (r#""a\tb\\\"\u00e9\U0001F980\e\x41""#, "a\tb\\\"é🦀\u{1B}A"),
            ("''", ""),
            ("\"\"", ""),
            (r"'a\tb'", "a\\tb"),
            ("\"\"\"\nline\n  \"two\" \\\n   three\"\"\"", "line\n  \"two\" three"),
            ("\"\"\"a\"\"\"\"\"", "a\"\""),
            ("'''\r\nit's\n'''", "it's\n"),
            ("'''a'''''", "a''"),
            ("\"\"\"\"\"\"", ""),
            ("\"# no comment\" # comment", "# no comment"),
        ];
        for (written, meant) in cases {
            let text = format!("a = {written}\nb = 1");
            let file = read(&text).unwrap_or_else(|why| panic!("{written}: {why}"));
            assert_eq!(file.at(&["a"]).and_then(Value::text), Some(meant), "{written}");
            assert_eq!(file.at(&["b"]).and_then(Value::number), Some(1), "{written}");
        }
    }

    #[test]
    fn words_end_where_they_should() {
        let file = read("a = [1_000, +2,-3]\nb = 1979-05-27 07:32:00Z # x\nc = 1979-05-27\nd = {e = nan}\nf=0x1F")
            .expect("valid");
        let numbers = file.at(&["a"]).and_then(Value::list).expect("a list");
        assert_eq!(numbers.iter().map(Value::number).collect::<Vec<_>>(), [Some(1000), Some(2), Some(-3)]);
        for (path, word) in
            [(&["b"][..], "1979-05-27 07:32:00Z"), (&["c"], "1979-05-27"), (&["d", "e"], "nan"), (&["f"], "0x1F")]
        {
            assert_eq!(file.at(path), Some(&Value::Word(word.into())));
        }
    }

    #[test]
    fn what_has_no_rule_is_an_error() {
        let wrong = [
            "a",
            "a =",
            "= 1",
            "a = b",
            "a = 1 2",
            "a = 1\na = 2",
            "[a",
            "[a]]",
            "[[a]",
            "[]",
            "a = [1 2]",
            "a = {b = 1 c = 2}",
            "a = \"x",
            "a = \"x\ny\"",
            "a = 'x\ny'",
            "a = \"\\q\"",
            "a = \"\\ud800\"",
            "a = \"\\u12\"",
            "a = '''x",
            "a = \"\"\"x",
            "a = 1\n[a]",
            "a = 1\n[[a]]",
            "a = 1\na.b = 2",
            "a.b = 1\na = 2",
            "a = \"\\",
            "a = [",
            "a = {",
            "a..b = 1",
            "é = 1",
            "a = [1]\n[a.b]",
            "a = 1 [b]",
            "a = \"\\+123\"",
            "a = \"\\u+123\"",
        ];
        for text in wrong {
            assert!(read(text).is_err(), "{text:?} was taken");
        }
        assert!(read(&format!("a = {}", "[".repeat(100_000))).is_err());
    }
}
