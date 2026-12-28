//! The text of a source file, as rustc reads it.

use std::str::Utf8Error;

/// So many zero bytes follow the text, so that the lexer can look ahead without asking where the text ends.
pub const PADDING: usize = 32;

/// A source file without its byte-order mark and with `\n` for every `\r\n`. A lone `\r` stays.
///
/// These are the rules of `normalize_src` in `rustc_span/src/lib.rs` at 6f5af70d5 (MIT or Apache-2.0). All positions count
/// bytes of this text.
pub struct Text {
    padded: String,
}

impl Text {
    /// Fails if the file is not UTF-8. Nearly every file can stay where it is, if there is room for [`PADDING`] behind it.
    pub fn new(file: Vec<u8>) -> Result<Text, Utf8Error> {
        let mut file = String::from_utf8(file).map_err(|why| why.utf8_error())?;
        if file.starts_with('\u{feff}') || file.as_bytes().contains(&b'\r') {
            return Ok(Text::from_str(&file));
        }
        file.extend([0 as char; PADDING]);
        Ok(Text { padded: file })
    }

    #[expect(clippy::should_implement_trait, reason = "it never fails")]
    pub fn from_str(file: &str) -> Text {
        let file = file.strip_prefix('\u{feff}').unwrap_or(file);
        let mut padded = String::with_capacity(file.len() + PADDING);
        if file.as_bytes().contains(&b'\r') {
            let mut rest = file;
            while let Some(at) = rest.find("\r\n") {
                padded.push_str(&rest[..at]);
                rest = &rest[at + 1..];
            }
            padded.push_str(rest);
        } else {
            padded.push_str(file);
        }
        padded.extend([0 as char; PADDING]);
        Text { padded }
    }

    pub fn as_str(&self) -> &str {
        &self.padded[..self.len()]
    }

    pub fn len(&self) -> usize {
        self.padded.len() - PADDING
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The text and the zero bytes after it.
    pub fn padded(&self) -> &str {
        &self.padded
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn marks_and_line_ends_are_those_of_rustc() {
        for (file, text) in
            [("", ""), ("\u{feff}a\r\nb\r\n", "a\nb\n"), ("a\rb\r\r\nc\r", "a\rb\r\nc\r"), ("a\u{feff}b", "a\u{feff}b")]
        {
            for found in [Text::from_str(file), Text::new(file.into()).unwrap()] {
                assert_eq!(found.as_str(), text, "{file:?}");
                assert_eq!(found.padded()[text.len()..], "\0".repeat(PADDING), "{file:?}");
            }
        }
        assert!(Text::new(vec![b'a', 0xff]).is_err());
    }
}
