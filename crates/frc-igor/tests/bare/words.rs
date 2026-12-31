//! Text: UTF-8, splitting, searching and parsing.
#![no_std]
#![no_main]

mod support;

use support::say;

const TEXT: &str = "  The quick brown fox, dessen Straße 42 ist,\tjumps — über 🦀 and 日本語 3.75\n-17 end";

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    for word in TEXT.split_whitespace() {
        let number = word.parse::<i32>().map_err(|error| error.kind().clone());
        let float = word.trim_end_matches(',').parse::<f64>();
        say!("{word:?} {} {} {number:?} {float:?}", word.len(), word.chars().count());
    }
    say!("{:?} {:?} {:?}", TEXT.find("fox"), TEXT.rfind('e'), TEXT.find(char::is_numeric));
    say!("{:?} {:?}", TEXT.split_once("ist"), TEXT.trim_start().strip_prefix("The "));
    say!("{:?}", TEXT.char_indices().filter(|(_, c)| c.len_utf8() > 1).nth(3));
    for (n, line) in TEXT.lines().enumerate() {
        say!("{n} {} {}", line.to_ascii(), line.eq_ignore_ascii_case("-17 END"));
    }
    for bytes in [&b"fine"[..], b"\xF0\x9F\xA6\x80", b"ab\xC3", b"ab\xFFcd", b"\xED\xA0\x80"] {
        match str::from_utf8(bytes) {
            Ok(text) => say!("{text}"),
            Err(error) => say!("{error} {} {:?}", error.valid_up_to(), error.error_len()),
        }
    }
    for text in ["", "+", "300", "-1", "007", "0x10", "255"] {
        say!("{text:?} {:?} {:?}", text.parse::<u8>(), i64::from_str_radix(text, 16));
    }
    say!("{:?} {:?} {:?}", "true".parse::<bool>(), "yes".parse::<bool>(), "é".parse::<char>());
    say!("{} {:?}", 'ß'.to_uppercase(), 'İ'.to_lowercase().collect::<Fixed>().0);
    0
}

trait Ascii {
    fn to_ascii(&self) -> usize;
}

impl Ascii for str {
    fn to_ascii(&self) -> usize {
        self.bytes().filter(u8::is_ascii).count()
    }
}

/// The first characters of something.
struct Fixed([Option<char>; 3]);

impl FromIterator<char> for Fixed {
    fn from_iter<I: IntoIterator<Item = char>>(from: I) -> Self {
        let mut from = from.into_iter();
        Fixed([(); 3].map(|()| from.next()))
    }
}
