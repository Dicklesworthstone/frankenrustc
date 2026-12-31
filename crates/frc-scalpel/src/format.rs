//! The text of a format, as in `format_args!("{name:>width$}")`.
//!
//! After `rustc_parse_format/src/lib.rs`, and for its arguments after `rustc_builtin_macros/src/format.rs`, at 6f5af70d5 (MIT
//! or Apache-2.0).

/// A part of a format.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Part<'t> {
    /// Text that is shown as it is. It is never empty, and two can follow each other.
    Text(&'t str),
    /// `{…}`.
    Argument(Argument<'t>),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Argument<'t> {
    pub what: Which<'t>,
    /// The character that is shown where the value is too short.
    pub fill: Option<char>,
    pub align: Option<Align>,
    pub sign: Option<Sign>,
    /// `#`.
    pub is_alternate: bool,
    /// `0` before the width.
    pub has_zeros: bool,
    /// `x?` and `X?`.
    pub hex: Option<Hex>,
    pub width: Option<Count<'t>>,
    pub precision: Option<Count<'t>>,
    /// Which trait shows it: nothing for `Display`, or one of `?`, `x`, `X`, `o`, `b`, `e`, `E` and `p`.
    pub how: &'t str,
}

/// Which argument is meant.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Which<'t> {
    /// `{}`: the next one that nobody has named. All of them are counted, from 0 on.
    Next(u32),
    Number(u16),
    /// One with this name or, if there is none, a variable.
    Name(&'t str),
}

/// A width or a precision.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Count<'t> {
    Is(u16),
    /// What an argument says. For `.*`, it is [`Which::Next`].
    Of(Which<'t>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Align {
    Left,
    Right,
    Center,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sign {
    Plus,
    Minus,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hex {
    Lower,
    Upper,
}

/// Reads a format, or returns `None` if rustc would complain about it.
pub fn parts(text: &str) -> Option<Vec<Part<'_>>> {
    let mut reader = Reader { text, at: 0, next: 0, is_wrong: false };
    let mut parts = Vec::new();
    while let Some(first) = reader.peek() {
        let start = reader.at;
        match first {
            '{' | '}' => {
                reader.eat(first);
                if reader.peek() == Some(first) {
                    // Of two, one is shown.
                    reader.eat(first);
                    parts.push(Part::Text(reader.text_from(start + 1)));
                } else if first == '{' {
                    let argument = reader.argument();
                    reader.spaces();
                    reader.is_wrong |= !reader.eat('}');
                    parts.push(Part::Argument(argument));
                } else {
                    return None;
                }
            }
            _ => parts.push(Part::Text(reader.text_from(start))),
        }
        if reader.is_wrong {
            return None;
        }
    }
    Some(parts)
}

/// The names in a format that belong to no argument, each one once, in the order in which rustc adds them. `arguments` has
/// the names of the arguments. It returns `None` if rustc would complain: two of them have the same name, one without a name
/// comes behind one with a name, one is missing, or one is not used.
pub fn variables<'t>(parts: &[Part<'t>], arguments: &[Option<&str>]) -> Option<Vec<&'t str>> {
    let first = arguments.iter().position(Option::is_some).unwrap_or(arguments.len());
    let mut named = arguments[first..].iter().enumerate();
    if named.any(|(at, name)| name.is_none() || arguments[..first + at].contains(name)) {
        return None;
    }
    let mut found = Vec::new();
    let mut is_used = vec![false; arguments.len()];
    let mut is_right = true;
    let mut look = |which: Which<'t>| {
        let at = match which {
            Which::Next(at) => at as usize,
            Which::Number(at) => at.into(),
            Which::Name(name) => match arguments.iter().position(|&argument| argument == Some(name)) {
                Some(at) => at,
                None if found.contains(&name) => return,
                None => return found.push(name),
            },
        };
        is_right &= at < arguments.len();
        is_used.get_mut(at).into_iter().for_each(|is_used| *is_used = true);
    };
    for part in parts {
        let Part::Argument(argument) = part else { continue };
        look(argument.what);
        for count in [argument.precision, argument.width] {
            if let Some(Count::Of(which)) = count {
                look(which);
            }
        }
    }
    (is_right && !is_used.contains(&false)).then_some(found)
}

struct Reader<'t> {
    text: &'t str,
    at: usize,
    /// How many arguments were taken by [`Which::Next`].
    next: u32,
    is_wrong: bool,
}

impl<'t> Reader<'t> {
    fn peek(&self) -> Option<char> {
        self.text[self.at..].chars().next()
    }

    fn eat(&mut self, wanted: char) -> bool {
        let is_there = self.peek() == Some(wanted);
        if is_there {
            self.at += wanted.len_utf8();
        }
        is_there
    }

    fn spaces(&mut self) {
        self.at = self.text.len() - self.text[self.at..].trim_start().len();
    }

    /// The text from a place to the next bracket.
    fn text_from(&mut self, start: usize) -> &'t str {
        self.at = self.text[self.at..].find(['{', '}']).map_or(self.text.len(), |len| self.at + len);
        &self.text[start..self.at]
    }

    fn take_next(&mut self) -> Which<'t> {
        self.next += 1;
        Which::Next(self.next - 1)
    }

    fn argument(&mut self) -> Argument<'t> {
        let what = match self.number() {
            Some(number) => Some(Which::Number(number)),
            None => Some(self.word()).filter(|word| !word.is_empty()).map(Which::Name),
        };
        self.spaces();
        let mut argument = Argument {
            what: Which::Next(0),
            fill: None,
            align: None,
            sign: None,
            is_alternate: false,
            has_zeros: false,
            hex: None,
            width: None,
            precision: None,
            how: "",
        };
        if self.eat(':') {
            self.rest(&mut argument);
        }
        // In `{:.*}`, the precision comes first.
        argument.what = what.unwrap_or_else(|| self.take_next());
        argument
    }

    /// What stands behind the `:`.
    fn rest(&mut self, argument: &mut Argument<'t>) {
        let mut ahead = self.text[self.at..].chars();
        if let (Some(fill), Some('<' | '>' | '^')) = (ahead.next(), ahead.next()) {
            self.eat(fill);
            argument.fill = Some(fill);
        }
        argument.align = [('<', Align::Left), ('>', Align::Right), ('^', Align::Center)]
            .into_iter()
            .find_map(|(sign, align)| self.eat(sign).then_some(align));
        argument.sign =
            [('+', Sign::Plus), ('-', Sign::Minus)].into_iter().find_map(|(c, sign)| self.eat(c).then_some(sign));
        argument.is_alternate = self.eat('#');
        if self.eat('0') {
            // `0$` is the first argument, and no width that starts with a zero.
            if self.eat('$') {
                argument.width = Some(Count::Of(Which::Number(0)));
            } else {
                argument.has_zeros = true;
            }
        }
        if argument.width.is_none() {
            argument.width = self.count();
        }
        if self.eat('.') {
            argument.precision = if self.eat('*') { Some(Count::Of(self.take_next())) } else { self.count() };
        }
        let start = self.at;
        for (sign, hex) in [('x', Hex::Lower), ('X', Hex::Upper)] {
            if self.eat(sign) {
                argument.hex = (self.peek() == Some('?')).then_some(hex);
                argument.how = &self.text[start + usize::from(argument.hex.is_some())..][..1];
                self.eat('?');
                return;
            }
        }
        if self.eat('?') {
            argument.how = "?";
            self.is_wrong |= matches!(self.peek(), Some('#' | 'x' | 'X'));
        } else {
            argument.how = self.word();
            self.is_wrong |= !matches!(argument.how, "" | "o" | "b" | "e" | "E" | "p");
        }
    }

    fn count(&mut self) -> Option<Count<'t>> {
        if let Some(number) = self.number() {
            return Some(if self.eat('$') { Count::Of(Which::Number(number)) } else { Count::Is(number) });
        }
        let start = self.at;
        let word = self.word();
        if !word.is_empty() && self.eat('$') {
            return Some(Count::Of(Which::Name(word)));
        }
        self.at = start;
        None
    }

    fn number(&mut self) -> Option<u16> {
        let digits = &self.text[self.at..];
        let len = digits.find(|c: char| !c.is_ascii_digit()).unwrap_or(digits.len());
        self.at += len;
        if len == 0 {
            return None;
        }
        let number = digits[..len].parse();
        self.is_wrong |= number.is_err();
        Some(number.unwrap_or(0))
    }

    fn word(&mut self) -> &'t str {
        let rest = &self.text[self.at..];
        if !self.peek().is_some_and(|first| first == '_' || unicode_ident::is_xid_start(first)) {
            return "";
        }
        let len = rest.find(|c| !unicode_ident::is_xid_continue(c)).unwrap_or(rest.len());
        self.at += len;
        self.is_wrong |= len == 1 && rest.starts_with('_');
        &rest[..len]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// All that is not as in `{}`.
    fn shown(text: &str) -> Option<String> {
        let which = |which: Which| match which {
            Which::Next(number) => format!("next {number}"),
            Which::Number(number) => format!("number {number}"),
            Which::Name(name) => name.to_owned(),
        };
        let count = |count: Count| match count {
            Count::Is(number) => number.to_string(),
            Count::Of(argument) => format!("as {} says", which(argument)),
        };
        let parts = parts(text)?.into_iter().map(|part| match part {
            Part::Text(text) => format!("{text:?}"),
            Part::Argument(argument) => {
                let mut all = vec![which(argument.what)];
                all.extend(argument.fill.map(|fill| format!("fill {fill:?}")));
                all.extend(argument.align.map(|align| format!("{align:?}")));
                all.extend(argument.sign.map(|sign| format!("{sign:?}")));
                all.extend(argument.is_alternate.then(|| "alternate".to_owned()));
                all.extend(argument.has_zeros.then(|| "zeros".to_owned()));
                all.extend(argument.width.map(|width| format!("width {}", count(width))));
                all.extend(argument.precision.map(|precision| format!("precision {}", count(precision))));
                all.extend(argument.hex.map(|hex| format!("{hex:?} hex")));
                all.push(argument.how.to_owned());
                all.join(", ").trim_end_matches([',', ' ']).to_owned()
            }
        });
        Some(parts.collect::<Vec<_>>().join("; "))
    }

    #[test]
    fn formats_are_what_the_language_says() {
        for (text, meaning) in [
            ("", Some("")),
            ("a b", Some(r#""a b""#)),
            ("a {} b", Some(r#""a "; next 0; " b""#)),
            ("{}{0}{}{x}", Some("next 0; number 0; next 1; x")),
            ("{ x : ? }", None),
            ("{ x :? }", None),
            ("{x :? }", Some("x, ?")),
            ("{ }", Some("next 0")),
            ("{{x}}", Some(r#""{x"; "}""#)),
            ("{{{x}}}", Some(r#""{"; x; "}""#)),
            ("{:*^+#012.3e}", Some("next 0, fill '*', Center, Plus, alternate, zeros, width 12, precision 3, e")),
            ("{:}>5}", Some("next 0, fill '}', Right, width 5")),
            ("{:<-x?}", Some("next 0, Left, Minus, Lower hex, ?")),
            ("{:#X?} {:x} {:X}", Some(r#"next 0, alternate, Upper hex, ?; " "; next 1, x; " "; next 2, X"#)),
            (
                "{:0$}{:00$}{:01$}",
                Some(
                    "next 0, width as number 0 says; next 1, zeros, width as number 0 says; next 2, zeros, width as number 1 says",
                ),
            ),
            ("{:.*}{:.*}", Some("next 1, precision as next 0 says; next 3, precision as next 2 says")),
            ("{x:w$.p$?}", Some("x, width as w says, precision as p says, ?")),
            ("{:.}", Some("next 0")),
            ("{é}", Some("é")),
            ("{", None),
            ("}", None),
            ("{x", None),
            ("{x y}", None),
            ("{_}", None),
            ("{:_}", None),
            ("{_a}", Some("_a")),
            ("{r#a}", None),
            ("{65535}", Some("number 65535")),
            ("{65536}", None),
            ("{:?#}", None),
            ("{:?x}", None),
            ("{:d}", None),
            ("{:ee}", None),
            ("{x.y}", None),
            ("{x?}", None),
        ] {
            assert_eq!(shown(text).as_deref(), meaning, "{text}");
        }
    }

    #[test]
    fn variables_are_the_names_of_no_argument() {
        let parts = parts("{a} {b:c$.d$} {a:?} {e:1$} {c}").unwrap();
        assert_eq!(variables(&parts, &[None, None, Some("b")]), None, "nobody uses the first one");
        assert_eq!(variables(&parts, &[Some("b")]), None, "there is no second one");
        let named = [Some("b"), Some("e")];
        assert_eq!(variables(&parts, &named).unwrap(), ["a", "d", "c"]);
        assert_eq!(variables(&parts, &[Some("b"), None]), None);
        assert_eq!(variables(&parts, &[Some("b"), Some("e"), Some("e")]), None);
        let parts = super::parts("{} {} {0} {:.*}").unwrap();
        assert_eq!(variables(&parts, &[None; 4]).unwrap(), [""; 0]);
        assert_eq!(variables(&parts, &[None; 3]), None);
        assert_eq!(variables(&parts, &[None; 5]), None);
    }
}
