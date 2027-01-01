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
    Argument(Argument<Which<'t>>),
}

/// A part of a format whose arguments are known. They have numbers: first come those that it was called with, and then the
/// variables that it names.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Piece {
    /// It is never empty, and two never follow each other.
    Text(String),
    Argument(Argument<u32>),
}

/// How an argument is shown. `W` says which one it is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Argument<W> {
    pub what: W,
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
    pub width: Option<Count<W>>,
    pub precision: Option<Count<W>>,
    pub how: How,
}

/// Which trait shows an argument.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    Display,
    Debug,
    LowerExp,
    UpperExp,
    Octal,
    Pointer,
    Binary,
    LowerHex,
    UpperHex,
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
pub enum Count<W> {
    Is(u16),
    /// What an argument says. For `.*`, it is [`Which::Next`].
    Of(W),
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

/// Finds the arguments of a format. `arguments` has their names. With the pieces come the names that belong to none of them,
/// each one once: these are variables. It returns `None` if rustc would complain: two arguments have the same name, one
/// without a name comes behind one with a name, one is missing, or one is not used.
pub fn resolve<'t>(parts: &[Part<'t>], arguments: &[Option<&str>]) -> Option<(Vec<Piece>, Vec<&'t str>)> {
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
                None => {
                    let known = found.iter().position(|&known| known == name);
                    let at = known.unwrap_or_else(|| {
                        found.push(name);
                        found.len() - 1
                    });
                    return (arguments.len() + at) as u32;
                }
            },
        };
        is_right &= at < arguments.len();
        is_used.get_mut(at).into_iter().for_each(|is_used| *is_used = true);
        at as u32
    };
    let mut pieces = Vec::with_capacity(parts.len());
    for part in parts {
        match part {
            &Part::Text(text) => match pieces.last_mut() {
                Some(Piece::Text(before)) => before.push_str(text),
                _ => pieces.push(Piece::Text(text.to_owned())),
            },
            Part::Argument(argument) => {
                // This is the order in which rustc adds variables.
                let what = look(argument.what);
                let mut look = |count| match count {
                    Count::Is(number) => Count::Is(number),
                    Count::Of(which) => Count::Of(look(which)),
                };
                let precision = argument.precision.map(&mut look);
                let width = argument.width.map(&mut look);
                let &Argument { fill, align, sign, is_alternate, has_zeros, hex, how, .. } = argument;
                pieces.push(Piece::Argument(Argument {
                    what,
                    fill,
                    align,
                    sign,
                    is_alternate,
                    has_zeros,
                    hex,
                    width,
                    precision,
                    how,
                }));
            }
        }
    }
    (is_right && !is_used.contains(&false)).then_some((pieces, found))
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

    fn argument(&mut self) -> Argument<Which<'t>> {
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
            how: How::Display,
        };
        if self.eat(':') {
            self.rest(&mut argument);
        }
        // In `{:.*}`, the precision comes first.
        argument.what = what.unwrap_or_else(|| self.take_next());
        argument
    }

    /// What stands behind the `:`.
    fn rest(&mut self, argument: &mut Argument<Which<'t>>) {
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
        for (sign, hex, how) in [('x', Hex::Lower, How::LowerHex), ('X', Hex::Upper, How::UpperHex)] {
            if self.eat(sign) {
                let is_debug = self.eat('?');
                argument.hex = is_debug.then_some(hex);
                argument.how = if is_debug { How::Debug } else { how };
                return;
            }
        }
        if self.eat('?') {
            argument.how = How::Debug;
            self.is_wrong |= matches!(self.peek(), Some('#' | 'x' | 'X'));
        } else {
            argument.how = match self.word() {
                "" => How::Display,
                "o" => How::Octal,
                "b" => How::Binary,
                "e" => How::LowerExp,
                "E" => How::UpperExp,
                "p" => How::Pointer,
                _ => {
                    self.is_wrong = true;
                    How::Display
                }
            };
        }
    }

    fn count(&mut self) -> Option<Count<Which<'t>>> {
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
        let count = |count: Count<Which>| match count {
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
                all.extend((argument.how != How::Display).then(|| format!("{:?}", argument.how)));
                all.join(", ")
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
            ("{x :? }", Some("x, Debug")),
            ("{ }", Some("next 0")),
            ("{{x}}", Some(r#""{x"; "}""#)),
            ("{{{x}}}", Some(r#""{"; x; "}""#)),
            (
                "{:*^+#012.3e}",
                Some("next 0, fill '*', Center, Plus, alternate, zeros, width 12, precision 3, LowerExp"),
            ),
            ("{:}>5}", Some("next 0, fill '}', Right, width 5")),
            ("{:<-x?}", Some("next 0, Left, Minus, Lower hex, Debug")),
            (
                "{:#X?} {:x} {:X}",
                Some(r#"next 0, alternate, Upper hex, Debug; " "; next 1, LowerHex; " "; next 2, UpperHex"#),
            ),
            (
                "{:0$}{:00$}{:01$}",
                Some(
                    "next 0, width as number 0 says; next 1, zeros, width as number 0 says; next 2, zeros, width as number 1 says",
                ),
            ),
            ("{:.*}{:.*}", Some("next 1, precision as next 0 says; next 3, precision as next 2 says")),
            ("{x:w$.p$?}", Some("x, width as w says, precision as p says, Debug")),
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
        let resolve = |text, arguments: &[_]| resolve(&parts(text).unwrap(), arguments);
        let variables = |text, arguments: &[_]| resolve(text, arguments).map(|(_, variables)| variables.join(" "));
        let text = "{a} {b:c$.d$} {a:?} {e:1$} {c}";
        assert_eq!(variables(text, &[None, None, Some("b")]), None, "nobody uses the first one");
        assert_eq!(variables(text, &[Some("b")]), None, "there is no second one");
        assert_eq!(variables(text, &[Some("b"), Some("e")]).as_deref(), Some("a d c"));
        assert_eq!(variables(text, &[Some("b"), None]), None);
        assert_eq!(variables(text, &[Some("b"), Some("e"), Some("e")]), None);
        let text = "{} {} {0} {:.*}";
        assert_eq!(variables(text, &[None; 4]).as_deref(), Some(""));
        assert_eq!(variables(text, &[None; 3]), None);
        assert_eq!(variables(text, &[None; 5]), None);
    }

    #[test]
    fn arguments_have_the_numbers_of_rustc() {
        let numbers = |text, arguments: &[_]| {
            let (pieces, _) = resolve(&parts(text).unwrap(), arguments).unwrap();
            let pieces = pieces.into_iter().map(|piece| match piece {
                Piece::Text(text) => format!("{text:?}"),
                Piece::Argument(Argument { what, width, precision, .. }) => format!("{what} {width:?} {precision:?}"),
            });
            pieces.collect::<Vec<_>>().join("; ")
        };
        assert_eq!(
            numbers("a{{b}}{x}{:y$.*}{y}{z:3.x$}", &[None, None, Some("z")]),
            "\"a{b}\"; 3 None None; 1 Some(Of(4)) Some(Of(0)); 4 None None; 2 Some(Is(3)) Some(Of(3))"
        );
    }
}
