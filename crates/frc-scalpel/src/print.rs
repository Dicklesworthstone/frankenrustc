//! How rustc writes tokens as text, as in `stringify!`.
//!
//! White space comes from the file as far as it is known: a token says whether one follows. Where nothing is known, there is
//! one, except between some pairs such as `a,`. Lines end after 78 bytes if they can, and brackets say where they can.
//!
//! After `print_tts`, `print_mac_common` and `space_between` in `rustc_ast_pretty/src/pprust/state.rs`, and after
//! `rustc_ast_pretty/src/pp.rs`, at 6f5af70d5 (MIT or Apache-2.0).

use std::borrow::Cow;
use std::ops::Range;

use crate::lex::Edition;
use crate::macros::{bare, mark_of};
use crate::parse::is_reserved;
use crate::token::{Kind, Spacing, Token, View, Word};

/// How long lines are.
const MARGIN: isize = 78;
/// How much can stand in a line at least, however far it is indented.
const LEAST: isize = 60;
/// Wider than any line.
const ENDLESS: isize = 0xffff;
const INDENT: isize = 4;

/// These tokens as text. `edition` is that of tokens without a mark.
pub fn tokens(on: View<'_>, edition: Edition, range: Range<u32>) -> String {
    let mut lines = Lines::default();
    list(on, edition, range, &mut lines);
    lines.end()
}

fn list<'t>(on: View<'t>, edition: Edition, range: Range<u32>, lines: &mut Lines<'t>) {
    let mut at = range.start;
    while at < range.end {
        let token = on.list[at as usize];
        let last = if token.is_open() { on.partner(at) } else { at };
        if token.is_open() {
            group(on, edition, at..last, lines);
        } else if token.kind == Kind::DocStr {
            let around = "#".repeat(usize::from(token.hashes()));
            lines.text(format!("r{around}\"{}\"{around}", on.text(at)));
        } else {
            lines.text(text(on, at));
            if token.kind.is_doc() {
                lines.space(ENDLESS, 0);
            }
        }
        let next = last + 1;
        if next < range.end {
            let is_apart = match mark_of(on, last, edition).spacing() {
                Spacing::Alone => is_apart(on, edition, at, next),
                Spacing::Joint | Spacing::JointHidden => is_name(token.kind) && is_name(on.list[next as usize].kind),
            };
            if is_apart {
                lines.space(1, 0);
            }
        }
        at = next;
    }
}

/// Writes brackets and what is in them.
fn group<'t>(on: View<'t>, edition: Edition, Range { start: open, end: close }: Range<u32>, lines: &mut Lines<'t>) {
    let kind = on.list[open as usize].kind;
    let is_brace = kind == Kind::OpenBrace;
    let has_space = is_brace && close > open + 1 && mark_of(on, open, edition).spacing() == Spacing::Alone;
    if is_brace {
        lines.open(INDENT, true);
    }
    if kind != Kind::OpenGroup {
        lines.text(kind.sign());
    }
    if has_space {
        lines.space(1, 0);
    }
    lines.open(0, false);
    list(on, edition, open + 1..close, lines);
    lines.close();
    if has_space {
        lines.space(1, -INDENT);
    }
    if kind != Kind::OpenGroup {
        lines.text(on.list[close as usize].kind.sign());
    }
    if is_brace {
        lines.close();
    }
}

/// What is written at a token. No text belongs to a sign that the compiler wrote.
fn text(on: View<'_>, at: u32) -> &str {
    let token = on.list[at as usize];
    match token.kind.sign() {
        "" if token.is(Word::DollarCrate) => "$crate",
        "" => on.text(at),
        sign => sign,
    }
}

/// What a derive made, without what rustc's printer of trees adds and leaves out there: attributes, all `,`, and `where` or
/// `;` in front of a brace. `crate_at` says what to write for the `$crate` at a token.
pub fn plain(tokens: View<'_>, mut crate_at: impl FnMut(u32) -> String) -> String {
    let mut all: Vec<Cow<'_, str>> = Vec::new();
    let mut at = 0;
    while tokens.list[at as usize].kind != Kind::Eof {
        let token = tokens.list[at as usize];
        let before = all.last().map(|word| &**word);
        match token.kind {
            Kind::Pound if tokens.list[at as usize + 1].kind == Kind::OpenBracket => at = tokens.partner(at + 1),
            Kind::Comma | Kind::OpenGroup | Kind::CloseGroup => {}
            Kind::Shr => all.push("> >".into()),
            Kind::Shl => all.push("< <".into()),
            // The half of a longer sign has no text.
            Kind::Gt => all.push(">".into()),
            _ if token.is(Word::DollarCrate) => all.push(crate_at(at).into()),
            kind => {
                let is_extra = kind == Kind::OpenBrace && before == Some("where");
                if is_extra || kind == Kind::CloseBrace && before == Some(";") {
                    all.pop();
                }
                all.push(bare(tokens.text(at)).into());
            }
        }
        at += 1;
    }
    all.join(" ")
}

fn is_name(kind: Kind) -> bool {
    matches!(kind, Kind::Ident | Kind::RawIdent | Kind::ForcedKeyword)
}

/// Whether there is a space between two tokens if nobody knows better. Of brackets, `one` and `other` are the first.
fn is_apart(on: View<'_>, edition: Edition, one: u32, other: u32) -> bool {
    let [left, right] = [one, other].map(|at| on.list[at as usize]);
    // rustc looks at the word and not at how it is written, except for `r#`.
    let word = if left.kind == Kind::ForcedKeyword { Token::name(&on.text(one)[2..]).word() } else { left.word() };
    let is_free = || left.kind == Kind::RawIdent || !is_reserved(word, || mark_of(on, one, edition).edition());
    // What stands for a `$x:ident` is no name for these rules.
    let is_name = |kind, at| is_name(kind) && !mark_of(on, at, edition).is_fragment();
    match (left.kind, right.kind) {
        (Kind::OuterLineDoc | Kind::InnerLineDoc, _) => false,
        (Kind::Dot, right) if !right.is_sign() => false,
        (Kind::Dollar, right) if is_name(right, other) => false,
        (left, Kind::Comma | Kind::Semi | Kind::Dot) if !left.is_sign() => false,
        (left, Kind::Bang) if is_name(left, one) => !is_free(),
        (left, Kind::OpenParen) if is_name(left, one) => {
            !is_free() && !matches!(word, Word::Fn | Word::SelfUpper | Word::Pub)
        }
        (Kind::Pound, Kind::OpenBracket) => false,
        _ => true,
    }
}

/// What a text is made of, before it is known where its lines end.
enum Part<'t> {
    Text(Cow<'t, str>),
    /// Spaces, or the end of a line. Then the next one is indented by so much more than the block.
    Space {
        width: isize,
        offset: isize,
    },
    /// The start of a block. If it does not fit, all of its spaces end a line, or only as many as have to.
    Open {
        indent: isize,
        is_all: bool,
    },
    Close,
}

/// Finds out where lines have to end. This is the algorithm of Oppen in rustc, but all parts are known before the first one
/// is written.
#[derive(Default)]
struct Lines<'t> {
    /// With how much stands from here to the next space around it, which has to fit into the line.
    parts: Vec<(Part<'t>, isize)>,
    /// Those whose width is not known yet, and the ends of blocks between them.
    open: Vec<usize>,
    width: isize,
}

impl<'t> Lines<'t> {
    fn text(&mut self, text: impl Into<Cow<'t, str>>) {
        let text = text.into();
        self.width += text.len() as isize;
        self.parts.push((Part::Text(text), 0));
    }

    fn space(&mut self, width: isize, offset: isize) {
        self.measure();
        self.start(Part::Space { width, offset });
        self.width += width;
    }

    fn open(&mut self, indent: isize, is_all: bool) {
        self.start(Part::Open { indent, is_all });
    }

    fn close(&mut self) {
        self.start(Part::Close);
    }

    fn start(&mut self, part: Part<'t>) {
        self.open.push(self.parts.len());
        self.parts.push((part, -self.width));
    }

    /// Here is a space, or the end. So it is known how wide the blocks are that have ended, and what followed the last space.
    fn measure(&mut self) {
        let mut depth = 0;
        while let Some(&at) = self.open.last() {
            let (part, width) = &mut self.parts[at];
            match part {
                Part::Open { .. } if depth == 0 => return,
                Part::Open { .. } => depth -= 1,
                Part::Close => depth += 1,
                Part::Space { .. } | Part::Text(_) => {}
            }
            *width += self.width;
            let is_last = depth == 0 && matches!(part, Part::Space { .. });
            self.open.pop();
            if is_last {
                return;
            }
        }
    }

    fn end(mut self) -> String {
        self.measure();
        let mut made = String::new();
        // How much fits into this line, how far lines are indented, and how many spaces were not written yet.
        let (mut left, mut indent, mut waiting) = (MARGIN, 0, 0);
        // For each block that does not fit, how far lines were indented outside of it.
        let mut blocks: Vec<Option<(isize, bool)>> = Vec::new();
        for (part, width) in self.parts {
            match part {
                Part::Text(text) => {
                    made.extend(std::iter::repeat_n(' ', waiting as usize));
                    waiting = 0;
                    made.push_str(&text);
                    left -= text.len() as isize;
                }
                Part::Space { width: spaces, offset } => {
                    let fits = match blocks.last() {
                        Some(None) => true,
                        Some(Some((_, true))) => false,
                        Some(Some((_, false))) | None => width <= left,
                    };
                    if fits {
                        waiting += spaces;
                        left -= spaces;
                    } else {
                        made.push('\n');
                        waiting = indent + offset;
                        left = (MARGIN - waiting).max(LEAST);
                    }
                }
                Part::Open { indent: more, is_all } => {
                    let is_broken = width > left;
                    blocks.push(is_broken.then_some((indent, is_all)));
                    indent += if is_broken { more } else { 0 };
                }
                Part::Close => {
                    if let Some((outside, _)) = blocks.pop().expect("it was opened") {
                        indent = outside;
                    }
                }
            }
        }
        made
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lex::lex;
    use crate::text::Text;

    fn shown(text: &str) -> String {
        let text = Text::from_str(text);
        let on = lex(&text, Edition::E2021);
        assert!(on.faults.is_empty());
        tokens(on.view(&text), Edition::E2021, 0..on.list.len() as u32 - 1)
    }

    #[test]
    fn white_space_is_that_of_the_file() {
        for (text, expected) in [
            ("a+b", "a+b"),
            ("a  +\n b", "a + b"),
            ("a , b ;", "a, b;"),
            ("a . b", "a.b"),
            ("a :: b", "a :: b"),
            ("# [ a ( b ) ]", "#[a(b)]"),
            ("f (x)", "f(x)"),
            ("if (x)", "if (x)"),
            ("fn (x)", "fn(x)"),
            ("r#if (x)", "r#if(x)"),
            ("a !", "a!"),
            ("if !", "if !"),
            ("{ a }", "{ a }"),
            ("{a }", "{a}"),
            ("{ }", "{}"),
            ("[ a ]", "[a]"),
            ("/// a\nb", "/// a\nb"),
            ("$ a", "$a"),
            ("'a : 'b", "'a : 'b"),
            ("", ""),
        ] {
            assert_eq!(shown(text), expected, "{text}");
        }
    }

    #[test]
    fn long_lines_end_at_a_space() {
        let long = "a".repeat(40);
        // Only the space that does not fit any more ends a line.
        assert_eq!(shown(&format!("{long} + {long} + b")), format!("{long} +\n{long} + b"));
        // What stands behind a space has to fit up to the next one.
        assert_eq!(shown(&format!("{long} + {}", "b".repeat(35))), format!("{long} + {}", "b".repeat(35)));
        assert_eq!(shown(&format!("{long} + {}", "b".repeat(36))), format!("{long} +\n{}", "b".repeat(36)));
        // In braces, both ends are indented, and in other brackets nothing is.
        let two = format!("{long}, {long}");
        assert_eq!(shown(&format!("{{ {two} }}")), format!("{{\n    {long},\n    {long}\n}}"));
        assert_eq!(shown(&format!("({two})")), format!("({long},\n{long})"));
    }
}
