//! Reads the definition of a macro. After `rustc_expand/src/mbe/macro_rules.rs`, `rustc_expand/src/mbe/quoted.rs`,
//! `rustc_expand/src/mbe/macro_check.rs` and `rustc_expand/src/mbe/metavar_expr.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::{Macro, Number, Often, Op, Piece, Rule, Step, Takes, Variable, bare, follow, mark_of};
use crate::hygiene::{Context, Hygiene, Transparency};
use crate::lex::Edition;
use crate::parse::{DEEPEST, Gate, Parsed, Stop, Why, is_in_paths, is_reserved};
use crate::token::{Fragment, Kind, Mark, Spacing, Stream, Token, View, Word};

/// Where a macro is defined.
#[derive(Clone, Copy)]
pub struct Definition<'d> {
    pub tokens: View<'d>,
    /// The rules, without the brackets around them. For `macro name(…) { … }`, everything from the first bracket on.
    pub from: u32,
    pub to: u32,
    /// That of the macro, and of all tokens without a mark.
    pub edition: Edition,
    /// Whether it is `macro_rules!`, whose rules end with `;`. Those of `macro` end with `,`.
    pub is_macro_rules: bool,
    pub transparency: Transparency,
}

/// Reads a definition. Where rustc finds something wrong with it, this stops.
pub fn define(definition: Definition, hygiene: &Hygiene) -> Parsed<Macro> {
    let rules = Macro {
        edition: definition.edition,
        transparency: definition.transparency,
        gates: Vec::new(),
        rules: Vec::new(),
        steps: Vec::new(),
        ops: Vec::new(),
        template: Stream::default(),
        is_plain: true,
        variables: Vec::new(),
        chains: Vec::new(),
        lengths: Vec::new(),
        pieces: Vec::new(),
        texts: String::new(),
    };
    let tokens = definition.tokens;
    let mut reader = Reader { definition, tokens, hygiene, rules, names: Vec::new(), first_op: 0, depth: 0 };
    reader.rules()?;
    let marks = &reader.rules.template.marks;
    reader.rules.is_plain = marks.iter().all(|mark| mark.context() == marks[0].context());
    Ok(reader.rules)
}

/// A piece of a definition. Tokens are given by their number in the text of the definition.
pub(super) enum Part {
    Token(u32),
    /// `$crate`, by its `$`.
    Crate(u32),
    Group {
        open: u32,
        inner: Vec<Part>,
    },
    Repeat {
        inner: Vec<Part>,
        separator: Option<u32>,
        often: Often,
    },
    /// `$x:…` in a left side.
    Declared {
        name: u32,
        takes: Takes,
    },
    /// `$x` in a right side, by its `$`.
    Used(u32),
    /// `${…}`, by its bracket.
    Special {
        brace: u32,
        what: Special,
    },
}

pub(super) enum Special {
    Count {
        name: u32,
        depth: u32,
    },
    Ignore {
        name: u32,
    },
    Index(u32),
    Len(u32),
    /// Names that stand behind a `$` are variables.
    Concat {
        pieces: Vec<(u32, bool)>,
        is_string: bool,
    },
}

impl Part {
    /// The names of variables that decide how often the repetition around this is made.
    fn names(&self, each: &mut impl FnMut(u32)) {
        match self {
            Part::Token(_) | Part::Crate(_) | Part::Declared { .. } => {}
            Part::Group { inner, .. } | Part::Repeat { inner, .. } => inner.iter().for_each(|part| part.names(each)),
            Part::Used(dollar) => each(dollar + 1),
            Part::Special { what, .. } => match what {
                Special::Count { name, .. } | Special::Ignore { name } => each(*name),
                Special::Index(_) | Special::Len(_) => {}
                Special::Concat { pieces, .. } => {
                    pieces.iter().filter(|(_, is_variable)| *is_variable).for_each(|&(at, _)| each(at))
                }
            },
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Side {
    Left,
    Right,
}

pub(super) struct Reader<'d> {
    definition: Definition<'d>,
    pub(super) tokens: View<'d>,
    hygiene: &'d Hygiene,
    rules: Macro,
    /// Of the variables of this rule: the token with the name, and the context that counts.
    names: Vec<(u32, Context)>,
    /// The first operation of this rule.
    first_op: usize,
    depth: u32,
}

impl Reader<'_> {
    fn stop<T>(&self, why: Why, token: u32) -> Parsed<T> {
        Err(Stop { why, token })
    }

    /// rustc reports an error here.
    pub(super) fn wrong<T>(&self, token: u32) -> Parsed<T> {
        self.stop(Why::Token, token)
    }

    pub(super) fn token(&self, at: u32) -> Token {
        self.tokens.list[at as usize]
    }

    fn mark(&self, at: u32) -> Mark {
        mark_of(self.tokens, at, self.definition.edition)
    }

    pub(super) fn edition(&self, at: u32) -> Edition {
        self.mark(at).edition()
    }

    /// Whether a macro had `$x` where this name or lifetime stands.
    pub(super) fn is_fragment(&self, at: u32) -> bool {
        self.mark(at).is_fragment()
    }

    fn name(&self, at: u32) -> &str {
        bare(self.tokens.text(at))
    }

    fn gate(&mut self, gate: Gate, at: u32) {
        self.rules.gates.push((gate, self.tokens.starts[at as usize]));
    }

    fn rules(&mut self) -> Parsed {
        let Definition { mut from, to, is_macro_rules, .. } = self.definition;
        if from == to {
            return self.wrong(from);
        }
        while from < to {
            if self.token(from).is(Word::Unsafe) || self.token(from).kind == Kind::ForcedKeyword {
                return self.stop(Why::Unknown, from);
            }
            // Rules for attributes and derives, which are unstable.
            if self.token(from).kind == Kind::Ident && matches!(self.name(from), "attr" | "derive") {
                return self.stop(Why::Unknown, from);
            }
            let (left, behind) = self.group(from, Side::Left)?;
            follow::check(self, &left)?;
            // `macro name(…) { … }` is one rule without the arrow.
            let is_short = !is_macro_rules && self.rules.rules.is_empty() && self.token(behind).kind == Kind::OpenBrace;
            let arrow_ends = if is_short { behind } else { behind + 1 };
            if !is_short && (behind == to || self.token(behind).kind != Kind::FatArrow) || arrow_ends == to {
                return self.wrong(behind);
            }
            let (right, behind) = self.group(arrow_ends, Side::Right)?;
            self.rule(&left, &right)?;
            from = behind;
            if from < to {
                let end = if is_macro_rules { Kind::Semi } else { Kind::Comma };
                if is_short || self.token(from).kind != end {
                    return self.wrong(from);
                }
                from += 1;
            }
        }
        Ok(())
    }

    /// A side of a rule, and the token behind it.
    fn group(&mut self, at: u32, side: Side) -> Parsed<(Vec<Part>, u32)> {
        if !self.token(at).is_open() {
            return self.wrong(at);
        }
        let close = self.tokens.partner(at);
        Ok((self.parts(at + 1, close, side)?, close + 1))
    }

    fn parts(&mut self, mut at: u32, end: u32, side: Side) -> Parsed<Vec<Part>> {
        self.depth += 1;
        if self.depth > DEEPEST {
            return self.stop(Why::Depth, at);
        }
        let mut parts = Vec::new();
        while at < end {
            let token = self.token(at);
            if token.is_open() {
                let (inner, behind) = self.group(at, side)?;
                parts.push(Part::Group { open: at, inner });
                at = behind;
            } else if token.kind == Kind::Dollar && at + 1 < end {
                let part = self.dollar(&mut at, end, side)?;
                parts.push(part);
            } else if token.kind == Kind::ForcedKeyword {
                return self.stop(Why::Unknown, at);
            } else {
                parts.push(Part::Token(at));
                at += 1;
            }
        }
        self.depth -= 1;
        Ok(parts)
    }

    /// What starts with a `$` that is not the last token between its brackets.
    fn dollar(&mut self, at: &mut u32, end: u32, side: Side) -> Parsed<Part> {
        let dollar = *at;
        let next = self.token(dollar + 1);
        *at += 2;
        match next.kind {
            Kind::OpenParen => {
                let (inner, behind) = self.group(dollar + 1, side)?;
                *at = behind;
                let (separator, often) = self.often(at, end)?;
                Ok(Part::Repeat { inner, separator, often })
            }
            Kind::OpenBrace if side == Side::Right => {
                *at = self.tokens.partner(dollar + 1) + 1;
                let what = self.special(dollar + 1)?;
                let gate = match what {
                    Special::Concat { .. } => Gate::MacroMetavarExprConcat,
                    _ => Gate::MacroMetavarExpr,
                };
                self.gate(gate, dollar + 1);
                Ok(Part::Special { brace: dollar + 1, what })
            }
            Kind::Ident if next.is(Word::Crate) => Ok(Part::Crate(dollar)),
            Kind::Ident | Kind::RawIdent if side == Side::Right => Ok(Part::Used(dollar)),
            Kind::Ident | Kind::RawIdent => {
                let takes = dollar + 3;
                if takes >= end || self.token(dollar + 2).kind != Kind::Colon {
                    return self.wrong(dollar);
                }
                let is_name = matches!(self.token(takes).kind, Kind::Ident | Kind::RawIdent);
                let Some(found) = is_name.then(|| takes_of(self.name(takes), self.edition(takes))).flatten() else {
                    return self.wrong(takes);
                };
                if found == Takes::Fragment(Fragment::Guard) {
                    self.gate(Gate::MacroGuardMatcher, takes);
                }
                *at = takes + 1;
                Ok(Part::Declared { name: dollar + 1, takes: found })
            }
            Kind::Dollar if side == Side::Right => {
                self.gate(Gate::MacroMetavarExpr, dollar + 1);
                Ok(Part::Token(dollar + 1))
            }
            Kind::ForcedKeyword => self.stop(Why::Unknown, dollar + 1),
            _ => self.wrong(dollar + 1),
        }
    }

    /// The separator and the sign behind `$(…)`.
    fn often(&self, at: &mut u32, end: u32) -> Parsed<(Option<u32>, Often)> {
        let sign = |at: u32| match self.token(at).kind {
            Kind::Star if at < end => Some(Often::Any),
            Kind::Plus if at < end => Some(Often::Some),
            Kind::Question if at < end => Some(Often::Maybe),
            _ => None,
        };
        let first = *at;
        if let Some(often) = sign(first) {
            *at += 1;
            return Ok((None, often));
        }
        if first >= end || self.token(first).is_open() {
            return self.wrong(first);
        }
        *at += 2;
        match sign(first + 1) {
            Some(often) if often != Often::Maybe => Ok((Some(first), often)),
            _ => self.wrong(first),
        }
    }

    // `${…}`.

    /// The next of the tokens between two brackets, which has to be a plain name.
    fn special_name(&self, at: &mut u32, end: u32) -> Parsed<u32> {
        *at += 1;
        if *at <= end && self.token(*at - 1).kind == Kind::Ident { Ok(*at - 1) } else { self.wrong(*at - 1) }
    }

    fn eat(&self, kind: Kind, at: &mut u32, end: u32) -> bool {
        let is = *at < end && self.token(*at).kind == kind;
        *at += u32::from(is);
        is
    }

    fn special(&self, brace: u32) -> Parsed<Special> {
        let mut at = brace + 1;
        let end = self.tokens.partner(brace);
        let name = self.special_name(&mut at, end)?;
        if self.token(at).kind != Kind::OpenParen || self.tokens.partner(at) + 1 != end {
            return self.wrong(at);
        }
        let end = end - 1;
        at += 1;
        let what = match self.name(name) {
            word @ ("concat" | "concat_str") => {
                let mut pieces = Vec::new();
                loop {
                    let is_variable = self.eat(Kind::Dollar, &mut at, end);
                    let is_string = !is_variable && at < end && self.token(at).kind == Kind::Str;
                    if is_string && self.token(at).suffix() == 0 {
                        at += 1;
                    } else {
                        self.special_name(&mut at, end)?;
                    }
                    pieces.push((at - 1, is_variable));
                    if at == end {
                        break;
                    }
                    if !self.eat(Kind::Comma, &mut at, end) {
                        return self.wrong(at);
                    }
                }
                if pieces.len() < 2 {
                    return self.wrong(name);
                }
                Special::Concat { pieces, is_string: word == "concat_str" }
            }
            word @ ("count" | "ignore") => {
                if !self.eat(Kind::Dollar, &mut at, end) {
                    return self.wrong(at);
                }
                let name = self.special_name(&mut at, end)?;
                if word == "ignore" {
                    Special::Ignore { name }
                } else if self.eat(Kind::Comma, &mut at, end) {
                    if at == end {
                        return self.wrong(at);
                    }
                    Special::Count { name, depth: self.depth_of(&mut at, end)? }
                } else {
                    Special::Count { name, depth: 0 }
                }
            }
            "index" => Special::Index(self.depth_of(&mut at, end)?),
            "len" => Special::Len(self.depth_of(&mut at, end)?),
            _ => return self.wrong(name),
        };
        if at == end { Ok(what) } else { self.wrong(at) }
    }

    /// A number, or 0 if there is none.
    fn depth_of(&self, at: &mut u32, end: u32) -> Parsed<u32> {
        if *at == end {
            return Ok(0);
        }
        let token = self.token(*at);
        if token.kind != Kind::Int || token.suffix() != 0 {
            return self.wrong(*at);
        }
        let digits = self.tokens.text(*at).replace('_', "");
        *at += 1;
        let base = u32::from(token.detail);
        let digits = if base == 10 { &digits } else { &digits[2..] };
        match u64::from_str_radix(digits, base) {
            // All numbers above are as wrong as this one.
            Ok(depth) => Ok(depth.min(u64::from(u32::MAX)) as u32),
            Err(_) => self.stop(Why::Unknown, *at - 1),
        }
    }

    // A rule.

    fn rule(&mut self, left: &[Part], right: &[Part]) -> Parsed {
        self.names.clear();
        let [first_step, first_variable, first_op] =
            [self.rules.steps.len(), self.rules.variables.len(), self.rules.ops.len()].map(|len| len as u32);
        let mut repeats = 0;
        self.left(left, &mut Vec::new(), &mut repeats)?;
        self.rules.steps.push(Step::End);
        self.first_op = first_op as usize;
        self.right(right, 0, first_variable)?;
        self.rules.rules.push(Rule {
            left: first_step,
            right: first_op..self.rules.ops.len() as u32,
            variables: first_variable..self.rules.variables.len() as u32,
            repeats,
        });
        Ok(())
    }

    /// Two spellings can be the same name if one of them has letters outside of ASCII. This says `Unknown` then.
    fn is_same_name(&self, one: u32, other: u32) -> Parsed<bool> {
        if self.name(one) == self.name(other) {
            return Ok(true);
        }
        let is_unicode = |at| self.token(at).detail == Word::Unicode as u8;
        if is_unicode(one) || is_unicode(other) { self.stop(Why::Unknown, one) } else { Ok(false) }
    }

    /// The number of a variable in this rule.
    fn find(&self, name: u32) -> Parsed<Option<u16>> {
        let context = self.hygiene.of_macro_rules(self.mark(name).context());
        for (number, &(known, known_context)) in self.names.iter().enumerate() {
            if context == known_context && self.is_same_name(name, known)? {
                return Ok(Some(number as u16));
            }
        }
        Ok(None)
    }

    fn text_of(&mut self, at: u32) -> u32 {
        let start = self.rules.texts.len() as u32;
        let token = self.token(at);
        if token.has_name() || token.kind.is_literal() {
            self.rules.texts.push_str(self.tokens.text(at));
        }
        start
    }

    /// The token for `$crate`, by its `$`, and where it starts.
    fn dollar_crate(&self, dollar: u32) -> (Token, u32) {
        let mut token = self.token(dollar + 1);
        token.detail = Word::DollarCrate as u8;
        let mut start = self.tokens.starts[dollar as usize + 1];
        // `$ crate` is taken as well.
        if self.tokens.touches_next(dollar) {
            token.short += 1;
            start -= 1;
        }
        (token, start)
    }

    fn left(&mut self, parts: &[Part], chain: &mut Vec<u16>, repeats: &mut u16) -> Parsed {
        for part in parts {
            match part {
                // Documentation in a left side takes nothing.
                Part::Token(at) if self.token(*at).kind.is_doc() => {}
                Part::Token(at) => {
                    let text = self.text_of(*at);
                    self.rules.steps.push(Step::Token { token: self.token(*at), text });
                }
                Part::Crate(dollar) => {
                    let (token, _) = self.dollar_crate(*dollar);
                    self.rules.steps.push(Step::Token { token, text: 0 });
                }
                Part::Group { open, inner } => {
                    self.rules.steps.push(Step::Token { token: self.token(*open), text: 0 });
                    self.left(inner, chain, repeats)?;
                    let close = self.token(self.tokens.partner(*open));
                    self.rules.steps.push(Step::Token { token: close, text: 0 });
                }
                Part::Repeat { inner, separator, often } => {
                    let repeat = *repeats;
                    let Some(next) = repeats.checked_add(1) else { return self.stop(Why::Unknown, 0) };
                    *repeats = next;
                    let start = self.rules.steps.len();
                    self.rules.steps.push(Step::End);
                    chain.push(repeat);
                    self.left(inner, chain, repeats)?;
                    chain.pop();
                    let first = start as u32 + 1;
                    if let Some(at) = separator {
                        let text = self.text_of(*at);
                        self.rules.steps.push(Step::Separator { token: self.token(*at), text });
                        self.rules.steps.push(Step::AfterSeparator { repeat, first });
                    } else {
                        self.rules.steps.push(Step::Again { repeat, often: *often, first });
                    }
                    let behind = self.rules.steps.len() as u32;
                    self.rules.steps[start] = Step::Start { repeat, often: *often, behind };
                }
                Part::Declared { name, takes } => {
                    // The same name twice is an error.
                    if self.find(*name)?.is_some() {
                        return self.wrong(*name);
                    }
                    let variable = self.names.len();
                    if variable > usize::from(u16::MAX) {
                        return self.stop(Why::Unknown, *name);
                    }
                    self.names.push((*name, self.hygiene.of_macro_rules(self.mark(*name).context())));
                    let from = self.rules.chains.len() as u32;
                    self.rules.chains.extend_from_slice(chain);
                    let chain = from..self.rules.chains.len() as u32;
                    self.rules.variables.push(Variable { takes: *takes, chain });
                    self.rules.steps.push(Step::Variable { variable: variable as u16, takes: *takes });
                }
                Part::Used(at) | Part::Special { brace: at, .. } => return self.wrong(*at),
            }
        }
        Ok(())
    }

    /// Adds a token to those that right sides copy, and returns its number.
    fn add(&mut self, token: Token, start: u32, mark: Mark) -> u32 {
        self.rules.template.push(token, start, mark.with_edition(self.rules.edition));
        self.rules.template.len() as u32 - 1
    }

    /// Adds an operation that copies these tokens, or makes the last one longer.
    fn copy(&mut self, from: u32, to: u32) {
        match self.rules.ops[self.first_op..].last_mut() {
            Some(Op::Copy { to: end, .. }) if *end == from => *end = to,
            _ => self.rules.ops.push(Op::Copy { from, to }),
        }
    }

    fn add_and_copy(&mut self, token: Token, start: u32, mark: Mark) {
        let at = self.add(token, start, mark);
        self.copy(at, at + 1);
    }

    fn right(&mut self, parts: &[Part], depth: u32, first_variable: u32) -> Parsed {
        for part in parts {
            match part {
                Part::Token(at) => {
                    let mark = self.mark(*at).with_spacing(Spacing::Alone);
                    self.add_and_copy(self.token(*at), self.tokens.starts[*at as usize], mark);
                }
                Part::Crate(dollar) => {
                    let (token, start) = self.dollar_crate(*dollar);
                    let mark = self.mark(*dollar + 1).with_spacing(Spacing::Alone);
                    self.add_and_copy(token, start, mark);
                }
                Part::Group { open, inner } => {
                    let close = self.tokens.partner(*open);
                    let first_op = self.rules.ops.len();
                    let from = self.add(self.token(*open), self.tokens.starts[*open as usize], self.mark(*open));
                    self.rules.ops.push(Op::Open(from));
                    self.right(inner, depth, first_variable)?;
                    let token = self.token(close);
                    let mut mark = self.mark(close);
                    if token.kind == Kind::CloseBracket {
                        mark = mark.with_spacing(Spacing::Alone);
                    }
                    let to = self.add(token, self.tokens.starts[close as usize], mark);
                    let is_ready = match self.rules.ops[first_op + 1..] {
                        [] => true,
                        [Op::Copy { from: first, to: last }] => first == from + 1 && last == to,
                        _ => false,
                    };
                    if is_ready {
                        self.rules.template.link(from as usize, to as usize);
                        self.rules.ops.truncate(first_op);
                        self.copy(from, to + 1);
                    } else {
                        self.rules.ops.push(Op::Close(to));
                    }
                }
                Part::Repeat { inner, separator, often } => {
                    self.repeat(inner, *separator, *often, depth, first_variable)?;
                }
                Part::Used(dollar) => self.used(*dollar, depth, first_variable)?,
                Part::Special { brace, what } => self.right_special(*brace, what, depth, first_variable)?,
                Part::Declared { name, .. } => return self.wrong(*name),
            }
        }
        Ok(())
    }

    fn repeat(
        &mut self,
        inner: &[Part],
        separator: Option<u32>,
        often: Often,
        depth: u32,
        first_variable: u32,
    ) -> Parsed {
        let mut names = Vec::new();
        inner.iter().for_each(|part| part.names(&mut |name| names.push(name)));
        let from = self.rules.lengths.len();
        for name in names {
            let Some(variable) = self.find(name)? else { continue };
            // One that does not repeat here any more says nothing.
            let repeats_here = self.rules.variables[first_variable as usize + usize::from(variable)].chain.len();
            if repeats_here > depth as usize && !self.rules.lengths[from..].contains(&variable) {
                self.rules.lengths.push(variable);
            }
        }
        let variables = from as u32..self.rules.lengths.len() as u32;
        let start = self.rules.ops.len();
        self.rules.ops.push(Op::Wrong);
        self.right(inner, depth + 1, first_variable)?;
        // Separators are the only tokens that keep their hygiene.
        let separator = separator.map(|at| {
            let mark = self.mark(at).with_spacing(Spacing::Alone);
            self.rules.template.push(self.token(at), self.tokens.starts[at as usize], mark);
            self.rules.template.len() as u32 - 1
        });
        self.rules.ops.push(Op::Next { first: start as u32 + 1, separator });
        if !variables.is_empty() {
            let behind = self.rules.ops.len() as u32;
            self.rules.ops[start] = Op::Repeat { variables, needs_one: often == Often::Some, behind };
        }
        Ok(())
    }

    fn used(&mut self, dollar: u32, depth: u32, first_variable: u32) -> Parsed {
        let name = dollar + 1;
        // A name that a macro got as `$x` is a plain one from here on.
        let mark = self.mark(name).with_spacing(Spacing::Alone).as_no_fragment();
        if let Some(variable) = self.find(name)? {
            let is_single = self.rules.variables[first_variable as usize + usize::from(variable)].chain.len();
            let start = self.tokens.starts[dollar as usize];
            let at = self.add(Token::sign(Kind::Dollar), start, mark);
            let op = if is_single <= depth as usize { Op::Put { variable, at } } else { Op::Wrong };
            self.rules.ops.push(op);
            return Ok(());
        }
        // Without a variable, both tokens stay. Of the name, only the letters are left, and `r#` is guessed again.
        let (dollar_token, start) = (self.token(dollar), self.tokens.starts[dollar as usize]);
        self.add_and_copy(dollar_token, start, mark.with_spacing(Spacing::JointHidden));
        let token = self.token(name);
        let word = Token { kind: Kind::Ident, ..token }.word();
        let is_raw = is_reserved(word, || self.rules.edition) && !is_in_paths(word) && word != Word::Underscore;
        let start = self.tokens.starts[name as usize];
        if is_raw == (token.kind == Kind::RawIdent) {
            self.add_and_copy(token, start, mark);
        } else {
            let at = self.add(token, start, mark);
            self.rules.ops.push(Op::Name { at, is_raw });
        }
        Ok(())
    }

    fn right_special(&mut self, brace: u32, what: &Special, depth: u32, first_variable: u32) -> Parsed {
        // What stands there is made of the whole `${…}`, whose hygiene is that of its brackets.
        let mark = self.mark(brace).with_spacing(Spacing::Alone);
        let op = match what {
            Special::Ignore { name } => {
                if self.find(*name)?.is_none() {
                    self.rules.ops.push(Op::Wrong);
                }
                return Ok(());
            }
            Special::Count { name, depth } => match self.find(*name)? {
                Some(variable) => {
                    let at = self.add(Token::sign(Kind::Dollar), self.tokens.starts[brace as usize], mark);
                    Op::Number { what: Number::Count { variable, depth: *depth }, at }
                }
                None => Op::Wrong,
            },
            Special::Index(out) | Special::Len(out) if *out < depth => {
                let at = self.add(Token::sign(Kind::Dollar), self.tokens.starts[brace as usize], mark);
                let is_index = matches!(what, Special::Index(_));
                Op::Number { what: if is_index { Number::Index(*out) } else { Number::Len(*out) }, at }
            }
            Special::Index(_) | Special::Len(_) => Op::Wrong,
            Special::Concat { pieces, is_string } => {
                let from = self.rules.pieces.len() as u32;
                let mut is_wrong = false;
                for &(at, is_variable) in pieces {
                    if is_variable {
                        let found = self.find(at)?;
                        let repeats = found.map(|variable| {
                            self.rules.variables[first_variable as usize + usize::from(variable)].chain.len()
                        });
                        is_wrong |= repeats.is_none_or(|repeats| repeats > depth as usize);
                        self.rules.pieces.push(Piece::Variable(found.unwrap_or(0)));
                    } else {
                        let text = self.tokens.text(at);
                        let text = if self.token(at).kind == Kind::Str { &text[1..text.len() - 1] } else { text };
                        let start = self.rules.texts.len() as u32;
                        self.rules.texts.push_str(text);
                        self.rules.pieces.push(Piece::Text(start, start + text.len() as u32));
                    }
                }
                let pieces = from..self.rules.pieces.len() as u32;
                let at = self.add(Token::sign(Kind::Dollar), self.tokens.starts[brace as usize], mark);
                if is_wrong { Op::Wrong } else { Op::Concat { pieces, is_string: *is_string, at } }
            }
        };
        self.rules.ops.push(op);
        Ok(())
    }
}

/// What a `$x` with this word behind the `:` takes.
fn takes_of(word: &str, edition: Edition) -> Option<Takes> {
    let fragment = match word {
        "tt" => return Some(Takes::Tree),
        "ident" => return Some(Takes::Ident),
        "lifetime" => return Some(Takes::Lifetime),
        "item" => Fragment::Item,
        "block" => Fragment::Block,
        "stmt" => Fragment::Stmt,
        "pat" if edition < Edition::E2021 => Fragment::PatInferred,
        "pat" => Fragment::Pat,
        "pat_param" => Fragment::PatParam,
        "expr" if edition < Edition::E2024 => Fragment::ExprInferred,
        "expr" => Fragment::Expr,
        "expr_2021" => Fragment::Expr2021,
        "ty" => Fragment::Ty,
        "literal" => Fragment::Literal,
        "meta" => Fragment::Meta,
        "path" => Fragment::Path,
        "vis" => Fragment::Vis,
        "guard" => Fragment::Guard,
        _ => return None,
    };
    Some(Takes::Fragment(fragment))
}
