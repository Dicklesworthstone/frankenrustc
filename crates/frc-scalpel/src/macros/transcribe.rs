//! Makes the tokens of a right side. After `rustc_expand/src/mbe/transcribe.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::matcher::Binding;
use super::{Expander, Macro, Miss, Number, Op, Output, Piece, Takes, Variable, bare};
use crate::hygiene::{Context, Expansion, Hygiene};
use crate::lex::hash_of;
use crate::parse::{is_in_paths, is_reserved};
use crate::token::{Fragment, Kind, Mark, Source, Sources, Spacing, Token, Word};

/// More tokens than this in one crate go to rustc.
const MOST_TOKENS: usize = 1 << 30;

/// The contexts of the macro, and what becomes of them in this call. There is seldom more than one.
#[derive(Default)]
pub(super) struct Contexts(Vec<(Context, Context)>);

impl Contexts {
    #[inline]
    fn get(&mut self, context: Context, rules: &Macro, expansion: Expansion, hygiene: &mut Hygiene) -> Context {
        if let Some(&(_, new)) = self.0.iter().find(|(old, _)| *old == context) {
            return new;
        }
        let new = hygiene.apply(context, expansion, rules.transparency);
        self.0.push((context, new));
        new
    }
}

impl Expander {
    pub(super) fn make(
        &mut self,
        rules: &Macro,
        number: u32,
        files: &[Source],
        expansion: Expansion,
        output: &mut Output,
    ) -> Result<(), Miss> {
        let rule = &rules.rules[number as usize];
        let wrong = Miss::Right { rule: number };
        self.loops.clear();
        self.open.clear();
        self.contexts.0.clear();
        let variable =
            |number: u16| -> &Variable { &rules.variables[rule.variables.start as usize + usize::from(number)] };
        let mut next = rule.right.start;
        while next < rule.right.end {
            let op = &rules.ops[next as usize];
            next += 1;
            match *op {
                Op::Copy { from, to } => self.copy(rules, from as usize, to as usize, expansion, output),
                Op::Open(at) => {
                    self.open.push(output.tokens.len());
                    self.copy(rules, at as usize, at as usize + 1, expansion, output);
                }
                Op::Close(at) => {
                    self.copy(rules, at as usize, at as usize + 1, expansion, output);
                    let open = self.open.pop().expect("brackets come in pairs");
                    output.tokens.link(open, output.tokens.len() - 1);
                }
                Op::Put { variable: number, at } => {
                    let variable = variable(number);
                    let binding = self.found.binding(number, rules.chain(variable), &self.loops);
                    self.put(rules, variable.takes, binding, at, expansion, output);
                }
                Op::Repeat { ref variables, needs_one, behind } => {
                    let mut len = None;
                    for &number in &rules.lengths[variables.start as usize..variables.end as usize] {
                        let one = self.found.len(rules.chain(variable(number)), &self.loops);
                        if len.replace(one).is_some_and(|other| other != one) {
                            return Err(wrong);
                        }
                    }
                    match len {
                        None | Some(0) if needs_one => return Err(wrong),
                        None | Some(0) => next = behind,
                        Some(len) => self.loops.push((0, len)),
                    }
                }
                Op::Next { first, separator } => {
                    let (round, len) = self.loops.last_mut().expect("it was started");
                    *round += 1;
                    if round == len {
                        self.loops.pop();
                        continue;
                    }
                    if output.tokens.len() > MOST_TOKENS {
                        return Err(Miss::Unknown);
                    }
                    if let Some(at) = separator {
                        let template = &rules.template;
                        let at = at as usize;
                        // rustc keeps the hygiene that it has in the definition, and with it the edition of whoever wrote
                        // that. In a macro of another crate, that is taken for this crate.
                        let mark = template.marks[at];
                        let mark = mark.with_edition(output.hygiene.edition(mark.context()));
                        output.tokens.push(template.list[at], template.starts[at], mark);
                    }
                    next = first;
                }
                Op::Name { at, is_raw } => {
                    let token = rules.template.list[at as usize];
                    let mark = self.mark(rules, at, expansion, output);
                    let start = rules.template.starts[at as usize];
                    if is_raw {
                        let sources = Sources { files, made: &output.text };
                        let name = sources.text(start as usize..(start + token.len()) as usize).to_owned();
                        push_name(&name, true, token, mark, output);
                    } else {
                        let token = Token { kind: Kind::Ident, short: token.short - 2, ..token };
                        output.tokens.push(token, start + 2, mark);
                    }
                }
                Op::Number { what, at } => {
                    let of_loop = |out: u32| self.loops[self.loops.len() - 1 - out as usize];
                    let value = match what {
                        Number::Index(out) => of_loop(out).0,
                        Number::Len(out) => of_loop(out).1,
                        Number::Count { variable: number, depth } => {
                            let chain = rules.chain(variable(number));
                            self.found.count(chain, &self.loops, depth).ok_or(wrong)?
                        }
                    };
                    let mark = self.mark(rules, at, expansion, output);
                    let text = value.to_string();
                    let token = Token { detail: 10, payload: text.len() as u32, ..Token::sign(Kind::Int) };
                    let start = output.add(&text);
                    output.tokens.push(token, start, mark);
                }
                Op::Concat { ref pieces, is_string, at } => {
                    let mut text = String::new();
                    for piece in &rules.pieces[pieces.start as usize..pieces.end as usize] {
                        match *piece {
                            Piece::Text(from, to) => text += &rules.texts[from as usize..to as usize],
                            Piece::Variable(number) => {
                                let variable = variable(number);
                                let binding = self.found.binding(number, rules.chain(variable), &self.loops);
                                let sources = Sources { files, made: &output.text };
                                text += self.text_of(variable.takes, binding, sources).ok_or(wrong)?;
                            }
                        }
                    }
                    let mark = self.mark(rules, at, expansion, output);
                    // rustc normalizes what comes out.
                    if !text.is_ascii() || text.len() > usize::from(u16::MAX) - 2 {
                        return Err(Miss::Unknown);
                    }
                    if is_string {
                        let text = format!("\"{text}\"");
                        let token = Token { payload: text.len() as u32, ..Token::sign(Kind::Str) };
                        let start = output.add(&text);
                        output.tokens.push(token, start, mark);
                        continue;
                    }
                    let is_letter = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
                    let starts_well =
                        text.bytes().next().is_some_and(|first| is_letter(first) && !first.is_ascii_digit());
                    if !starts_well || !text.bytes().all(is_letter) {
                        return Err(wrong);
                    }
                    let token = Token::name(&text);
                    let word = token.word();
                    let is_raw = is_reserved(word, || rules.edition) && !is_in_paths(word) && word != Word::Underscore;
                    push_name(&text, is_raw, token, mark, output);
                }
                Op::Wrong => return Err(wrong),
            }
        }
        Ok(())
    }

    /// The mark of a token of the macro in this call.
    fn mark(&mut self, rules: &Macro, at: u32, expansion: Expansion, output: &mut Output) -> Mark {
        let mark = rules.template.marks[at as usize];
        mark.with_context(self.contexts.get(mark.context(), rules, expansion, &mut output.hygiene))
    }

    #[inline]
    fn copy(&mut self, rules: &Macro, from: usize, to: usize, expansion: Expansion, output: &mut Output) {
        // Most of the time it is a single token.
        if to == from + 1 {
            let mark = self.mark(rules, from as u32, expansion, output);
            output.tokens.push(rules.template.list[from], rules.template.starts[from], mark);
            return;
        }
        let marks = &rules.template.marks[from..to];
        output.tokens.list.extend_from_slice(&rules.template.list[from..to]);
        output.tokens.starts.extend_from_slice(&rules.template.starts[from..to]);
        if rules.is_plain {
            let context = self.contexts.get(marks[0].context(), rules, expansion, &mut output.hygiene);
            output.tokens.marks.extend(marks.iter().map(|mark| mark.with_context(context)));
        } else {
            for mark in marks {
                let context = self.contexts.get(mark.context(), rules, expansion, &mut output.hygiene);
                output.tokens.marks.push(mark.with_context(context));
            }
        }
    }

    /// Puts in what a variable stands for. The token of the macro is the `$`.
    fn put(
        &mut self,
        rules: &Macro,
        takes: Takes,
        binding: Binding,
        at: u32,
        expansion: Expansion,
        output: &mut Output,
    ) {
        let Binding { from, to, flags, half } = binding;
        let fragment = match takes {
            Takes::Tree => return self.put_tokens(from, to, output),
            Takes::Ident | Takes::Lifetime => {
                let from = from as usize;
                let mark = self.input.marks[from].with_spacing(Spacing::Alone).as_fragment();
                output.tokens.push(self.input.list[from], self.input.starts[from], mark);
                return;
            }
            Takes::Fragment(fragment) => fragment,
        };
        let mark = self.mark(rules, at, expansion, output);
        let start = rules.template.starts[at as usize];
        let detail = fragment as u8 | flags;
        let bracket = |kind| Token { detail, ..Token::sign(kind) };
        let open = output.tokens.len();
        output.tokens.push(bracket(Kind::OpenGroup), start, mark);
        match self.group_in(from, to, fragment, detail) {
            Some(at) => {
                self.put_tokens(from, at, output);
                self.put_tokens(at + 1, to - 1, output);
            }
            None => self.put_tokens(from, to, output),
        }
        if let Some(kind) = half {
            let len = if kind == Kind::Shr { 2 } else { 1 };
            let token = Token { short: len, ..Token::sign(kind) };
            let to = to as usize;
            output.tokens.push(token, self.input.starts[to] - u32::from(len), self.input.marks[to]);
        }
        // rustc makes these two tokens anew.
        let is_semi = || output.tokens.len() == open + 2 && output.tokens.list[open + 1].kind == Kind::Semi;
        if fragment == Fragment::Guard || fragment == Fragment::Stmt && is_semi() {
            let mark = &mut output.tokens.marks[open + 1];
            *mark = mark.with_spacing(Spacing::Alone);
        }
        output.tokens.push(bracket(Kind::CloseGroup), start, mark);
        output.tokens.link(open, output.tokens.len() - 1);
    }

    /// The group up to the end of a fragment whose brackets are not put in. rustc keeps the tokens with each expression,
    /// item and statement. If parsing the fragment only gives back what is in a group, it still has the tokens from there,
    /// and attributes before the group are added to it. For anything else, a group that says the same is not repeated.
    pub(super) fn group_in(&self, from: u32, to: u32, fragment: Fragment, detail: u8) -> Option<u32> {
        let kind = |at: u32| self.input.list[at as usize].kind;
        // The `if` of a guard is not in the expression.
        let mut at = from + u32::from(fragment == Fragment::Guard && kind(from) != Kind::OpenGroup);
        if fragment.is_expr() || matches!(fragment, Fragment::Item | Fragment::Stmt | Fragment::Guard) {
            while kind(at) == Kind::Pound && kind(at + 1) == Kind::OpenBracket {
                at += self.input.list[at as usize + 1].payload + 2;
            }
        }
        let group = self.input.list[at as usize];
        let inner = group.fragment().filter(|_| group.kind == Kind::OpenGroup && at + group.payload + 1 == to)?;
        let is_kept = match fragment {
            Fragment::Item => inner == Fragment::Item,
            Fragment::Stmt => inner.is_expr() || matches!(inner, Fragment::Item | Fragment::Stmt),
            Fragment::Guard => inner.is_expr() || inner == Fragment::Guard,
            _ if fragment.is_expr() => inner.is_expr(),
            _ => group.detail == detail,
        };
        is_kept.then_some(at)
    }

    #[inline]
    fn put_tokens(&self, from: u32, to: u32, output: &mut Output) {
        let range = from as usize..to as usize;
        if to == from + 1 {
            let from = range.start;
            output.tokens.push(self.input.list[from], self.input.starts[from], self.input.marks[from]);
            return;
        }
        output.tokens.list.extend_from_slice(&self.input.list[range.clone()]);
        output.tokens.starts.extend_from_slice(&self.input.starts[range.clone()]);
        output.tokens.marks.extend_from_slice(&self.input.marks[range]);
    }

    /// What a variable adds to `${concat(…)}`: a name, or what a string or number without a suffix says.
    fn text_of<'t>(&self, takes: Takes, binding: Binding, sources: Sources<'t>) -> Option<&'t str> {
        let Binding { mut from, mut to, .. } = binding;
        if takes == Takes::Fragment(Fragment::Literal) {
            while self.input.list[from as usize].kind == Kind::OpenGroup {
                from += 1;
                to -= 1;
            }
        }
        let (token, mark) = (self.input.list[from as usize], self.input.marks[from as usize]);
        let start = self.input.starts[from as usize];
        let text = || sources.text(start as usize..(start + token.len()) as usize);
        let is_name =
            token.kind == Kind::Ident && (takes == Takes::Ident || takes == Takes::Tree && !mark.is_fragment());
        let is_literal = takes == Takes::Fragment(Fragment::Literal);
        if from + 1 != to || token.suffix() != 0 {
            None
        } else if is_name || is_literal && token.kind == Kind::Int {
            Some(text())
        } else if (is_literal || takes == Takes::Tree) && token.kind == Kind::Str {
            let text = text();
            Some(&text[1..text.len() - 1])
        } else {
            None
        }
    }
}

/// Adds a name that stands nowhere like this.
fn push_name(name: &str, is_raw: bool, token: Token, mark: Mark, output: &mut Output) {
    let name = bare(name);
    let text = if is_raw { format!("r#{name}") } else { name.to_owned() };
    let kind = if is_raw { Kind::RawIdent } else { Kind::Ident };
    debug_assert_eq!(token.payload, hash_of(name));
    let start = output.add(&text);
    output.tokens.push(Token { kind, short: text.len() as u16, ..token }, start, mark);
}
