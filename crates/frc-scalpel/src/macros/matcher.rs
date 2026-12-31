//! Finds the rule that takes a call, and what its variables stand for. After `rustc_expand/src/mbe/macro_parser.rs`,
//! `rustc_parse/src/parser/nonterminal.rs` and `rustc_ast/src/tokenstream.rs` at 6f5af70d5 (MIT or Apache-2.0).
//!
//! rustc tries a left side in all ways at once, one token after the other. There is no way back: if a `$x` can start at a
//! token, nothing else may be possible there, and if it does not end well, the call is an error. Nearly always the next token
//! leaves only one way, and as long as that is so, [`Expander::fits`] follows that one alone. When a token leaves more, as the
//! comma in `$($x:expr),* $(,)?` does, [`Expander::threads`] does what rustc does, until there is one again.

use super::{Call, Expander, Macro, Miss, Often, Passed, Rule, Step, Takes, mark_of};
use crate::hygiene::Context;
use crate::parse::{self, Why, begins_expr, begins_type};
use crate::token::{Fragment, IS_LITERAL, Kind, MADE, Mark, Sources, Spacing, Stream, Token, Word};
use crate::tree::NodeKind;

/// Steps, or variables that take nothing, without a token in between. No left side that a person wrote comes near to it.
const MOST_STEPS: u32 = 1 << 16;

/// Copies the tokens of a call. Documentation becomes the attribute that it stands for.
pub(super) fn read(call: Call, input: &mut Stream) {
    input.clear();
    let Call { tokens, from, to, edition } = call;
    let range = from as usize..to as usize;
    let end = Mark::new(Context::ROOT, edition, Spacing::Alone);
    if tokens.list[range.clone()].iter().any(|token| token.kind.is_doc()) {
        let mut open = Vec::new();
        for at in from..to {
            let (token, start, mark) =
                (tokens.list[at as usize], tokens.starts[at as usize], mark_of(tokens, at, edition));
            if token.kind.is_doc() {
                read_doc(token, tokens.text(at), start, mark, input);
                continue;
            }
            if mark.is_fragment() {
                input.push_fragment(token, start, mark, tokens.writer(at));
                continue;
            }
            if token.is_open() {
                open.push(input.len());
            }
            input.push(token, start, mark);
            if token.is_close() {
                let partner = open.pop().expect("brackets come in pairs");
                input.link(partner, input.len() - 1);
            }
        }
    } else if tokens.marks.is_empty() {
        input.list.extend_from_slice(&tokens.list[range.clone()]);
        input.starts.extend_from_slice(&tokens.starts[range]);
        input.marks.extend((from..to).map(|at| mark_of(tokens, at, edition)));
    } else {
        input.copy(tokens, range);
    }
    input.push(Token::EOF, tokens.starts[to as usize], end);
}

/// `/// text` is `#[doc = r"text"]`.
fn read_doc(token: Token, text: &str, start: u32, mark: Mark, input: &mut Stream) {
    let is_block = matches!(token.kind, Kind::OuterBlockDoc | Kind::InnerBlockDoc);
    let is_inner = matches!(token.kind, Kind::InnerLineDoc | Kind::InnerBlockDoc);
    let text = &text[3..text.len() - if is_block { 2 } else { 0 }];
    // As many as are needed so that no `"` in the text ends it.
    let (mut hashes, mut run) = (0u32, 0u32);
    for byte in text.bytes() {
        run = match byte {
            b'"' => 1,
            b'#' if run > 0 => run + 1,
            _ => 0,
        };
        hashes = hashes.max(run);
    }
    let mut push = |token, start, spacing| input.push(token, start, mark.with_spacing(spacing));
    if is_inner {
        push(Token::sign(Kind::Pound), start, Spacing::Joint);
        push(Token::sign(Kind::Bang), start, Spacing::JointHidden);
    } else {
        push(Token::sign(Kind::Pound), start, Spacing::JointHidden);
    }
    push(Token { payload: 4, ..Token::sign(Kind::OpenBracket) }, start, Spacing::JointHidden);
    push(Token::name(super::DOC), MADE, Spacing::Alone);
    push(Token::sign(Kind::Eq), start, Spacing::Alone);
    let text = Token { detail: hashes as u8, payload: text.len() as u32, ..Token::sign(Kind::DocStr) };
    push(text, start + 3, Spacing::Alone);
    push(Token { payload: 4, ..Token::sign(Kind::CloseBracket) }, start, Spacing::Alone);
}

/// What a variable stands for, in the tokens of the call.
#[derive(Clone, Copy, Debug)]
pub(super) struct Binding {
    pub from: u32,
    pub to: u32,
    /// What its group says about it.
    pub flags: u8,
    /// The part of the token at `to` that belongs to it as well, as in `Vec<$x>` with `Vec<Vec<u8>>`.
    pub half: Option<Kind>,
}

/// How far one way to take the tokens has come.
#[derive(Clone, Copy)]
struct Thread {
    step: u32,
    /// The last event of it.
    last: u32,
}

#[derive(Clone, Copy)]
enum What {
    Pass(Passed),
    Bind(u16, Binding),
}

#[derive(Clone, Copy)]
struct Event {
    before: u32,
    what: What,
}

const NONE: u32 = u32::MAX;

/// Threads share the events that they have in common.
#[derive(Default)]
pub(super) struct Threads {
    now: Vec<Thread>,
    next: Vec<Thread>,
    events: Vec<Event>,
    path: Vec<u32>,
}

impl Threads {
    fn event(&mut self, before: u32, what: What) -> u32 {
        self.events.push(Event { before, what });
        self.events.len() as u32 - 1
    }
}

/// What the variables of the rule stand for. A repetition inside of another one starts once in each round of that one, so
/// that the number of the outer round says which start it is.
#[derive(Default)]
pub(super) struct Found {
    /// For each repetition, how many rounds there were before each start of it, and at the end.
    rounds: Vec<Vec<u32>>,
    /// For each variable, what it stands for in each round of the repetition around it.
    bindings: Vec<Vec<Binding>>,
    /// The rounds of each repetition so far.
    totals: Vec<u32>,
    /// How many repetitions and variables the last rule has, and whether anything was found for them.
    sizes: (usize, usize),
    is_used: bool,
}

impl Found {
    /// Forgets everything but the first variables that the next rule shares with the last one. Most rules fail at their
    /// first token, and then there is nothing to forget.
    fn start(&mut self, repeats: usize, variables: usize, shared: usize) {
        if self.is_used {
            self.rounds[..self.sizes.0].iter_mut().for_each(Vec::clear);
            self.totals[..self.sizes.0].fill(0);
            self.bindings[shared..self.sizes.1].iter_mut().for_each(Vec::clear);
            self.is_used = shared > 0;
        }
        self.sizes = (repeats, variables);
        if self.rounds.len() < repeats {
            self.rounds.resize_with(repeats, Vec::new);
            self.totals.resize(repeats, 0);
        }
        if self.bindings.len() < variables {
            self.bindings.resize_with(variables, Vec::new);
        }
    }

    #[inline]
    fn pass(&mut self, passed: Passed) {
        self.is_used = true;
        match passed {
            Passed::Start(repeat) => self.rounds[usize::from(repeat)].push(self.totals[usize::from(repeat)]),
            Passed::Round(repeat) => self.totals[usize::from(repeat)] += 1,
        }
    }

    #[inline]
    fn bind(&mut self, variable: u16, binding: Binding) {
        self.is_used = true;
        self.bindings[usize::from(variable)].push(binding);
    }

    /// The rule fits.
    fn end(&mut self) {
        self.is_used |= self.sizes.0 > 0;
        for (rounds, &total) in self.rounds[..self.sizes.0].iter_mut().zip(&self.totals) {
            rounds.push(total);
        }
    }

    /// Which start of the next repetition of a chain belongs to these rounds, or which binding if there is none.
    #[inline]
    fn place(&self, chain: &[u16], loops: &[(u32, u32)]) -> u32 {
        chain
            .iter()
            .zip(loops)
            .fold(0, |place, (&repeat, &(round, _))| self.rounds[usize::from(repeat)][place as usize] + round)
    }

    #[inline]
    pub(super) fn binding(&self, variable: u16, chain: &[u16], loops: &[(u32, u32)]) -> Binding {
        self.bindings[usize::from(variable)][self.place(chain, loops) as usize]
    }

    /// How many rounds the repetition of a chain has that is not among the loops yet.
    pub(super) fn len(&self, chain: &[u16], loops: &[(u32, u32)]) -> u32 {
        let place = self.place(chain, loops) as usize;
        let rounds = &self.rounds[usize::from(chain[loops.len()])];
        rounds[place + 1] - rounds[place]
    }

    /// `${count($x, depth)}`, or `None` if rustc reports an error.
    pub(super) fn count(&self, chain: &[u16], loops: &[(u32, u32)], depth: u32) -> Option<u32> {
        // How deep it goes is seen at the first rounds only.
        let (mut deepest, mut place) = (0u32, 0);
        for &repeat in chain {
            deepest += 1;
            let rounds = &self.rounds[usize::from(repeat)];
            if rounds[place + 1] == rounds[place] {
                break;
            }
            place = rounds[place] as usize;
        }
        let deepest = deepest.saturating_sub(1).saturating_sub(loops.len() as u32);
        if depth > deepest || chain.len() <= loops.len() {
            return None;
        }
        let place = self.place(chain, loops) as usize;
        let levels = chain[loops.len()..].iter().take((deepest - depth) as usize + 1);
        let (from, to) = levels.fold((place, place + 1), |(from, to), &repeat| {
            let rounds = &self.rounds[usize::from(repeat)];
            (rounds[from] as usize, rounds[to] as usize)
        });
        Some((to - from) as u32)
    }
}

impl Expander {
    /// The first rule that takes the tokens.
    pub(super) fn find(&mut self, rules: &Macro, sources: Sources) -> Result<u32, Miss> {
        let first = self.input.list[0].kind;
        self.places.clear();
        self.places.push(0);
        for (number, rule) in rules.rules.iter().enumerate() {
            let mut shared = rule.shared as usize;
            if self.only_threads {
                shared = 0;
            } else if self.places.len() <= shared {
                // The step where the last rule failed is also one of this rule.
                continue;
            } else if rule.first.is_some_and(|kind| kind != first) {
                self.places.truncate(1);
                continue;
            }
            // With tokens cut in two, it starts anew. That is rare.
            if !self.cut.is_empty() {
                shared = 0;
            }
            for (at, token, start) in self.cut.drain(..).rev() {
                self.input.list[at as usize] = token;
                self.input.starts[at as usize] = start;
            }
            self.places.truncate(shared + 1);
            let shared_variables = if shared == 0 { 0 } else { rule.shared_variables as usize };
            self.found.start(usize::from(rule.repeats), rule.variables.len(), shared_variables);
            if self.fits(rules, rule, number as u32, sources)? {
                self.found.end();
                return Ok(number as u32);
            }
        }
        Err(Miss::NoRule)
    }

    /// Tries one rule, from the last of the `places` on. If it fits, `found` has what the variables stand for.
    fn fits(&mut self, rules: &Macro, rule: &Rule, number: u32, sources: Sources) -> Result<bool, Miss> {
        self.empty = (0, 0);
        let mut step = rule.left + self.places.len() as u32 - 1;
        let mut at = self.places[self.places.len() - 1];
        while step < rule.left + rule.straight && !self.only_threads {
            if !accepts(&self.input, rules, step, at, sources)? {
                return Ok(false);
            }
            at = self.take(rules, step, at, number, sources)?;
            self.places.push(at);
            step += 1;
        }
        loop {
            match rules.steps[step as usize] {
                Step::End => return Ok(self.input.list[at as usize].kind == Kind::Eof),
                _ if self.only_threads => {
                    let Some(next) = self.threads(rules, step, at, number, sources)? else { return Ok(false) };
                    (step, at) = next;
                    continue;
                }
                Step::Start { repeat, often, behind, is_whole: true } => {
                    let from = at;
                    at = self.end_of_trees(at, matches!(rules.steps[behind as usize], Step::End));
                    if from == at && often == Often::Some {
                        return Ok(false);
                    }
                    self.found.pass(Passed::Start(repeat));
                    if let Step::Variable { variable, .. } = rules.steps[step as usize + 1]
                        && from < at
                    {
                        self.found.pass(Passed::Round(repeat));
                        self.found.bind(variable, Binding { from, to: at, flags: 0, half: None });
                    }
                    step = behind;
                    continue;
                }
                Step::Token { .. } | Step::Variable { .. } => {
                    if !accepts(&self.input, rules, step, at, sources)? {
                        return Ok(false);
                    }
                }
                Step::Start { .. } | Step::Again { .. } | Step::Separator { .. } | Step::AfterSeparator { .. } => {
                    let (from, to) = rules.ways_of[step as usize];
                    let mut fitting = None;
                    let mut is_single = from < to;
                    for way in &rules.ways[from as usize..to as usize] {
                        if accepts(&self.input, rules, way.step, at, sources)? {
                            is_single &= fitting.replace(way).is_none();
                        }
                    }
                    if !is_single {
                        let Some(next) = self.threads(rules, step, at, number, sources)? else { return Ok(false) };
                        (step, at) = next;
                        continue;
                    }
                    let Some(way) = fitting else { return Ok(false) };
                    for &passed in &rules.passed[way.passed.0 as usize..way.passed.1 as usize] {
                        self.found.pass(passed);
                    }
                    step = way.step;
                }
            }
            if matches!(rules.steps[step as usize], Step::End) {
                return Ok(true);
            }
            at = self.take(rules, step, at, number, sources)?;
            step += 1;
        }
    }

    /// Takes what this step accepts, and returns the next token.
    #[inline]
    fn take(&mut self, rules: &Macro, step: u32, at: u32, number: u32, sources: Sources) -> Result<u32, Miss> {
        let Step::Variable { variable, takes } = rules.steps[step as usize] else { return Ok(at + 1) };
        let binding = self.bind(takes, at, number, sources)?;
        self.found.bind(variable, binding);
        Ok(binding.to)
    }

    /// The first token from here on that closes a bracket around it, or the end of the call if there is none.
    fn end_of_trees(&self, mut at: u32, is_last: bool) -> u32 {
        if is_last {
            return self.input.len() as u32 - 1;
        }
        loop {
            let token = self.input.list[at as usize];
            if token.is_close() || token.kind == Kind::Eof {
                return at;
            }
            at += if token.is_open() { token.payload + 1 } else { 1 };
        }
    }

    /// Goes on from this step in all ways at once until only one is left that fits. Returns its next step and token.
    fn threads(
        &mut self,
        rules: &Macro,
        step: u32,
        mut at: u32,
        number: u32,
        sources: Sources,
    ) -> Result<Option<(u32, u32)>, Miss> {
        self.threads.now.clear();
        self.threads.events.clear();
        self.threads.now.push(Thread { step, last: NONE });
        loop {
            let threads = &mut self.threads;
            threads.next.clear();
            // A thread that needs a fragment here, or is at the end.
            let mut waiting = None;
            let mut steps = 0;
            while let Some(thread) = threads.now.pop() {
                steps += 1;
                if steps > MOST_STEPS {
                    return Err(Miss::Unknown);
                }
                let Thread { step, last } = thread;
                match rules.steps[step as usize] {
                    Step::Start { repeat, often, behind, .. } => {
                        let started = threads.event(last, What::Pass(Passed::Start(repeat)));
                        if often != Often::Some {
                            threads.now.push(Thread { step: behind, last: started });
                        }
                        let last = threads.event(started, What::Pass(Passed::Round(repeat)));
                        threads.now.push(Thread { step: step + 1, last });
                    }
                    Step::Again { repeat, often, first } => {
                        threads.now.push(Thread { step: step + 1, last });
                        if often != Often::Maybe {
                            let last = threads.event(last, What::Pass(Passed::Round(repeat)));
                            threads.now.push(Thread { step: first, last });
                        }
                    }
                    Step::AfterSeparator { repeat, first } => {
                        let last = threads.event(last, What::Pass(Passed::Round(repeat)));
                        threads.now.push(Thread { step: first, last });
                    }
                    own => {
                        if matches!(own, Step::Separator { .. }) {
                            threads.now.push(Thread { step: step + 2, last });
                        }
                        if !accepts(&self.input, rules, step, at, sources)? {
                            continue;
                        }
                        if !matches!(own, Step::Variable { .. } | Step::End) {
                            threads.next.push(Thread { step: step + 1, last });
                        } else if waiting.replace(thread).is_some() {
                            return Err(Miss::Ambiguous { rule: number, token: at });
                        }
                    }
                }
            }
            let thread = match waiting {
                Some(_) if !threads.next.is_empty() => {
                    return Err(Miss::Ambiguous { rule: number, token: at });
                }
                Some(Thread { step, last }) => match rules.steps[step as usize] {
                    Step::Variable { variable, takes } => {
                        let binding = self.bind(takes, at, number, sources)?;
                        at = binding.to;
                        Thread { step: step + 1, last: self.threads.event(last, What::Bind(variable, binding)) }
                    }
                    _ => Thread { step, last },
                },
                None => {
                    std::mem::swap(&mut threads.now, &mut threads.next);
                    at += 1;
                    match threads.now[..] {
                        [] => return Ok(None),
                        [one] if !self.only_threads => one,
                        _ => continue,
                    }
                }
            };
            if self.only_threads && !matches!(rules.steps[thread.step as usize], Step::End) {
                self.threads.now.push(thread);
                continue;
            }
            self.follow(thread.last);
            return Ok(Some((thread.step, at)));
        }
    }

    /// Writes down what the thread with this last event has found.
    fn follow(&mut self, mut last: u32) {
        let Threads { events, path, .. } = &mut self.threads;
        path.clear();
        while last != NONE {
            path.push(last);
            last = events[last as usize].before;
        }
        for &event in path.iter().rev() {
            match events[event as usize].what {
                What::Pass(passed) => self.found.pass(passed),
                What::Bind(variable, binding) => self.found.bind(variable, binding),
            }
        }
    }

    /// Takes what a variable stands for, which starts at this token.
    fn bind(&mut self, takes: Takes, at: u32, rule: u32, sources: Sources) -> Result<Binding, Miss> {
        let token = self.input.list[at as usize];
        let Takes::Fragment(fragment) = takes else {
            let to = if token.is_open() && takes == Takes::Tree { at + token.payload + 1 } else { at + 1 };
            return Ok(Binding { from: at, to, flags: 0, half: None });
        };
        let view = self.input.view(0..self.input.len(), sources);
        let end = parse::part(view, at, fragment, &mut self.tree).map_err(|stop| match stop.why {
            Why::Token => Miss::Fragment { rule, token: at },
            Why::Unknown | Why::Depth => Miss::Unknown,
        })?;
        if fragment == Fragment::Stmt && token.kind == Kind::Pound && self.is_doubled(at, end.at) {
            return Err(Miss::Unknown);
        }
        if end.at == at && end.rest.is_none() {
            // Only a visibility can take nothing.
            let count = if self.empty.0 == at { self.empty.1 + 1 } else { 1 };
            self.empty = (at, count);
            if count > MOST_STEPS {
                return Err(Miss::Endless { rule, token: at });
            }
        }
        self.gates.extend(self.tree.gates.iter().map(|&(gate, token)| (gate, self.input.starts[token as usize])));
        let mut binding = Binding { from: at, to: end.at, flags: end.flags, half: None };
        if let Some(rest) = end.rest {
            // What is left of the token is the next one from here on.
            let place = end.at as usize;
            let (token, start) = (self.input.list[place], self.input.starts[place]);
            let (half, len) = half_of(token.kind, rest).ok_or(Miss::Unknown)?;
            self.cut.push((end.at, token, start));
            self.input.list[place] = Token { kind: rest, short: token.short - len, ..token };
            self.input.starts[place] = start + u32::from(len);
            binding.half = Some(half);
        }
        Ok(binding)
    }
}

impl Expander {
    /// Whether rustc may put in the attributes of this statement twice. It does that for `#[allow(unused)] { 1 }`, because
    /// it keeps the attributes with the expression and also with its tokens. It does not if one of them is not built in.
    fn is_doubled(&self, from: u32, to: u32) -> bool {
        let [whole, first, ..] = &self.tree.nodes[..] else { return false };
        let is_expr = !whole.kind.is_item() && whole.kind != NodeKind::LetStatement;
        let has_attributes = matches!(first.kind, NodeKind::Attr | NodeKind::Doc);
        is_expr && has_attributes && self.group_in(from, to, Fragment::Stmt, 0).is_none()
    }
}

/// What a fragment took of a token if this is left, and how long that is.
fn half_of(whole: Kind, rest: Kind) -> Option<(Kind, u16)> {
    Some(match (whole, rest) {
        (Kind::Shr, Kind::Gt) | (Kind::ShrEq, Kind::Ge) | (Kind::Ge, Kind::Eq) => (Kind::Gt, 1),
        (Kind::ShrEq, Kind::Eq) => (Kind::Shr, 2),
        (Kind::PlusEq, Kind::Eq) => (Kind::Plus, 1),
        _ => return None,
    })
}

fn end_of(tokens: &Stream, at: u32) -> usize {
    (tokens.starts[at as usize] + tokens.list[at as usize].len()) as usize
}

/// Whether a step can take this token, or start with it. It has to be a step that needs one.
#[inline]
fn accepts(input: &Stream, rules: &Macro, step: u32, at: u32, sources: Sources) -> Result<bool, Miss> {
    let token = input.list[at as usize];
    match rules.steps[step as usize] {
        Step::Token { token: own, text } | Step::Separator { token: own, text } => {
            let own_text = || &rules.texts[text as usize..][..own.len() as usize];
            let their_text = || sources.text(input.starts[at as usize] as usize..end_of(input, at));
            is_same(own, own_text, token, their_text)
        }
        Step::Variable { takes, .. } => Ok(may_begin(takes, token, input.marks[at as usize])),
        Step::End => Ok(token.kind == Kind::Eof),
        Step::Start { .. } | Step::Again { .. } | Step::AfterSeparator { .. } => {
            debug_assert!(false, "this step needs no token");
            Ok(false)
        }
    }
}

/// Whether a token of a call is the one that the macro wants. Hygiene does not matter, and that a name came as `$x` neither.
#[inline]
fn is_same<'t>(
    own: Token,
    own_text: impl FnOnce() -> &'t str,
    token: Token,
    text: impl FnOnce() -> &'t str,
) -> Result<bool, Miss> {
    if own.kind != token.kind {
        // Documentation reads like a raw string.
        let is_doc = |one: Token, other: Token| one.kind == Kind::RawStr && other.kind == Kind::DocStr;
        if (is_doc(own, token) || is_doc(token, own)) && own.hashes() == token.hashes() && own.short == token.short {
            let content = |text: &'t str, token: Token| {
                let around = usize::from(token.hashes()) + 1;
                if token.kind == Kind::DocStr { text } else { &text[around + 1..text.len() - around] }
            };
            return Ok(content(own_text(), own) == content(text(), token));
        }
        return Ok(false);
    }
    if own.has_name() {
        const UNICODE: u8 = Word::Unicode as u8;
        if own.detail == UNICODE || token.detail == UNICODE {
            // Two spellings can be one name.
            return if own_text() == text() { Ok(true) } else { Err(Miss::Unknown) };
        }
        let is_known = own.detail != Word::None as u8;
        return Ok(own.detail == token.detail && (is_known || own.payload == token.payload && own_text() == text()));
    }
    if own.kind.is_literal() {
        return Ok(own.payload == token.payload && own.detail == token.detail && own_text() == text());
    }
    // Groups are never the same.
    Ok(own.kind != Kind::OpenGroup && own.kind != Kind::CloseGroup)
}

/// Whether a `$x` can start with this token. rustc promises to keep that as it is in each edition.
fn may_begin(takes: Takes, token: Token, mark: Mark) -> bool {
    let fragment = match takes {
        Takes::Tree => return !token.is_close() && token.kind != Kind::Eof,
        Takes::Ident => {
            return matches!(token.kind, Kind::Ident | Kind::RawIdent) && !token.is(Word::Underscore);
        }
        Takes::Lifetime => return matches!(token.kind, Kind::Lifetime | Kind::RawLifetime),
        Takes::Fragment(fragment) => fragment,
    };
    let is_name = matches!(token.kind, Kind::Ident | Kind::RawIdent);
    let is_lifetime_from_fragment = || matches!(token.kind, Kind::Lifetime | Kind::RawLifetime) && mark.is_fragment();
    match fragment {
        Fragment::Item | Fragment::Stmt => !token.is_close() && token.kind != Kind::Eof,
        Fragment::Block => {
            token.kind == Kind::OpenBrace
                || token.opens(|fragment| {
                    fragment.is_expr() || matches!(fragment, Fragment::Block | Fragment::Stmt | Fragment::Literal)
                })
                || is_lifetime_from_fragment()
        }
        Fragment::Expr2021 | Fragment::ExprInferred => {
            begins_expr(token, mark.edition()) && !token.is(Word::Let) && !token.is(Word::Const)
        }
        Fragment::Expr => (begins_expr(token, mark.edition()) || token.is(Word::Underscore)) && !token.is(Word::Let),
        Fragment::Ty => begins_type(token, mark.edition()),
        Fragment::Literal => {
            token.kind.is_literal()
                || token.kind == Kind::Minus
                || token.is(Word::True)
                || token.is(Word::False)
                || token.opens(|fragment| {
                    fragment == Fragment::Literal || fragment.is_expr() && token.detail & IS_LITERAL != 0
                })
        }
        Fragment::Vis => {
            is_name || matches!(token.kind, Kind::Comma | Kind::OpenGroup) || begins_type(token, mark.edition())
        }
        Fragment::Path | Fragment::Meta => {
            is_name
                || token.kind == Kind::PathSep
                || token.opens(|fragment| {
                    !matches!(fragment, Fragment::Item | Fragment::Block | Fragment::Vis | Fragment::Guard)
                })
        }
        Fragment::PatParam | Fragment::PatInferred | Fragment::Pat => {
            is_name
                || token.kind.is_literal()
                || matches!(
                    token.kind,
                    Kind::OpenParen
                        | Kind::OpenBracket
                        | Kind::And
                        | Kind::Minus
                        | Kind::AndAnd
                        | Kind::DotDot
                        | Kind::DotDotDot
                        | Kind::PathSep
                        | Kind::Lt
                        | Kind::Shl
                )
                || token.kind == Kind::Or && fragment == Fragment::Pat
                || token.opens(|fragment| {
                    fragment.is_expr()
                        || fragment.is_pat()
                        || matches!(fragment, Fragment::Literal | Fragment::Meta | Fragment::Path | Fragment::Ty)
                })
        }
        Fragment::Guard => token.is(Word::If) || token.opens(|fragment| fragment == Fragment::Guard),
    }
}
