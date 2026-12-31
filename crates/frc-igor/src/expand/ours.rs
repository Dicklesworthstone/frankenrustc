//! The same definitions and calls for Scalpel, and whether it makes the same of them.
//!
//! rustc has tokens and no text, because many of them come from other macros. So each list of tokens is written down with
//! spaces in between and read by Scalpel's lexer. What text cannot say is added afterwards: spacing, hygiene, `$crate`, and
//! the groups around what stood for `$x`.

use std::sync::Arc;
use std::time::{Duration, Instant};

use frc_scalpel::hygiene::{Context, Expansion, ExpansionData, Hygiene, Transparency as OurTransparency};
use frc_scalpel::lex::{Edition as OurEdition, lex};
use frc_scalpel::macros::{Call, Definition, Expander, Macro, Miss, Output, define};
use frc_scalpel::parse::{Slot, Why};
use frc_scalpel::text::Text;
use frc_scalpel::token::{
    Fragment, Kind, MADE, Mark, Source, Sources, Spacing as OurSpacing, Stream, Texts, Token as OurToken, Tokens, View,
    Word,
};
use rustc_ast::MacroDef;
use rustc_ast::token::{Delimiter, InvisibleOrigin, LitKind, MetaVarKind, NtExprKind, NtPatKind, Token, TokenKind};
use rustc_ast::tokenstream::{Spacing, TokenStream, TokenTree};
use rustc_ast_pretty::pprust;
use rustc_data_structures::fx::FxHashMap;
use rustc_span::edition::Edition;
use rustc_span::hygiene::Transparency;
use rustc_span::{ExpnId, Span, SyntaxContext, kw};

use super::trees::{self, Trees};

/// What Scalpel knows of the crate.
pub struct Ours {
    hygiene: Hygiene,
    output: Output,
    expander: Expander,
    contexts: FxHashMap<SyntaxContext, Context>,
    expansions: FxHashMap<ExpnId, Expansion>,
    /// How often each call and each definition is measured. The shortest time counts, for both sides.
    pub tries: u32,
    wrong: Option<Wrong>,
}

/// Tokens of rustc as Scalpel reads them.
pub struct Written {
    /// The number of the first byte.
    pub base: u32,
    pub text: Arc<Text>,
    pub tokens: Stream,
    /// The tokens of the text, so without the brackets of groups.
    pub plain: Tokens,
    /// For each token of the stream, the first byte of it in rustc.
    places: Vec<u32>,
}

/// A macro, or why Scalpel does not take it.
pub struct OurMacro {
    written: Written,
    rules: Macro,
}

impl OurMacro {
    pub fn has_gates(&self) -> bool {
        !self.rules.gates.is_empty()
    }
}

/// What Scalpel is told wrongly, to see that the comparison notices it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Wrong {
    /// All macros are of edition 2015.
    Edition,
    /// What a macro made is parsed as if nobody could see what stood for `$x`.
    Groups,
    /// The names of all macros mean what they mean at the call.
    Hygiene,
    /// The first name in each call is another one.
    Name,
    /// No token of a call joins the next one.
    Spacing,
}

/// How a call compares.
pub enum Verdict {
    /// The same tokens, or the same error. So many tokens stand at another place.
    Same {
        moved: u32,
        /// What both parsers make of the tokens, if there are any.
        trees: Option<Trees>,
    },
    /// Scalpel leaves this call to rustc.
    Left(String),
    Different {
        class: &'static str,
        what: String,
    },
}

pub fn edition(edition: Edition) -> OurEdition {
    match edition {
        Edition::Edition2015 => OurEdition::E2015,
        Edition::Edition2018 => OurEdition::E2018,
        Edition::Edition2021 => OurEdition::E2021,
        _ => OurEdition::E2024,
    }
}

fn transparency(transparency: Transparency) -> OurTransparency {
    match transparency {
        Transparency::Transparent => OurTransparency::Transparent,
        Transparency::SemiOpaque => OurTransparency::SemiOpaque,
        Transparency::Opaque => OurTransparency::Opaque,
    }
}

fn fragment(kind: &MetaVarKind) -> Option<(Fragment, [bool; 3])> {
    let mut flags = [false; 3];
    let fragment = match *kind {
        MetaVarKind::Item => Fragment::Item,
        MetaVarKind::Block => Fragment::Block,
        MetaVarKind::Stmt => Fragment::Stmt,
        MetaVarKind::Pat(NtPatKind::PatParam { inferred: false }) => Fragment::PatParam,
        MetaVarKind::Pat(NtPatKind::PatParam { inferred: true }) => Fragment::PatInferred,
        MetaVarKind::Pat(NtPatKind::PatWithOr) => Fragment::Pat,
        MetaVarKind::Expr { kind, can_begin_literal_maybe_minus, can_begin_string_literal } => {
            flags = [can_begin_literal_maybe_minus, can_begin_string_literal, false];
            match kind {
                NtExprKind::Expr => Fragment::Expr,
                NtExprKind::Expr2021 { inferred: false } => Fragment::Expr2021,
                NtExprKind::Expr2021 { inferred: true } => Fragment::ExprInferred,
            }
        }
        MetaVarKind::Ty { is_path } => {
            flags = [false, false, is_path];
            Fragment::Ty
        }
        MetaVarKind::Literal => Fragment::Literal,
        MetaVarKind::Meta { .. } => Fragment::Meta,
        MetaVarKind::Path => Fragment::Path,
        MetaVarKind::Vis => Fragment::Vis,
        MetaVarKind::Guard => Fragment::Guard,
        MetaVarKind::Ident | MetaVarKind::Lifetime | MetaVarKind::TT => return None,
    };
    Some((fragment, flags))
}

/// A token before it is known what the lexer says about it.
struct Item {
    /// Where it starts in the text.
    start: u32,
    /// Where it starts in rustc.
    place: u32,
    mark: Mark,
    kind: ItemKind,
}

enum ItemKind {
    Written,
    DollarCrate,
    Group(OurToken),
}

struct Writer<'o> {
    contexts: &'o mut dyn FnMut(SyntaxContext) -> Context,
    text: String,
    items: Vec<Item>,
    /// That of what a person wrote.
    edition: OurEdition,
    wrong: Option<Wrong>,
}

impl Writer<'_> {
    fn add(&mut self, text: &str, span: Span, spacing: Spacing, kind: ItemKind) {
        let spacing = match spacing {
            _ if self.wrong == Some(Wrong::Spacing) => OurSpacing::Alone,
            Spacing::Alone => OurSpacing::Alone,
            Spacing::Joint => OurSpacing::Joint,
            Spacing::JointHidden => OurSpacing::JointHidden,
        };
        let context = (self.contexts)(span.ctxt());
        let edition = if context == Context::ROOT { self.edition } else { edition(span.edition()) };
        let mark = Mark::new(context, edition, spacing);
        self.items.push(Item { start: self.text.len() as u32, place: span.lo().0, mark, kind });
        self.text += text;
        self.text.push(if text.starts_with("//") { '\n' } else { ' ' });
    }

    fn token(&mut self, token: &Token, spacing: Spacing) -> Result<(), &'static str> {
        let (kind, span) = match token.kind {
            TokenKind::NtIdent(name, kind) => (TokenKind::Ident(name.name, kind), name.span),
            TokenKind::NtLifetime(name, kind) => (TokenKind::Lifetime(name.name, kind), name.span),
            TokenKind::Literal(literal) if matches!(literal.kind, LitKind::Err(_)) => return Err("a wrong literal"),
            kind => (kind, token.span),
        };
        if matches!(kind, TokenKind::Ident(name, _) if name == kw::DollarCrate) {
            self.add("crate", span, spacing, ItemKind::DollarCrate);
        } else if self.wrong == Some(Wrong::Name) && matches!(kind, TokenKind::Ident(..)) {
            self.wrong = None;
            self.add("another_one", span, spacing, ItemKind::Written);
        } else {
            self.add(&pprust::token_to_string(&Token::new(kind, span)), span, spacing, ItemKind::Written);
        }
        if matches!(token.kind, TokenKind::NtIdent(..) | TokenKind::NtLifetime(..)) {
            let item = self.items.last_mut().expect("it was added");
            item.mark = item.mark.as_fragment();
        }
        Ok(())
    }

    fn all(&mut self, tokens: &TokenStream) -> Result<(), &'static str> {
        for tree in tokens.iter() {
            let (place, spacing, delimiter, inner) = match tree {
                TokenTree::Token(token, spacing) => {
                    self.token(token, *spacing)?;
                    continue;
                }
                TokenTree::Delimited(place, spacing, delimiter, inner) => (place, spacing, delimiter, inner),
            };
            let [open, close] = match delimiter {
                Delimiter::Parenthesis => ["(", ")"].map(|text| (text, ItemKind::Written)),
                Delimiter::Bracket => ["[", "]"].map(|text| (text, ItemKind::Written)),
                Delimiter::Brace => ["{", "}"].map(|text| (text, ItemKind::Written)),
                Delimiter::Invisible(InvisibleOrigin::MetaVar(kind)) => {
                    let (fragment, flags) = fragment(kind).ok_or("a group that should not be there")?;
                    [Kind::OpenGroup, Kind::CloseGroup]
                        .map(|kind| ("", ItemKind::Group(OurToken::group(kind, fragment, flags))))
                }
                // No parser sees them, and neither do the rules of a macro.
                Delimiter::Invisible(InvisibleOrigin::ProcMacro) => {
                    self.all(inner)?;
                    continue;
                }
            };
            self.add(open.0, place.open, spacing.open, open.1);
            self.all(inner)?;
            self.add(close.0, place.close, spacing.close, close.1);
        }
        Ok(())
    }

    fn finish(self, base: impl FnOnce(&Arc<Text>) -> u32) -> Result<Written, &'static str> {
        let text = Arc::new(Text::from_str(&self.text));
        let read = lex(&text, OurEdition::E2024);
        if !read.faults.is_empty() {
            return Err("tokens that cannot be written down");
        }
        let base = base(&text);
        let (mut tokens, mut places, mut open) = (Stream::default(), Vec::new(), Vec::new());
        let mut next = 0;
        for Item { start, place, mark, kind } in self.items {
            let token = match kind {
                ItemKind::Group(token) => token,
                ItemKind::Written | ItemKind::DollarCrate => {
                    if read.starts[next] != start {
                        return Err("tokens that are read otherwise");
                    }
                    next += 1;
                    let token = read.list[next - 1];
                    if matches!(kind, ItemKind::DollarCrate) { token.dollar_crate() } else { token }
                }
            };
            if token.kind.is_open() || token.kind == Kind::OpenGroup {
                open.push(tokens.len());
            }
            tokens.push(token, base + start, mark);
            places.push(place);
            if token.kind.is_close() || token.kind == Kind::CloseGroup {
                tokens.link(open.pop().expect("brackets come in pairs"), tokens.len() - 1);
            }
        }
        if read.list[next].kind != Kind::Eof {
            return Err("tokens that are read otherwise");
        }
        let end = Mark::new(Context::ROOT, OurEdition::E2024, OurSpacing::Alone);
        tokens.push(read.list[next], base + read.starts[next], end);
        places.push(0);
        Ok(Written { base, text, tokens, plain: read, places })
    }
}

/// Writes tokens down for Scalpel. `edition` is that of what a person wrote, and `base` says where the text starts.
pub fn write(
    tokens: &TokenStream,
    edition: OurEdition,
    contexts: &mut dyn FnMut(SyntaxContext) -> Context,
    base: impl FnOnce(&Arc<Text>) -> u32,
) -> Result<Written, &'static str> {
    let mut writer = Writer { contexts, text: String::new(), items: Vec::new(), edition, wrong: None };
    writer.all(tokens)?;
    writer.finish(base)
}

pub fn tries() -> u32 {
    let tries = std::env::var("FRC_IGOR_TRIES");
    tries.map_or(3, |tries| tries.parse().expect("FRC_IGOR_TRIES is a number of tries")).max(1)
}

impl Ours {
    pub fn new(crate_edition: Edition) -> Ours {
        Ours {
            hygiene: Hygiene::new(edition(crate_edition)),
            output: Output::default(),
            expander: Expander::default(),
            contexts: FxHashMap::default(),
            expansions: FxHashMap::default(),
            tries: tries(),
            wrong: std::env::var("FRC_IGOR_WRONG_MACROS").ok().map(|wrong| {
                let known = match wrong.as_str() {
                    "edition" => Some(Wrong::Edition),
                    "groups" => Some(Wrong::Groups),
                    "hygiene" => Some(Wrong::Hygiene),
                    "name" => Some(Wrong::Name),
                    "spacing" => Some(Wrong::Spacing),
                    _ => None,
                };
                known.expect("FRC_IGOR_WRONG_MACROS is edition, groups, hygiene, name or spacing")
            }),
        }
    }

    /// The context with the same calls in it.
    fn context(&mut self, context: SyntaxContext) -> Context {
        if context.is_root() {
            return Context::ROOT;
        }
        if let Some(&known) = self.contexts.get(&context) {
            return known;
        }
        let mut ours = Context::ROOT;
        for (expansion, how) in context.marks() {
            let expansion = self.expansion(expansion);
            ours = self.hygiene.add(ours, expansion, transparency(how));
        }
        self.contexts.insert(context, ours);
        ours
    }

    fn expansion(&mut self, id: ExpnId) -> Expansion {
        if let Some(&known) = self.expansions.get(&id) {
            return known;
        }
        let data = id.expn_data();
        let call = self.context(data.call_site.ctxt());
        let ours = self.hygiene.add_expansion(ExpansionData { call, edition: edition(data.edition) });
        self.expansions.insert(id, ours);
        ours
    }

    fn write(
        &mut self,
        tokens: &TokenStream,
        base: u32,
        edition: OurEdition,
        wrong: Option<Wrong>,
    ) -> Result<Written, &'static str> {
        let contexts = &mut |context| self.context(context);
        let mut writer = Writer { contexts, text: String::new(), items: Vec::new(), edition, wrong };
        writer.all(tokens)?;
        writer.finish(|_| base)
    }

    /// Reads a definition, and says how long that took. The error is `None` if Scalpel finds something wrong with it, and
    /// else why it leaves the macro to rustc.
    pub fn define(
        &mut self,
        definition: &MacroDef,
        macro_edition: Edition,
        how: Transparency,
    ) -> Result<(OurMacro, Duration), Option<&'static str>> {
        let written = self.write(&definition.body.tokens, 0, edition(macro_edition), None).map_err(Some)?;
        let is_wrong = |wrong| self.wrong == Some(wrong);
        let macro_edition = if is_wrong(Wrong::Edition) { OurEdition::E2015 } else { edition(macro_edition) };
        let how = if is_wrong(Wrong::Hygiene) { Transparency::Transparent } else { how };
        let sources = Sources { texts: Texts::One(0, &written.text), made: "" };
        let len = written.tokens.len();
        let read = || {
            let start = Instant::now();
            let rules = define(
                Definition {
                    tokens: written.tokens.view(0..len, sources),
                    from: 0,
                    to: len as u32 - 1,
                    edition: macro_edition,
                    is_macro_rules: definition.macro_rules,
                    transparency: transparency(how),
                },
                &self.hygiene,
            );
            (rules, start.elapsed())
        };
        let (rules, first) = read();
        let spent = (1..self.tries).fold(first, |spent, _| spent.min(read().1));
        match rules {
            Ok(rules) => Ok((OurMacro { written, rules }, spent)),
            Err(stop) if stop.why == Why::Token => Err(None),
            Err(_) => Err(Some("syntax that Scalpel does not know")),
        }
    }

    /// Makes the call as well and compares. `made` is the rule and the tokens of rustc, or `None` if it reported an error.
    /// `has_errors` is set if it reported some and went on all the same. `slot` is where the call stands.
    pub fn call(
        &mut self,
        ours: &OurMacro,
        call: ExpnId,
        input: &TokenStream,
        made: Option<(u32, &TokenStream)>,
        has_errors: bool,
        slot: Slot,
    ) -> (Verdict, Duration) {
        let crate_edition = self.hygiene.edition(Context::ROOT);
        let base = ours.written.text.len() as u32 + 1;
        let input = match self.write(input, base, crate_edition, self.wrong) {
            Ok(input) => input,
            Err(why) => return (different("cannot be compared", why.into()), Duration::ZERO),
        };
        let theirs = match made.map(|(rule, tokens)| (rule, self.write(tokens, 0, crate_edition, None))) {
            Some((rule, Ok(tokens))) => Some((rule, tokens)),
            Some((_, Err(why))) => return (different("cannot be compared", why.into()), Duration::ZERO),
            None => None,
        };
        let texts: [Source; 2] = [(0, ours.written.text.clone()), (base, input.text.clone())];
        let from = self.expansion(call);
        let data = ExpansionData { call: self.context(call.expn_data().call_site.ctxt()), edition: ours.rules.edition };
        let before = (self.output.tokens.len(), self.output.text.len());
        let len = input.tokens.len();
        let mut spent = Duration::MAX;
        for _ in 1..self.tries {
            // A new call each time, because the first names of a call cost most.
            let expansion = self.hygiene.add_expansion(data);
            spent = spent.min(self.make(ours, &input, len, expansion, &texts).1);
            self.output.tokens.truncate(before.0);
            self.output.text.truncate(before.1);
        }
        let (result, last) = self.make(ours, &input, len, from, &texts);
        let spent = spent.min(last);
        let mut their_tokens = None;
        let verdict = match (result, theirs) {
            (Err(Miss::Unknown), _) => Verdict::Left(shown(&input)),
            (Err(_), None) => Verdict::Same { moved: 0, trees: None },
            (Err(_), Some(_)) if has_errors => Verdict::Same { moved: 0, trees: None },
            (Err(miss), Some(_)) => different("only Scalpel refuses", format!("{miss:?}\t{}", shown(&input))),
            (Ok(made), None) => different("only rustc refuses", format!("rule {}\t{}", made.rule, shown(&input))),
            (Ok(made), Some((rule, _))) if made.rule != rule => {
                different("another rule", format!("{} and not {rule}", made.rule))
            }
            (Ok(made), Some((_, theirs))) => {
                let made = self.output.view(made.tokens, Texts::All(&texts));
                let verdict = compare(made, &theirs, &[(0, &ours.written), (base, &input)]);
                their_tokens = Some(theirs);
                verdict
            }
        };
        self.output.tokens.truncate(before.0);
        self.output.text.truncate(before.1);
        let verdict = match (verdict, made, their_tokens) {
            (Verdict::Same { moved, .. }, Some((_, made)), Some(written)) => {
                let has_groups = self.wrong != Some(Wrong::Groups);
                Verdict::Same { moved, trees: Some(trees::compare(made, &written, has_groups, slot, self.tries)) }
            }
            (verdict, ..) => verdict,
        };
        (verdict, spent)
    }

    fn make(
        &mut self,
        ours: &OurMacro,
        input: &Written,
        len: usize,
        expansion: Expansion,
        texts: &[Source],
    ) -> (Result<frc_scalpel::macros::Made, Miss>, Duration) {
        let texts = Texts::All(texts);
        let tokens = input.tokens.view(0..len, Sources { texts, made: "" });
        let call = Call { tokens, from: 0, to: len as u32 - 1, edition: OurEdition::E2024 };
        let start = Instant::now();
        self.expander.read(call);
        let made = self.expander.expand(&ours.rules, texts, expansion, &mut self.hygiene, &mut self.output);
        (made, start.elapsed())
    }
}

/// A call for a person to read, with `<Expr …>` around what stands for `$x`.
fn shown(call: &Written) -> String {
    let texts = Texts::One(call.base, &call.text);
    let view = call.tokens.view(0..call.tokens.len(), Sources { texts, made: "" });
    let words = view.list.iter().zip(0..).map(|(token, at)| match (token.kind, token.fragment()) {
        (Kind::OpenGroup, Some(fragment)) => format!("<{fragment:?}"),
        (Kind::CloseGroup, _) => ">".into(),
        _ if token.word() == Word::DollarCrate => "$crate".into(),
        _ => view.text(at).to_owned(),
    });
    words.collect::<Vec<_>>().join(" ")
}

fn different(class: &'static str, what: String) -> Verdict {
    Verdict::Different { class, what }
}

/// What one token says, with documentation as the string that it becomes.
fn said<'t>(tokens: View<'t>, at: u32) -> (Kind, u8, &'t str) {
    let token = tokens.list[at as usize];
    let text = tokens.text(at);
    match token.kind {
        Kind::DocStr => (Kind::DocStr, token.hashes(), text),
        Kind::RawStr if token.suffix() == 0 => {
            let around = usize::from(token.hashes()) + 1;
            (Kind::DocStr, token.hashes(), &text[around + 1..text.len() - around])
        }
        kind if kind.is_sign() || kind.is_open() || kind.is_close() => (kind, 0, ""),
        kind => (kind, 0, text),
    }
}

fn compare(ours: View, theirs: &Written, sources: &[(u32, &Written)]) -> Verdict {
    let texts = Texts::One(0, &theirs.text);
    let their_view = theirs.tokens.view(0..theirs.tokens.len(), Sources { texts, made: "" });
    let around = |at: usize| {
        let some = |view: View| {
            let range = at.saturating_sub(4)..(at + 4).min(view.list.len());
            range.map(|at| format!("{:?} {}", view.list[at].kind, view.text(at as u32))).collect::<Vec<_>>().join(" | ")
        };
        format!("ours: {}\ttheirs: {}", some(ours), some(their_view))
    };
    let mut moved = 0;
    for at in 0..ours.list.len().min(their_view.list.len()) {
        let (one, other) = (ours.list[at], their_view.list[at]);
        let is_close = one.kind.is_close() || one.kind == Kind::CloseGroup;
        // Partners are compared at the end of a group, so that a difference in it is found first.
        let is_same = said(ours, at as u32) == said(their_view, at as u32)
            && one.word() == other.word()
            && one.is_group_like(other)
            && (!is_close || ours.partner(at as u32) == their_view.partner(at as u32));
        if !is_same {
            return different("another token", format!("{at}\t{}", around(at)));
        }
        if one.kind == Kind::Eof {
            break;
        }
        let (mark, their_mark) = (ours.marks[at], their_view.marks[at]);
        if mark != their_mark {
            let class = if mark.context() != their_mark.context() {
                "another context"
            } else if mark.spacing() != their_mark.spacing() {
                "another spacing"
            } else if mark.edition() != their_mark.edition() {
                "another edition"
            } else {
                "only one is from a fragment"
            };
            return different(class, format!("{at}\t{mark:?} and not {their_mark:?}\t{}", around(at)));
        }
        let start = ours.starts[at];
        if start < MADE {
            let (base, source) = sources[usize::from(start >= sources[1].0)];
            debug_assert!(base <= start);
            let place = source.tokens.starts.binary_search(&start).map(|token| source.places[token]);
            moved += u32::from(place != Ok(theirs.places[at]));
        }
    }
    if ours.list.len() == their_view.list.len() {
        Verdict::Same { moved, trees: None }
    } else {
        different("another length", format!("{} and not {}", ours.list.len(), their_view.list.len()))
    }
}
