//! What a macro made is read as rustc reads it.
//!
//! Parts of random programs are put into groups, as if a macro had them from a `$x`, and the program or a part of it is
//! read as what a call at some place has made. rustc does that with the same function as for its own macros. Some tokens
//! are changed as well, and some parts are read for a place where they do not belong.

use std::collections::BTreeMap;
use std::mem::discriminant;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;

use frc_scalpel::hygiene::Context;
use frc_scalpel::lex::{self, Edition};
use frc_scalpel::parse::{self, Slot, Why};
use frc_scalpel::text::Text;
use frc_scalpel::token::{
    Fragment, Kind, Mark, Sources, Spacing as OurSpacing, Stream, Texts, Token as OurToken, Tokens, Word,
};
use frc_scalpel::tree::Node;
use rustc_ast::token::{Delimiter, InvisibleOrigin, MetaVarKind, NtExprKind, NtPatKind, Token, TokenKind};
use rustc_ast::tokenstream::{DelimSpacing, DelimSpan, Spacing, TokenStream, TokenTree};
use rustc_ast::visit::{self, AssocCtxt, Visitor};
use rustc_ast::{AttrStyle, HasAttrs, ast};
use rustc_errors::Diag;
use rustc_parse::lexer::StripTokens;
use rustc_span::fatal_error::catch_fatal_errors;
use rustc_span::{DUMMY_SP, FileName, Ident, Span};

use super::files::{EDITIONS, accepts, for_each, session, with_rustc};
use super::theirs::{self, SLOTS};
use super::{Difference, SAME, first_difference, place, random, without_panic};

/// rustc cannot be asked, because a group has no content that fits, or because it panics.
const LOST: &str = "not comparable";

/// What a group says about its content, in both.
#[derive(Clone, Copy)]
struct Group {
    theirs: MetaVarKind,
    ours: Fragment,
    /// See [`OurToken::group`].
    flags: [bool; 3],
}

/// Tokens of a program that a macro could have got as one `$x`, or made for a call at some place.
struct Part {
    tokens: Range<u32>,
    group: Option<Group>,
    slot: Option<Slot>,
}

/// Collects the parts of a program.
struct Parts<'t> {
    tokens: &'t Tokens,
    all: Vec<Part>,
}

impl Parts<'_> {
    /// The tokens of a span, if it does not start or end within one, as the first `>` of `>>` does.
    fn range(&self, span: Span) -> Option<Range<u32>> {
        let start = self.tokens.starts.binary_search(&span.lo().0).ok()? as u32;
        let end = self.tokens.starts.partition_point(|&start| start < span.hi().0) as u32;
        (start < end && self.tokens.place(end - 1).end == span.hi().0 as usize).then_some(start..end)
    }

    fn add(&mut self, span: Span, group: Option<Group>, slot: Option<Slot>) {
        if let Some(tokens) = self.range(span) {
            self.all.push(Part { tokens, group, slot });
        }
    }

    fn group(&mut self, span: Span, theirs: MetaVarKind, ours: Fragment) {
        self.add(span, Some(Group { theirs, ours, flags: [false; 3] }), None);
    }
}

/// From the first attribute before it on.
fn with_attributes(span: Span, attributes: &[ast::Attribute]) -> Span {
    let first = attributes.iter().find(|attribute| attribute.style == AttrStyle::Outer);
    first.map_or(span, |attribute| span.with_lo(attribute.span.lo().min(span.lo())))
}

impl<'a> Visitor<'a> for Parts<'_> {
    fn visit_expr(&mut self, expr: &'a ast::Expr) {
        // `let` is no expression for a macro.
        if !matches!(expr.kind, ast::ExprKind::Let(..)) {
            let span = with_attributes(expr.span, &expr.attrs);
            let is_literal = |expr: &ast::Expr| matches!(expr.kind, ast::ExprKind::Lit(_));
            let is_negative = matches!(&expr.kind, ast::ExprKind::Unary(ast::UnOp::Neg, inner) if is_literal(inner));
            let flags = [is_literal(expr) || is_negative, is_literal(expr), false];
            for (kind, ours) in [
                (NtExprKind::Expr, Fragment::Expr),
                (NtExprKind::Expr2021 { inferred: false }, Fragment::Expr2021),
                (NtExprKind::Expr2021 { inferred: true }, Fragment::ExprInferred),
            ] {
                let theirs = MetaVarKind::Expr {
                    kind,
                    can_begin_literal_maybe_minus: flags[0],
                    can_begin_string_literal: flags[1],
                };
                self.add(span, Some(Group { theirs, ours, flags }), None);
            }
            if flags[0] && expr.attrs.is_empty() {
                self.group(span, MetaVarKind::Literal, Fragment::Literal);
            }
            self.add(span, None, Some(Slot::Expr));
            self.add(span, None, Some(Slot::MaybeExpr));
        }
        visit::walk_expr(self, expr);
    }

    fn visit_arm(&mut self, arm: &'a ast::Arm) {
        if let Some(guard) = &arm.guard
            && let Some(tokens) = self.range(guard.cond.span)
            && tokens.start > 0
            && self.tokens.list[tokens.start as usize - 1].is(Word::If)
        {
            let group = Group { theirs: MetaVarKind::Guard, ours: Fragment::Guard, flags: [false; 3] };
            self.all.push(Part { tokens: tokens.start - 1..tokens.end, group: Some(group), slot: None });
        }
        visit::walk_arm(self, arm);
    }

    fn visit_ty(&mut self, ty: &'a ast::Ty) {
        let is_path = matches!(ty.kind, ast::TyKind::Path(None, _));
        let group = Group { theirs: MetaVarKind::Ty { is_path }, ours: Fragment::Ty, flags: [false, false, is_path] };
        self.add(ty.span, Some(group), Some(Slot::Type));
        visit::walk_ty(self, ty);
    }

    fn visit_pat(&mut self, pat: &'a ast::Pat) {
        if !matches!(pat.kind, ast::PatKind::Guard(..)) {
            self.group(pat.span, MetaVarKind::Pat(NtPatKind::PatWithOr), Fragment::Pat);
            if !matches!(pat.kind, ast::PatKind::Or(_)) {
                self.group(pat.span, MetaVarKind::Pat(NtPatKind::PatParam { inferred: false }), Fragment::PatParam);
                self.group(pat.span, MetaVarKind::Pat(NtPatKind::PatParam { inferred: true }), Fragment::PatInferred);
            }
        }
        self.add(pat.span, None, Some(Slot::Pattern));
        visit::walk_pat(self, pat);
    }

    fn visit_block(&mut self, block: &'a ast::Block) {
        self.group(block.span, MetaVarKind::Block, Fragment::Block);
        if let [first, .., last] | [first @ last] = &block.stmts[..] {
            let start = with_attributes(first.span, first.attrs());
            self.add(start.with_hi(last.span.hi()), None, Some(Slot::Statements));
        }
        visit::walk_block(self, block);
    }

    fn visit_stmt(&mut self, statement: &'a ast::Stmt) {
        if let Some(tokens) = self.range(with_attributes(statement.span, statement.attrs())) {
            // `$x:stmt` never takes the `;`, and an empty statement is nothing else.
            let has_end = self.tokens.list[tokens.end as usize - 1].kind == Kind::Semi;
            let is_item = matches!(statement.kind, ast::StmtKind::Item(_));
            let end = tokens.end - u32::from(has_end && !is_item);
            if tokens.start < end {
                let group = Group { theirs: MetaVarKind::Stmt, ours: Fragment::Stmt, flags: [false; 3] };
                self.all.push(Part { tokens: tokens.start..end, group: Some(group), slot: Some(Slot::Statements) });
            }
        }
        visit::walk_stmt(self, statement);
    }

    fn visit_item(&mut self, item: &'a ast::Item) {
        let group = Group { theirs: MetaVarKind::Item, ours: Fragment::Item, flags: [false; 3] };
        self.add(with_attributes(item.span, &item.attrs), Some(group), Some(Slot::Items));
        visit::walk_item(self, item);
    }

    fn visit_assoc_item(&mut self, item: &'a ast::AssocItem, place: AssocCtxt) {
        let slot = if matches!(place, AssocCtxt::Trait) { Slot::TraitItems } else { Slot::ImplItems };
        self.add(with_attributes(item.span, &item.attrs), None, Some(slot));
        visit::walk_assoc_item(self, item, place);
    }

    fn visit_foreign_item(&mut self, item: &'a ast::ForeignItem) {
        self.add(with_attributes(item.span, &item.attrs), None, Some(Slot::ForeignItems));
        visit::walk_item(self, item);
    }

    fn visit_path(&mut self, path: &'a ast::Path) {
        self.group(path.span, MetaVarKind::Path, Fragment::Path);
        visit::walk_path(self, path);
    }

    fn visit_vis(&mut self, visibility: &'a ast::Visibility) {
        if !matches!(visibility.kind, ast::VisibilityKind::Inherited) {
            self.group(visibility.span, MetaVarKind::Vis, Fragment::Vis);
        }
        visit::walk_vis(self, visibility);
    }

    fn visit_attribute(&mut self, attribute: &'a ast::Attribute) {
        if matches!(attribute.kind, ast::AttrKind::Normal(_))
            && let Some(tokens) = self.range(attribute.span)
        {
            // Between the brackets of `#[…]` and `#![…]`.
            let first = tokens.start + if attribute.style == AttrStyle::Inner { 3 } else { 2 };
            let theirs = MetaVarKind::Meta { has_meta_form: true };
            let group = Group { theirs, ours: Fragment::Meta, flags: [false; 3] };
            self.all.push(Part { tokens: first..tokens.end - 1, group: Some(group), slot: None });
        }
        visit::walk_attribute(self, attribute);
    }
}

/// A token as it is written, or a bracket around some of them.
#[derive(Clone, Copy)]
enum Piece<'p> {
    Token(&'p str),
    /// A name or lifetime that a macro had as `$x`.
    Name(&'p str),
    Open(Group),
    Close,
}

impl<'p> Piece<'p> {
    fn text(self) -> Option<&'p str> {
        match self {
            Piece::Token(text) | Piece::Name(text) => Some(text),
            Piece::Open(_) | Piece::Close => None,
        }
    }

    /// 1 if it opens something, -1 if it closes something, and else 0.
    fn step(self) -> i32 {
        match self {
            Piece::Open(_) | Piece::Token("(" | "[" | "{") => 1,
            Piece::Close | Piece::Token(")" | "]" | "}") => -1,
            Piece::Token(_) | Piece::Name(_) => 0,
        }
    }
}

pub struct Random(pub u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 >> 8
    }

    pub fn below(&mut self, count: usize) -> usize {
        (self.next() % count as u64) as usize
    }

    fn one_in(&mut self, count: usize) -> bool {
        self.below(count) == 0
    }
}

/// A program that rustc takes, and what is in it.
struct Program {
    source: String,
    tokens: Tokens,
    parts: Vec<Part>,
}

impl Program {
    fn new(source: String, edition: Edition) -> Option<Program> {
        let tokens = lex::lex(&Text::from_str(&source), edition);
        if !tokens.faults.is_empty() {
            return None;
        }
        let session = session();
        let name = FileName::anon_source_code(&source);
        // Errors are reported here, although nobody sees them: a session without any panics about what rustc has put off.
        let parsed = catch_fatal_errors(|| {
            let parser = rustc_parse::new_parser_from_source_str(&session, name, source.clone(), StripTokens::Nothing);
            let mut parser = parser.map_err(report).ok()?;
            parser.parse_crate_mod().map_err(|error| error.emit()).ok()
        });
        let parsed = parsed.ok().flatten().filter(|_| accepts(&session))?;
        let mut parts = Parts { tokens: &tokens, all: Vec::new() };
        visit::walk_crate(&mut parts, &parsed);
        let parts = parts.all;
        (!parts.is_empty()).then_some(Program { source, tokens, parts })
    }

    /// The program or a part of it with some groups, and where a call that made it stands.
    fn variant(&self, random: &mut Random) -> (Vec<Piece<'_>>, Slot) {
        let slots: Vec<(Range<u32>, Slot)> =
            self.parts.iter().filter_map(|part| Some((part.tokens.clone(), part.slot?))).collect();
        let (mut whole, mut slot) = (0..self.tokens.list.len() as u32 - 1, Slot::Items);
        if !slots.is_empty() && !random.one_in(4) {
            (whole, slot) = slots[random.below(slots.len())].clone();
        }
        // One `;` behind an expression can come along.
        if self.tokens.list[whole.end as usize].kind == Kind::Semi && random.one_in(3) {
            whole.end += 1;
        }
        let mut groups: Vec<(Range<u32>, Group)> = Vec::new();
        for _ in 0..random.below(5) {
            let part = &self.parts[random.below(self.parts.len())];
            let Some(group) = part.group else { continue };
            let (from, to) = (part.tokens.start, part.tokens.end);
            let fits = |(other, _): &(Range<u32>, Group)| {
                let is_beside = to <= other.start || other.end <= from;
                let is_in = other.start <= from && to <= other.end || from <= other.start && other.end <= to;
                (is_beside || is_in) && *other != part.tokens
            };
            if whole.start <= from && to <= whole.end && groups.iter().all(fits) {
                groups.push((part.tokens.clone(), group));
            }
        }
        // What is around another one comes first.
        groups.sort_by_key(|(tokens, _)| (tokens.start, std::cmp::Reverse(tokens.end)));
        let mut pieces = Vec::new();
        for token in whole {
            let opened = groups.iter().filter(|(tokens, _)| tokens.start == token);
            pieces.extend(opened.map(|(_, group)| Piece::Open(*group)));
            let text = &self.source[self.tokens.place(token)];
            let is_name = self.is_name(token) && random.one_in(16);
            pieces.push(if is_name { Piece::Name(text) } else { Piece::Token(text) });
            let closed = groups.iter().filter(|(tokens, _)| tokens.end == token + 1);
            pieces.extend(closed.map(|_| Piece::Close));
        }
        if random.one_in(3) {
            damage(&mut pieces, random);
        }
        if random.one_in(8) {
            (slot, _) = SLOTS[random.below(SLOTS.len())];
        }
        (pieces, slot)
    }

    /// Whether `$x:ident` or `$x:lifetime` takes a token in every edition.
    fn is_name(&self, token: u32) -> bool {
        let token = self.tokens.list[token as usize];
        let is_free = matches!(token.word(), Word::None | Word::Auto | Word::Default | Word::Safe | Word::Union);
        match token.kind {
            Kind::Ident => is_free,
            kind => matches!(kind, Kind::RawIdent | Kind::Lifetime | Kind::RawLifetime),
        }
    }
}

/// Leaves out a token, doubles it or puts it elsewhere. What is in a group stays, because it has to fit its `$x`.
fn damage(pieces: &mut Vec<Piece>, random: &mut Random) {
    let mut depth = 0;
    let mut plain = Vec::new();
    for (at, piece) in pieces.iter().enumerate() {
        match piece {
            Piece::Open(_) => depth += 1,
            Piece::Close => depth -= 1,
            _ if depth == 0 && piece.step() == 0 => plain.push(at),
            _ => {}
        }
    }
    if plain.is_empty() {
        return;
    }
    let (from, to) = (plain[random.below(plain.len())], plain[random.below(plain.len())]);
    let piece = pieces[from];
    match random.below(3) {
        0 => _ = pieces.remove(from),
        1 => pieces.insert(to, piece),
        _ => {
            // Where the last one stood is still a place outside of all groups.
            pieces.remove(from);
            pieces.insert(if from < to { to - 1 } else { to }, piece);
        }
    }
}

/// A token of rustc's stream, one after the other as in ours.
#[derive(Clone, Copy)]
enum Flat {
    Token(Token, Spacing),
    Open(Delimiter, Span, Spacing),
    Close(Span, Spacing),
}

impl Flat {
    fn span(self) -> Span {
        match self {
            Flat::Token(token, _) => token.span,
            Flat::Open(_, span, _) | Flat::Close(span, _) => span,
        }
    }

    /// The same token as rustc has it if it comes from `$x:ident` or `$x:lifetime`.
    fn as_fragment(self) -> Flat {
        let Flat::Token(token, spacing) = self else { return self };
        let kind = match token.kind {
            TokenKind::Ident(name, how) => TokenKind::NtIdent(Ident::new(name, token.span), how),
            TokenKind::Lifetime(name, how) => TokenKind::NtLifetime(Ident::new(name, token.span), how),
            kind => kind,
        };
        Flat::Token(Token::new(kind, token.span), spacing)
    }
}

/// Tells the session of errors that rustc has only handed out.
fn report(errors: Vec<Diag>) {
    for error in errors {
        error.emit();
    }
}

fn flatten(stream: &TokenStream, all: &mut Vec<Flat>) {
    for tree in stream.iter() {
        match tree {
            TokenTree::Token(token, spacing) => all.push(Flat::Token(*token, *spacing)),
            TokenTree::Delimited(place, spacing, delimiter, inner) => {
                all.push(Flat::Open(*delimiter, place.open, spacing.open));
                flatten(inner, all);
                all.push(Flat::Close(place.close, spacing.close));
            }
        }
    }
}

/// The other way round.
fn nested(flat: impl Iterator<Item = Flat>) -> Option<TokenStream> {
    let (mut open, mut lists) = (Vec::new(), vec![Vec::new()]);
    for one in flat {
        let tree = match one {
            Flat::Token(token, spacing) => TokenTree::Token(token, spacing),
            Flat::Open(delimiter, span, spacing) => {
                open.push((delimiter, span, spacing));
                lists.push(Vec::new());
                continue;
            }
            Flat::Close(end, spacing) => {
                let (delimiter, start, before) = open.pop()?;
                // Both brackets of a group have the span of all that is in it.
                let place = match delimiter {
                    Delimiter::Invisible(_) => DelimSpan::from_single(start.with_hi(end.hi())),
                    _ => DelimSpan::from_pair(start, end),
                };
                let inner = TokenStream::new(lists.pop()?);
                TokenTree::Delimited(place, DelimSpacing::new(before, spacing), delimiter, inner)
            }
        };
        lists.last_mut()?.push(tree);
    }
    let all = lists.pop()?;
    lists.is_empty().then(|| TokenStream::new(all))
}

/// What both have to read: the pieces written as a text, with our tokens of it.
struct Case<'p> {
    pieces: &'p [Piece<'p>],
    slot: Slot,
    edition: Edition,
    source: String,
    text: Text,
    tokens: Tokens,
}

impl<'p> Case<'p> {
    /// `None` if there is nothing in a group, or if the text has other tokens than the pieces.
    fn new(pieces: &'p [Piece<'p>], slot: Slot, edition: Edition) -> Option<Case<'p>> {
        if pieces.windows(2).any(|two| matches!(two, [Piece::Open(_), Piece::Close])) {
            return None;
        }
        let mut source = String::new();
        for text in pieces.iter().filter_map(|piece| piece.text()) {
            source.push_str(text);
            source.push(if text.starts_with("//") { '\n' } else { ' ' });
        }
        let text = Text::from_str(&source);
        let tokens = lex::lex(&text, edition);
        let count = pieces.iter().filter(|piece| piece.text().is_some()).count();
        let is_same = tokens.faults.is_empty() && tokens.list.len() == count + 1;
        is_same.then_some(Case { pieces, slot, edition, source, text, tokens })
    }

    /// The pieces as we have them, and for each its token in the text. A bracket of a group has the one behind it.
    fn ours(&self) -> (Stream, Vec<u32>) {
        let mark = Mark::new(Context::ROOT, self.edition, OurSpacing::Alone);
        let (mut stream, mut numbers) = (Stream::default(), Vec::new());
        let (mut open, mut groups) = (Vec::new(), Vec::new());
        let mut next = 0;
        for piece in self.pieces {
            let token = match piece {
                Piece::Token(_) | Piece::Name(_) => self.tokens.list[next],
                Piece::Open(group) => {
                    groups.push(*group);
                    OurToken::group(Kind::OpenGroup, group.ours, group.flags)
                }
                Piece::Close => {
                    let group = groups.pop().expect("groups come in pairs");
                    OurToken::group(Kind::CloseGroup, group.ours, group.flags)
                }
            };
            let mark = if matches!(piece, Piece::Name(_)) { mark.as_fragment() } else { mark };
            if piece.step() > 0 {
                open.push(stream.len());
            }
            stream.push(token, self.tokens.starts[next], mark);
            numbers.push(next as u32);
            if piece.step() < 0 {
                stream.link(open.pop().expect("brackets come in pairs"), stream.len() - 1);
            }
            next += usize::from(piece.text().is_some());
        }
        stream.push(self.tokens.list[next], self.tokens.starts[next], mark);
        numbers.push(next as u32);
        (stream, numbers)
    }

    /// The pieces as rustc has them.
    fn theirs(&self, plain: &TokenStream) -> Option<TokenStream> {
        let mut flat = Vec::new();
        flatten(plain, &mut flat);
        if flat.len() + 1 != self.tokens.list.len() {
            return None;
        }
        let (mut rest, mut last) = (flat.into_iter().peekable(), DUMMY_SP);
        nested(self.pieces.iter().map_while(|piece| match piece {
            Piece::Open(group) => {
                let delimiter = Delimiter::Invisible(InvisibleOrigin::MetaVar(group.theirs));
                Some(Flat::Open(delimiter, rest.peek()?.span(), Spacing::Alone))
            }
            Piece::Close => Some(Flat::Close(last, Spacing::Alone)),
            Piece::Token(_) | Piece::Name(_) => {
                let one = rest.next()?;
                last = one.span();
                Some(if matches!(piece, Piece::Name(_)) { one.as_fragment() } else { one })
            }
        }))
    }

    /// What rustc makes of the pieces, and the unstable features in them. The outer `None` says that it cannot be asked.
    /// Without `has_tree` the tree is empty, because there can be things in it that we do not know.
    fn read_by_rustc(&self, has_tree: bool) -> Option<Option<(Vec<Node>, Vec<String>)>> {
        let session = session();
        let name = FileName::anon_source_code(&self.source);
        let plain = rustc_parse::source_str_to_stream(&session, name, self.source.clone(), None);
        let plain = plain.map_err(report).ok()?;
        let stream = self.theirs(&plain)?;
        let read = || theirs::read(&session, stream, self.slot);
        let Ok(made) = catch_unwind(AssertUnwindSafe(|| catch_fatal_errors(read))) else {
            session.dcx().err("rustc panics");
            return None;
        };
        let made = made.ok().flatten().filter(|_| accepts(&session));
        Some(made.map(|made| {
            let nodes = if has_tree { theirs::made(&self.tokens, &made) } else { Vec::new() };
            (nodes, theirs::gates(&session))
        }))
    }

    fn compare(&self) -> Result<&'static str, Difference> {
        let (stream, numbers) = self.ours();
        let ours = parse::made(
            stream.view(0..stream.len(), Sources { texts: Texts::One(0, &self.text), made: "" }),
            self.slot,
        );
        let Some(theirs) = self.read_by_rustc(ours.is_ok()) else { return Ok(LOST) };
        let (mut ours, theirs) = match (ours, theirs) {
            (Err(stop), None) if stop.why == Why::Token => return Ok(BOTH_REJECT),
            (Err(_), None) => return Ok("left to rustc, which rejects them"),
            (Err(stop), Some(_)) if stop.why == Why::Token => {
                return Err(Difference::Refused(place(&self.text, &self.tokens, numbers[stop.token as usize])));
            }
            (Err(_), Some(_)) => return Ok("left to rustc"),
            (Ok(_), None) => return Err(Difference::Taken),
            (Ok(ours), Some(theirs)) => (ours, theirs),
        };
        ours.nodes.iter_mut().for_each(|node| node.token = numbers[node.token as usize]);
        if let Some(difference) = first_difference(&self.text, &self.tokens, &ours.nodes, &theirs.0) {
            return Err(Difference::Tree(difference));
        }
        let gates = theirs::our_gates(&ours, &self.tokens);
        if gates != theirs.1 {
            return Err(Difference::Gates(format!("ours {gates:?}, rustc's {:?}", theirs.1)));
        }
        Ok(SAME)
    }
}

fn compare(pieces: &[Piece], slot: Slot, edition: Edition) -> Result<&'static str, Difference> {
    let compare = || Case::new(pieces, slot, edition).map_or(Ok(LOST), |case| case.compare());
    without_panic(compare)
}

/// Leaves out pieces for as long as the same kind of difference remains, so that a person sees what it is about.
fn shortened<'p>(
    mut pieces: Vec<Piece<'p>>,
    slot: Slot,
    edition: Edition,
    mut difference: Difference,
) -> (Vec<Piece<'p>>, Difference) {
    loop {
        let shorter = (0..pieces.len()).find_map(|at| {
            let without = without(&pieces, at)?;
            let still = compare(&without, slot, edition).err()?;
            (discriminant(&still) == discriminant(&difference)).then_some((without, still))
        });
        match shorter {
            Some(shorter) => (pieces, difference) = shorter,
            None => return (pieces, difference),
        }
    }
}

/// The pieces without this one, and without its partner if it opens something. What closes something goes with that.
fn without<'p>(pieces: &[Piece<'p>], at: usize) -> Option<Vec<Piece<'p>>> {
    let mut left = pieces.to_vec();
    match pieces[at].step() {
        0 => {}
        1 => {
            let mut depth = 0;
            let end = (at..pieces.len()).find(|&end| {
                depth += pieces[end].step();
                depth == 0
            })?;
            left.remove(end);
        }
        _ => return None,
    }
    left.remove(at);
    Some(left)
}

/// The pieces for a person to read, with `$Expr( … $)` around what stands for `$x`. [`written`] reads this.
fn show(pieces: &[Piece]) -> String {
    let words = pieces.iter().map(|piece| match piece {
        Piece::Token(text) => (*text).to_owned(),
        Piece::Name(text) => format!("${text}"),
        Piece::Open(group) => match group.flags {
            [.., true] => format!("${:?}Path(", group.ours),
            [true, ..] => format!("$Literal{:?}(", group.ours),
            _ => format!("${:?}(", group.ours),
        },
        Piece::Close => "$)".into(),
    });
    words.collect::<Vec<_>>().join(" ")
}

/// The pieces of such a text, with the groups that [`FOUND`] needs.
fn written(text: &str) -> Vec<Piece<'_>> {
    let group = |name| {
        let is_literal = name == "LiteralExpr";
        let expr = MetaVarKind::Expr {
            kind: NtExprKind::Expr,
            can_begin_literal_maybe_minus: is_literal,
            can_begin_string_literal: is_literal,
        };
        let (theirs, ours) = match name {
            "Block" => (MetaVarKind::Block, Fragment::Block),
            "Expr" | "LiteralExpr" => (expr, Fragment::Expr),
            "Item" => (MetaVarKind::Item, Fragment::Item),
            "Literal" => (MetaVarKind::Literal, Fragment::Literal),
            "Pat" => (MetaVarKind::Pat(NtPatKind::PatWithOr), Fragment::Pat),
            "Path" => (MetaVarKind::Path, Fragment::Path),
            "Ty" | "TyPath" => (MetaVarKind::Ty { is_path: name == "TyPath" }, Fragment::Ty),
            _ => panic!("no group has the name {name}"),
        };
        Group { theirs, ours, flags: [is_literal, is_literal, name == "TyPath"] }
    };
    let pieces = text.split_whitespace().map(|word| match word.strip_prefix('$') {
        None => Piece::Token(word),
        Some(")") => Piece::Close,
        Some(name) => name.strip_suffix('(').map_or(Piece::Name(name), |name| Piece::Open(group(name))),
    });
    pieces.collect()
}

const BOTH_REJECT: &str = "rejected by both";

/// What the random programs have found, each with something like it that has the other answer.
const FOUND: [(Slot, &str, &str); 35] = [
    (Slot::Type, "dyn $Path( a $)", SAME),
    (Slot::Type, "dyn $TyPath( a $)", BOTH_REJECT),
    (Slot::Type, "const $TyPath( a $)", BOTH_REJECT),
    (Slot::Statements, "$Expr( a ! { } $) c", SAME),
    (Slot::Statements, "$Expr( a ! ( ) $) c", BOTH_REJECT),
    (Slot::Items, "$Item( const { } $)", SAME),
    (Slot::Statements, "$Item( const { } $)", BOTH_REJECT),
    (Slot::Expr, "if 'a : { } $Block( { } $)", SAME),
    (Slot::Expr, "if { } $Block( { } $)", BOTH_REJECT),
    (Slot::Expr, "while break a . b $Block( { } $)", SAME),
    (Slot::Expr, "while break a $Block( { } $)", BOTH_REJECT),
    (Slot::Expr, "for a in b $Block( { } $)", SAME),
    (Slot::Expr, "for a in 'a : { } $Block( { } $)", BOTH_REJECT),
    (Slot::Statements, "let a = $Expr( b ! { } $) else { } ;", SAME),
    (Slot::Statements, "let a = b ! { } else { } ;", BOTH_REJECT),
    (Slot::Statements, "let a = $Expr( b && c $) else { } ;", SAME),
    (Slot::Statements, "let a = b && $Expr( c $) else { } ;", BOTH_REJECT),
    (Slot::Statements, "match if a { } else $Block( { } $) { }", SAME),
    (Slot::Statements, "match if a { } else $Block( { } $) ? { }", BOTH_REJECT),
    (Slot::Statements, "let a = while b { } . c else { } ;", SAME),
    (Slot::Statements, "let a = while b $Block( { } $) else { } ;", BOTH_REJECT),
    (Slot::Statements, "let a = loop $Block( { } $) else { } ;", BOTH_REJECT),
    (Slot::Statements, "let a = for b in c $Block( { } $) else { } ;", BOTH_REJECT),
    (Slot::Expr, "match a { b | ! , }", SAME),
    (Slot::Expr, "match a { b | $Pat( ! $) , }", SAME),
    (Slot::Expr, "match a { $Pat( b | ! $) , }", BOTH_REJECT),
    (Slot::Expr, "$Literal( - $LiteralExpr( # [ a ] 1 $) $)", SAME),
    (Slot::Expr, "if a && if b { } else { } $Block( { } $)", BOTH_REJECT),
    (Slot::Expr, "if a && if b { } else { } { }", SAME),
    (Slot::Expr, "if a || if b { } else { } $Block( { } $)", SAME),
    // Here the mistake was in what writes rustc's tree as ours.
    (Slot::Expr, "| $Expr( # [ a ] a $) | { }", SAME),
    (Slot::Expr, "match a { $Expr( # [ a ] a $) => { } }", SAME),
    (Slot::Pattern, "$Expr( # [ a ] a $) | b", SAME),
    (Slot::Items, "fn a ( ) where $Ty( for < > a $) : { }", SAME),
    (Slot::Items, "fn a ( ) where for < > $TyPath( a $) : { }", SAME),
];

#[test]
fn what_was_found_stays_repaired() {
    let wrong: Mutex<Vec<String>> = Mutex::default();
    for_each(&EDITIONS, |&(edition, _)| {
        with_rustc(edition, || {
            for (slot, text, expected) in FOUND {
                let result = compare(&written(text), slot, edition);
                if !matches!(result, Ok(name) if name == expected) {
                    wrong.lock().unwrap().push(format!("{edition:?} {slot:?}: {text}\n    {result:?}, not {expected}"));
                }
            }
        });
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{} cases are different:\n  {}", wrong.len(), wrong.join("\n  "));
}

#[test]
fn what_macros_make_is_read_as_rustc_reads_it() {
    const EACH: usize = 2_000;
    const VARIANTS: usize = 6;
    let number = |name: &str| std::env::var(name).ok().and_then(|number| number.parse::<usize>().ok());
    let count = number("FRC_PROGRAMS").unwrap_or(16_000);
    let seed = number("FRC_SEED").unwrap_or(0x9a5e);
    println!("FRC_SEED={seed} FRC_PROGRAMS={count}");
    let verdicts: Mutex<BTreeMap<(Slot, &str), usize>> = Mutex::default();
    let wrong: Mutex<Vec<(String, Edition, Slot, Difference)>> = Mutex::default();
    let runs: Vec<usize> = (0..count.div_ceil(EACH)).collect();
    for_each(&runs, |&run| {
        let (edition, _) = EDITIONS[run % EDITIONS.len()];
        let mut programs = random::Programs::new((seed + run) as u64);
        let mut random = Random(((seed + run) as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (mut found, mut differences) = (BTreeMap::new(), Vec::new());
        // rustc keeps every name it has seen for as long as its session lasts.
        with_rustc(edition, || {
            for _ in 0..EACH.min(count - run * EACH) {
                let Some(program) = Program::new(programs.program(), edition) else { continue };
                for _ in 0..VARIANTS {
                    let (pieces, slot) = program.variant(&mut random);
                    let name = compare(&pieces, slot, edition).unwrap_or_else(|difference| {
                        let (pieces, difference) = shortened(pieces, slot, edition, difference);
                        differences.push((show(&pieces), edition, slot, difference));
                        "read differently"
                    });
                    *found.entry((slot, name)).or_insert(0) += 1;
                }
            }
        });
        found.into_iter().for_each(|(name, count)| *verdicts.lock().unwrap().entry(name).or_default() += count);
        wrong.lock().unwrap().extend(differences);
    });
    let (verdicts, mut wrong) = (verdicts.into_inner().unwrap(), wrong.into_inner().unwrap());
    for ((slot, name), count) in &verdicts {
        println!("{count:10} {slot:?} {name}");
    }
    wrong.sort_by(|a, b| (a.0.len(), &a.0).cmp(&(b.0.len(), &b.0)));
    wrong.dedup_by(|a, b| a.0 == b.0 && a.2 == b.2);
    let shown = number("FRC_SHOWN").unwrap_or(25);
    for (text, edition, slot, why) in wrong.iter().take(shown) {
        println!("  {edition:?} {slot:?}: {text}\n    {why:?}");
    }
    assert!(wrong.is_empty(), "{} results are read differently", wrong.len());
    let of = |slot, name| verdicts.get(&(slot, name)).copied().unwrap_or(0);
    for (slot, _) in SLOTS {
        assert!(of(slot, SAME) > 0 && of(slot, BOTH_REJECT) > 0, "{slot:?} says too little: {verdicts:?}");
    }
    let all: usize = verdicts.values().sum();
    let lost: usize = SLOTS.iter().map(|&(slot, _)| of(slot, LOST)).sum();
    assert!(lost * 20 < all, "rustc could not be asked {lost} times of {all}");
}
