//! What a macro made, read by both parsers.
//!
//! What writes rustc's tree as ours looks up places in one text. So rustc reads its tokens again with the places that they
//! have in the text for Scalpel.

use std::sync::Arc;
use std::time::{Duration, Instant};

use frc_scalpel::parse::{self, Slot, Why};
use frc_scalpel::token::{Kind, Sources, Texts, Tokens};
use rustc_ast::token::{Delimiter, Token, TokenKind};
use rustc_ast::tokenstream::{DelimSpan, TokenStream, TokenTree};
use rustc_errors::DiagCtxt;
use rustc_errors::emitter::SilentEmitter;
use rustc_expand::expand::AstFragmentKind;
use rustc_session::parse::ParseSess;
use rustc_span::source_map::{FilePathMapping, SourceMap};
use rustc_span::{BytePos, FileName, Ident, Span, SyntaxContext};

use super::ours::Written;

/// The tests of the parser use this too, and more of it.
#[path = "../../tests/syntax/theirs.rs"]
#[expect(dead_code, reason = "nobody reads whole files here")]
mod theirs;

/// How the trees compare.
pub enum Trees {
    /// The same nodes, or an error in both. What an error costs does not count.
    Same {
        nodes: u64,
        spent: Duration,
        our_spent: Duration,
    },
    /// Scalpel leaves this to rustc.
    Left(String),
    Different {
        class: &'static str,
        what: String,
    },
}

/// The place of a call as Scalpel names it. A macro with rules has to make an expression where there could also be none.
pub fn slot(kind: AstFragmentKind) -> Slot {
    match kind {
        AstFragmentKind::OptExpr | AstFragmentKind::MethodReceiverExpr => Slot::Expr,
        // Both are read in the same way.
        AstFragmentKind::TraitImplItems => Slot::ImplItems,
        _ => match theirs::SLOTS.iter().find(|(_, theirs)| *theirs == kind) {
            Some(&(slot, _)) => slot,
            None => panic!("no macro with rules is called where rustc wants {}", kind.name()),
        },
    }
}

/// Gives tokens the places that they have in a text, one after the other.
struct Places<'t> {
    tokens: &'t Tokens,
    next: u32,
    /// The context for all of them, if they do not keep their own.
    context: Option<SyntaxContext>,
    /// The contexts that they have, one for each edition.
    editions: Vec<SyntaxContext>,
}

impl Places<'_> {
    fn span(&mut self, old: Span) -> Span {
        let place = self.tokens.place(self.next);
        self.next += 1;
        if self.editions.iter().all(|context| context.edition() != old.edition()) {
            self.editions.push(old.ctxt());
        }
        let context = self.context.unwrap_or(old.ctxt());
        Span::new(BytePos(place.start as u32), BytePos(place.end as u32), context, None)
    }

    fn token(&mut self, token: &Token) -> Token {
        let span = self.span(token.span);
        let name = |name: Ident| Ident::new(name.name, span.with_ctxt(self.context.unwrap_or(name.span.ctxt())));
        let kind = match token.kind {
            TokenKind::NtIdent(ident, how) => TokenKind::NtIdent(name(ident), how),
            TokenKind::NtLifetime(lifetime, how) => TokenKind::NtLifetime(name(lifetime), how),
            kind => kind,
        };
        Token::new(kind, span)
    }

    fn all(&mut self, tokens: &TokenStream) -> TokenStream {
        let trees = tokens.iter().map(|tree| match tree {
            TokenTree::Token(token, spacing) => TokenTree::Token(self.token(token), *spacing),
            TokenTree::Delimited(place, spacing, delimiter @ Delimiter::Invisible(_), inner) => {
                let (first, start) = (self.next, self.tokens.starts[self.next as usize]);
                let inner = self.all(inner);
                let end = if self.next == first { start } else { self.tokens.place(self.next - 1).end as u32 };
                let context = self.context.unwrap_or(place.open.ctxt());
                let span = Span::new(BytePos(start), BytePos(end), context, None);
                TokenTree::Delimited(DelimSpan::from_single(span), *spacing, *delimiter, inner)
            }
            TokenTree::Delimited(place, spacing, delimiter, inner) => {
                let open = self.span(place.open);
                let inner = self.all(inner);
                TokenTree::Delimited(DelimSpan::from_pair(open, self.span(place.close)), *spacing, *delimiter, inner)
            }
        });
        TokenStream::new(trees.collect())
    }
}

/// A session of rustc's parser that knows this text, because the parser looks up some places in it.
#[expect(clippy::arc_with_non_send_sync, reason = "`ParseSess` wants an `Arc`, also in a compiler with one thread")]
fn session(text: &str) -> ParseSess {
    let map = Arc::new(SourceMap::new(FilePathMapping::empty()));
    map.new_source_file(FileName::anon_source_code(text), text.to_owned());
    ParseSess::with_dcx(DiagCtxt::new(Box::new(SilentEmitter)), map)
}

/// The shortest time that this takes. What it makes is dropped later.
fn shortest<T>(tries: u32, run: impl Fn() -> T) -> Duration {
    let once = |_| {
        let start = Instant::now();
        let made = run();
        let spent = start.elapsed();
        drop(made);
        spent
    };
    (0..tries).map(once).min().unwrap_or_default()
}

/// Reads what rustc made of a call with both parsers. `written` are the same tokens for Scalpel. Without `has_groups` it
/// does not hear of what stood for `$x`.
pub fn compare(made: &TokenStream, written: &Written, has_groups: bool, slot: Slot, tries: u32) -> Trees {
    // The tokens without groups count from the start of the text.
    let sources = Sources { texts: Texts::One(written.base, &written.text), made: "" };
    let view = if has_groups {
        written.tokens.view(0..written.tokens.len(), sources)
    } else {
        written.plain.view(&written.text)
    };
    let ours = parse::made(view, slot);
    let read = |context| {
        let mut places = Places { tokens: &written.plain, next: 0, context, editions: Vec::new() };
        let placed = places.all(made);
        let session = session(written.text.as_str());
        let read = theirs::read(&session, placed.clone(), slot).filter(|_| session.dcx().has_errors().is_none());
        (session, placed, places.editions, read)
    };
    let (session, placed, editions, theirs) = read(None);

    let around = |at: u32| {
        let range = at.saturating_sub(12)..(at + 8).min(view.list.len() as u32);
        let words = range.map(|one| format!("{}{}", if one == at { "⟶" } else { "" }, view.text(one)));
        words.collect::<Vec<_>>().join(" ")
    };
    let different = |class, what| Trees::Different { class, what };
    let (mut ours, theirs) = match (ours, theirs) {
        (Err(stop), theirs) if stop.why != Why::Token => {
            let verdict = if theirs.is_some() { "" } else { ", which rejects it" };
            return Trees::Left(format!("{slot:?} {:?}{verdict}: {}", stop.why, around(stop.token)));
        }
        (Err(_), None) => return Trees::Same { nodes: 0, spent: Duration::ZERO, our_spent: Duration::ZERO },
        (Err(stop), Some(_)) => {
            return different("only Scalpel's parser refuses", format!("{slot:?}: {}", around(stop.token)));
        }
        (Ok(_), None) => return different("only rustc's parser refuses", format!("{slot:?}: {}", around(0))),
        (Ok(ours), Some(theirs)) => (ours, theirs),
    };
    let nodes = if editions.is_empty() {
        theirs::made(&written.plain, &theirs)
    } else {
        // From two places with different contexts `Span::to` makes only one of them, and then a node starts elsewhere. So the
        // tree is read with the same context for all tokens. All that a parser takes from it is the edition.
        let trees =
            editions.iter().map(|&context| read(Some(context)).3.map(|made| theirs::made(&written.plain, &made)));
        let mut trees = trees.collect::<Vec<_>>();
        trees.dedup();
        match trees.pop() {
            Some(Some(nodes)) if trees.is_empty() => nodes,
            _ => return Trees::Left(format!("{slot:?} is not the same in all of its editions: {}", around(0))),
        }
    };

    // Scalpel counts the brackets of groups, and the text has none. Each of them gets the number of what comes next.
    let is_group = |kind| matches!(kind, Kind::OpenGroup | Kind::CloseGroup);
    let numbers: Vec<u32> = view
        .list
        .iter()
        .scan(0, |next, token| {
            let number = *next;
            *next += u32::from(!is_group(token.kind));
            Some(number)
        })
        .collect();
    ours.nodes.iter_mut().for_each(|node| node.token = numbers[node.token as usize]);
    if ours.nodes != nodes {
        let same = ours.nodes.iter().zip(&nodes).take_while(|(ours, theirs)| ours == theirs).count();
        let [one, other] = [&ours.nodes, &nodes].map(|nodes| nodes.get(same));
        let token = one.or(other).map_or(0, |node| node.token);
        let at = numbers.iter().position(|&number| number == token).unwrap_or(0);
        return different("another tree", format!("{slot:?}: {one:?} and not {other:?}: {}", around(at as u32)));
    }
    let (mut gates, their_gates) = (theirs::our_gates(&ours, &written.plain), theirs::gates(&session));
    // rustc asks for this one when it reads a file, and here it reads none.
    gates.retain(|gate| gate != "forced_keywords");
    if gates != their_gates {
        return different("other unstable features", format!("{slot:?}: {gates:?} and not {their_gates:?}"));
    }
    Trees::Same {
        nodes: nodes.len() as u64,
        spent: shortest(tries, || theirs::read(&session, placed.clone(), slot)),
        our_spent: shortest(tries, || parse::made(view, slot)),
    }
}
