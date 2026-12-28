//! Compares Scalpel with rustc's lexer and parser: every token, and every item without its body.
//!
//! The tests that need files are ignored unless they are asked for. They read `FRC_SOURCES`: either a folder, and then
//! every `.rs` file below it counts, or a list of files, in which a line `# name` starts a crate.
//!
//! ```text
//! FRC_SOURCES=… cargo test --release --test names -- --include-ignored --nocapture
//! ```

#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_parse;
extern crate rustc_session;
extern crate rustc_span;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use frc_scalpel::item::{self, ItemKind, Items, NONE};
use frc_scalpel::lex::{self, Edition};
use frc_scalpel::text::Text;
use frc_scalpel::token::{Kind, Tokens, What};
use rustc_ast::ast;
use rustc_ast::token::{self, CommentKind, IdentKind, LitKind, TokenKind};
use rustc_ast::tokenstream::{Spacing, TokenStream, TokenTree};
use rustc_errors::DiagCtxt;
use rustc_errors::emitter::SilentEmitter;
use rustc_parse::lexer::{StripTokens, nfc_normalize};
use rustc_session::parse::ParseSess;
use rustc_span::fatal_error::catch_fatal_errors;
use rustc_span::source_map::{FilePathMapping, SourceMap};
use rustc_span::{FileName, Span};

/// A token as rustc has it, in our terms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Seen {
    kind: Kind,
    start: u32,
    end: u32,
    spacing: Spacing,
    /// The `#` of a raw string.
    hashes: u8,
    /// Where the suffix of a literal starts, or the end.
    suffix: u32,
}

/// An item as rustc has it, in our terms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct SeenItem {
    kind: ItemKind,
    /// The first byte, with outer attributes.
    first: u32,
    start: u32,
    end: u32,
    /// The end of the visibility, or `start`.
    visibility: u32,
    name: Option<(u32, u32)>,
    /// What opens the body and where. rustc does not say where the fields of a struct start.
    body: Option<(Kind, Option<u32>)>,
    next: u32,
}

// `ParseSess` wants an `Arc`, also in a compiler with one thread.
#[allow(clippy::arc_with_non_send_sync)]
fn session() -> ParseSess {
    let map = Arc::new(SourceMap::new(FilePathMapping::empty()));
    ParseSess::with_dcx(DiagCtxt::new(Box::new(SilentEmitter)), map)
}

/// Whether rustc has nothing against the text so far. Names such as `😀` it reports only when it has expanded the crate
/// (see `early_lint_checks` in `rustc_interface/src/passes.rs`), but the lexer notes them.
fn accepts(session: &ParseSess) -> bool {
    session.dcx().has_errors().is_none() && session.bad_unicode_identifiers.borrow().is_empty()
}

fn place(span: Span) -> (u32, u32) {
    (span.lo().0, span.hi().0)
}

/// rustc's tokens of a text, or `None` if it rejects them.
fn tokens_of_rustc(source: &str) -> Option<Vec<Seen>> {
    let session = session();
    let stream = catch_fatal_errors(|| {
        match rustc_parse::source_str_to_stream(&session, FileName::anon_source_code(source), source.to_owned(), None) {
            Ok(stream) => Some(stream),
            // Without an error in the end, rustc panics if it was sure that there would be one.
            Err(errors) => {
                errors.into_iter().for_each(|error| error.emit());
                None
            }
        }
    });
    let stream = stream.ok().flatten().filter(|_| accepts(&session))?;
    let file = session.source_map().files()[0].clone();
    assert_eq!(file.start_pos.0, 0);
    let mut out = Vec::new();
    flatten(&stream, file.src.as_ref().expect("the file has a text"), &mut out);
    Some(out)
}

fn flatten(stream: &TokenStream, text: &str, out: &mut Vec<Seen>) {
    let bracket = |kind, span: Span, spacing| {
        let (start, end) = place(span);
        Seen { kind, start, end, spacing, hashes: 0, suffix: end }
    };
    for tree in stream.iter() {
        match tree {
            TokenTree::Token(token, spacing) => out.push(seen(token, *spacing, text)),
            TokenTree::Delimited(span, spacing, delimiter, inner) => {
                let (open, close) = match delimiter {
                    token::Delimiter::Parenthesis => (Kind::OpenParen, Kind::CloseParen),
                    token::Delimiter::Bracket => (Kind::OpenBracket, Kind::CloseBracket),
                    token::Delimiter::Brace => (Kind::OpenBrace, Kind::CloseBrace),
                    token::Delimiter::Invisible(_) => panic!("no text has invisible brackets"),
                };
                out.push(bracket(open, span.open, spacing.open));
                flatten(inner, text, out);
                out.push(bracket(close, span.close, spacing.close));
            }
        }
    }
}

fn seen(token: &token::Token, spacing: Spacing, text: &str) -> Seen {
    let (start, end) = place(token.span);
    let written = &text[start as usize..end as usize];
    let (mut hashes, mut suffix) = (0, end);
    let kind = match token.kind {
        TokenKind::Ident(name, kind) => {
            let (kind, prefix) = match kind {
                IdentKind::Normal => (Kind::Ident, 0),
                IdentKind::Raw => (Kind::RawIdent, 2),
                IdentKind::ForcedKeyword => (Kind::ForcedKeyword, 2),
            };
            assert_eq!(nfc_normalize(&written[prefix..]), name);
            kind
        }
        TokenKind::Lifetime(_, IdentKind::Raw) => Kind::RawLifetime,
        TokenKind::Lifetime(..) => Kind::Lifetime,
        TokenKind::Literal(literal) => {
            suffix = end - literal.suffix.map_or(0, |suffix| suffix.as_str().len() as u32);
            let mut raw = |count, kind| {
                hashes = count;
                kind
            };
            match literal.kind {
                LitKind::Byte => Kind::Byte,
                LitKind::Char => Kind::Char,
                LitKind::Integer => Kind::Int,
                LitKind::Float => Kind::Float,
                LitKind::Str => Kind::Str,
                LitKind::StrRaw(count) => raw(count, Kind::RawStr),
                LitKind::ByteStr => Kind::ByteStr,
                LitKind::ByteStrRaw(count) => raw(count, Kind::RawByteStr),
                LitKind::CStr => Kind::CStr,
                LitKind::CStrRaw(count) => raw(count, Kind::RawCStr),
                LitKind::Bool | LitKind::Err(_) => panic!("{written} is {literal:?}"),
            }
        }
        TokenKind::DocComment(kind, style, _) => match (kind, style) {
            (CommentKind::Line, ast::AttrStyle::Outer) => Kind::OuterLineDoc,
            (CommentKind::Line, ast::AttrStyle::Inner) => Kind::InnerLineDoc,
            (CommentKind::Block, ast::AttrStyle::Outer) => Kind::OuterBlockDoc,
            (CommentKind::Block, ast::AttrStyle::Inner) => Kind::InnerBlockDoc,
        },
        ref sign => sign_kind(sign),
    };
    Seen { kind, start, end, spacing, hashes, suffix }
}

fn sign_kind(kind: &TokenKind) -> Kind {
    macro_rules! same {
        ($($name:ident)*) => {
            match kind {
                $(TokenKind::$name => Kind::$name,)*
                other => panic!("{other:?} is no sign"),
            }
        };
    }
    same!(Eq Lt Le EqEq Ne Ge Gt AndAnd OrOr Bang Tilde Plus Minus Star Slash Percent Caret And Or Shl Shr PlusEq MinusEq
          StarEq SlashEq PercentEq CaretEq AndEq OrEq ShlEq ShrEq At Dot DotDot DotDotDot DotDotEq Comma Semi Colon PathSep
          RArrow LArrow FatArrow Pound Dollar Question)
}

/// Our tokens in the same form.
fn ours(tokens: &Tokens) -> Vec<Seen> {
    let is_sign = |kind: Kind| (Kind::Eq as u8..=Kind::Question as u8).contains(&(kind as u8));
    let one = |at: usize| {
        let token = tokens.list[at];
        let place = tokens.place(at as u32);
        let next = tokens.list[at + 1].kind;
        let spacing = match () {
            _ if !tokens.touches_next(at as u32) || next == Kind::Eof => Spacing::Alone,
            _ if is_sign(next) => Spacing::Joint,
            _ => Spacing::JointHidden,
        };
        let (start, end) = (place.start as u32, place.end as u32);
        Seen { kind: token.kind, start, end, spacing, hashes: token.hashes(), suffix: end - token.suffix() as u32 }
    };
    (0..tokens.list.len() - 1).map(one).collect()
}

/// The first place where two lists differ.
fn difference<T: PartialEq + std::fmt::Debug>(ours: &[T], theirs: &[T]) -> Result<(), String> {
    if ours == theirs {
        return Ok(());
    }
    let at = ours.iter().zip(theirs).position(|(a, b)| a != b).unwrap_or(ours.len().min(theirs.len()));
    Err(format!("number {at}: ours {:?}, rustc's {:?}", ours.get(at), theirs.get(at)))
}

/// rustc's items of a text, or `None` if it rejects the text.
fn items_of_rustc(source: &str) -> Option<Vec<SeenItem>> {
    let session = session();
    let parsed = catch_fatal_errors(|| {
        let name = FileName::anon_source_code(source);
        let strip = StripTokens::ShebangAndFrontmatter;
        let parser = rustc_parse::new_parser_from_source_str(&session, name, source.to_owned(), strip);
        let mut parser = match parser {
            Ok(parser) => parser,
            Err(errors) => {
                errors.into_iter().for_each(|error| error.emit());
                return None;
            }
        };
        parser.parse_crate_mod().map_err(|error| error.emit()).ok()
    });
    let parsed = parsed.ok().flatten().filter(|_| accepts(&session))?;
    let mut out = Vec::new();
    parsed.items.iter().for_each(|item| module_item(item, &mut out));
    Some(out)
}

/// Makes one mistake in an item.
type Change = fn(&mut item::Item);

type Part = (ItemKind, Option<Span>, Option<(Kind, Option<u32>)>);

fn add<K>(
    item: &ast::Item<K>,
    (kind, name, body): Part,
    out: &mut Vec<SeenItem>,
    inner: impl FnOnce(&mut Vec<SeenItem>),
) {
    add_parts(&item.attrs, &item.vis, item.span, (kind, name, body), out, inner);
}

fn add_parts(
    attributes: &[ast::Attribute],
    visibility: &ast::Visibility,
    span: Span,
    (kind, name, body): Part,
    out: &mut Vec<SeenItem>,
    inner: impl FnOnce(&mut Vec<SeenItem>),
) {
    let (start, end) = place(span);
    let outer = attributes.iter().filter(|attribute| attribute.style == ast::AttrStyle::Outer);
    let first = outer.map(|attribute| attribute.span.lo().0).min().unwrap_or(start);
    let visibility = match visibility.kind {
        ast::VisibilityKind::Inherited => start,
        _ => visibility.span.hi().0,
    };
    let slot = out.len();
    out.push(SeenItem { kind, first, start, end, visibility, name: name.map(place), body, next: 0 });
    inner(out);
    out[slot].next = out.len() as u32;
}

fn module_item(item: &ast::Item, out: &mut Vec<SeenItem>) {
    use ast::ItemKind as Theirs;
    let name = item.kind.ident().map(|name| name.span);
    let brace = Some((Kind::OpenBrace, None));
    let leaf = |kind, body| (kind, name, body);
    match &item.kind {
        Theirs::ExternCrate(..) => add(item, leaf(ItemKind::ExternCrate, None), out, |_| ()),
        Theirs::Use(_) => add(item, leaf(ItemKind::Use, None), out, |_| ()),
        Theirs::Static(_) => add(item, leaf(ItemKind::Static, None), out, |_| ()),
        Theirs::Const(_) => add(item, leaf(ItemKind::Const, None), out, |_| ()),
        // rustc calls it `_`, a name that is not in the text.
        Theirs::ConstBlock(block) => {
            add(item, (ItemKind::ConstBlock, None, block_start(Some(&block.block))), out, |_| ())
        }
        Theirs::Fn(function) => add(item, leaf(ItemKind::Fn, block_start(function.body.as_deref())), out, |_| ()),
        Theirs::Mod(_, _, ast::ModKind::Unloaded) => add(item, leaf(ItemKind::Mod, None), out, |_| ()),
        Theirs::Mod(_, _, ast::ModKind::Loaded(items, ..)) => {
            add(item, leaf(ItemKind::Mod, brace), out, |out| items.iter().for_each(|item| module_item(item, out)));
        }
        Theirs::ForeignMod(block) => add(item, leaf(ItemKind::ForeignMod, brace), out, |out| {
            block.items.iter().for_each(|item| foreign_item(item, out));
        }),
        Theirs::TyAlias(_) => add(item, leaf(ItemKind::TyAlias, None), out, |_| ()),
        Theirs::Enum(_, _, definition) => add(item, leaf(ItemKind::Enum, brace), out, |out| {
            for variant in &definition.variants {
                let part = (ItemKind::Variant, Some(variant.ident.span), fields(&variant.data));
                add_parts(&variant.attrs, &variant.vis, variant.span, part, out, |_| ());
            }
        }),
        Theirs::Struct(_, _, data) => add(item, leaf(ItemKind::Struct, fields(data)), out, |_| ()),
        Theirs::Union(_, _, data) => add(item, leaf(ItemKind::Union, fields(data)), out, |_| ()),
        Theirs::Trait(definition) => add(item, leaf(ItemKind::Trait, brace), out, |out| {
            definition.items.iter().for_each(|item| member(item, out));
        }),
        Theirs::TraitAlias(_) => add(item, leaf(ItemKind::TraitAlias, None), out, |_| ()),
        Theirs::Impl(definition) => add(item, leaf(ItemKind::Impl, brace), out, |out| {
            definition.items.iter().for_each(|item| member(item, out));
        }),
        Theirs::MacCall(call) => add(item, leaf(ItemKind::MacroCall, input(&call.args)), out, |_| ()),
        Theirs::MacroDef(_, definition) if definition.macro_rules => {
            add(item, leaf(ItemKind::MacroRules, input(&definition.body)), out, |_| ());
        }
        Theirs::MacroDef(..) => add(item, leaf(ItemKind::MacroDef, brace), out, |_| ()),
        // We take none of these, so the list differs, which is what should be noticed.
        Theirs::GlobalAsm(_) | Theirs::Delegation(_) | Theirs::DelegationMac(_) | Theirs::TestBinderConstraints(_) => {}
    }
}

fn block_start(block: Option<&ast::Block>) -> Option<(Kind, Option<u32>)> {
    block.map(|block| (Kind::OpenBrace, Some(block.span.lo().0)))
}

fn fields(data: &ast::VariantData) -> Option<(Kind, Option<u32>)> {
    match data {
        ast::VariantData::Struct { .. } => Some((Kind::OpenBrace, None)),
        ast::VariantData::Tuple(..) => Some((Kind::OpenParen, None)),
        ast::VariantData::Unit(_) => None,
    }
}

fn input(arguments: &ast::DelimArgs) -> Option<(Kind, Option<u32>)> {
    let kind = match arguments.delim {
        token::Delimiter::Parenthesis => Kind::OpenParen,
        token::Delimiter::Bracket => Kind::OpenBracket,
        _ => Kind::OpenBrace,
    };
    Some((kind, Some(arguments.dspan.open.lo().0)))
}

fn member(item: &ast::AssocItem, out: &mut Vec<SeenItem>) {
    use ast::AssocItemKind as Theirs;
    let name = item.kind.ident().map(|name| name.span);
    let (kind, body) = match &item.kind {
        Theirs::Const(_) => (ItemKind::Const, None),
        Theirs::Fn(function) => (ItemKind::Fn, block_start(function.body.as_deref())),
        Theirs::Type(_) => (ItemKind::TyAlias, None),
        Theirs::MacCall(call) => (ItemKind::MacroCall, input(&call.args)),
        Theirs::Delegation(_) | Theirs::DelegationMac(_) => return,
    };
    add(item, (kind, name, body), out, |_| ());
}

fn foreign_item(item: &ast::ForeignItem, out: &mut Vec<SeenItem>) {
    use ast::ForeignItemKind as Theirs;
    let name = item.kind.ident().map(|name| name.span);
    let (kind, body) = match &item.kind {
        Theirs::Static(_) => (ItemKind::Static, None),
        Theirs::Fn(function) => (ItemKind::Fn, block_start(function.body.as_deref())),
        Theirs::TyAlias(_) => (ItemKind::TyAlias, None),
        Theirs::MacCall(call) => (ItemKind::MacroCall, input(&call.args)),
    };
    add(item, (kind, name, body), out, |_| ());
}

/// Our items in the same form.
fn our_items(tokens: &Tokens, items: &Items) -> Vec<SeenItem> {
    let end = |token: u32| tokens.place(token).end as u32;
    let one = |item: &item::Item| {
        let visible = item::visibility(tokens, item.start);
        let start = tokens.starts[item.start as usize];
        let body = (item.body != NONE).then(|| {
            let kind = tokens.list[item.body as usize].kind;
            let is_known =
                matches!(item.kind, ItemKind::Fn | ItemKind::ConstBlock | ItemKind::MacroCall | ItemKind::MacroRules);
            (kind, is_known.then_some(tokens.starts[item.body as usize]))
        });
        SeenItem {
            kind: item.kind,
            first: tokens.starts[item.first as usize],
            start,
            end: end(item.end - 1),
            visibility: if visible == 0 { start } else { end(item.start + visible - 1) },
            name: (item.name != NONE).then(|| (tokens.starts[item.name as usize], end(item.name))),
            body,
            next: item.next,
        }
    };
    items.list.iter().map(one).collect()
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Verdict {
    /// The same tokens and the same items.
    Same,
    /// The same tokens. rustc's parser rejects the text.
    RejectedByParser,
    /// Both reject the tokens.
    Rejected,
    /// rustc takes the text and we give it to rustc.
    Deferred(&'static str),
}

/// Fails if we take what rustc rejects, or find something else in it.
fn compare(source: &str, edition: Edition) -> Result<Verdict, String> {
    let text = Text::from_str(source);
    let tokens = lex::lex(&text, edition);
    let theirs = tokens_of_rustc(source);
    let Some(theirs) = theirs else {
        // For front matter, this way of asking rustc differs from the one for files.
        return if tokens.faults.is_empty() {
            Err("we take tokens that rustc rejects".into())
        } else {
            Ok(Verdict::Rejected)
        };
    };
    if let Some(fault) = tokens.faults.first() {
        return Ok(Verdict::Deferred(match fault.what {
            What::Direction => "marks that change the direction of text",
            What::FrontMatter => "front matter",
            What::TooLong => "a name that is too long",
            What::OddLifetime => "an emoji in a lifetime before #",
            other => {
                return Err(format!("rustc takes this text, and for us it has the fault {other:?} at {}", fault.at));
            }
        }));
    }
    difference(&ours(&tokens), &theirs).map_err(|why| format!("token {why}"))?;
    let Some(theirs) = items_of_rustc(source) else { return Ok(Verdict::RejectedByParser) };
    let items = item::items(&text, &tokens);
    if let Some(fault) = items.fault {
        let (before, behind) = text.as_str().split_at(fault.at as usize);
        if before.trim_end().ends_with("reuse") {
            return Ok(Verdict::Deferred("delegation, which is unstable"));
        }
        if behind.starts_with("k#") {
            return Ok(Verdict::Deferred("a forced keyword, which is unstable"));
        }
        // `fn a() contract_requires { b } { c }`: the first brace is not the body.
        if behind.starts_with('{') && before.contains("contract_") {
            return Ok(Verdict::Deferred("contracts, which are unstable"));
        }
        let behind: String = behind.chars().take(60).collect();
        return Err(format!("rustc takes this text, and we find no item at {}: {behind:?}", fault.at));
    }
    difference(&our_items(&tokens, &items), &theirs).map_err(|why| format!("item {why}"))?;
    Ok(Verdict::Same)
}

const EDITIONS: [(Edition, rustc_span::edition::Edition); 4] = [
    (Edition::E2015, rustc_span::edition::Edition::Edition2015),
    (Edition::E2018, rustc_span::edition::Edition::Edition2018),
    (Edition::E2021, rustc_span::edition::Edition::Edition2021),
    (Edition::E2024, rustc_span::edition::Edition::Edition2024),
];

/// Runs `body` as rustc in this edition.
fn with_rustc<R>(edition: Edition, body: impl FnOnce() -> R) -> R {
    let (_, theirs) = EDITIONS[edition as usize];
    rustc_span::create_session_globals_then(theirs, &[], None, body)
}

#[test]
fn small_texts_are_read_as_rustc_reads_them() {
    let texts = [
        "fn a<'a>(b: &'a str) -> char { 'c' } struct D(pub (u8), pub(crate) u8);",
        "#!/bin/sh\n//! doc\n#![a]\n/// b\n#[c] /** d */ pub(in crate::e) fn f() {}",
        "enum A { B = 1 << 2, #[x] C(u8) = (1, 2).0, D { e: u8 } = f::<u8, u16>() as G<H, I>, J = <K as L>::M, N = -(1 < 2) as u8 }",
        "impl<T, const N: usize> A<T, { N }> for B<{ N + 1 }, -1> where [(); { N }]:, T: Fn(u8) -> [u8; { 3 }] { const C: u8 = { 1 }; }",
        "trait A<T> = B<T> where T: C; trait D<T>= E<T>; type F<T>= G<T>; const H: Vec<u8>= I;",
        "macro_rules! a { ($b:tt) => { struct C; } } a! { x } a!(y); d::e![z];",
        "unsafe extern \"C\" { safe fn a(b: u8, ...); static mut C: u8; type D; e!(); } extern { fn f(); }",
        "async fn a() {} const unsafe extern \"C\" fn b() {} unsafe impl Send for A {} const _: () = (); extern crate a as b;",
        "mod a { //! inner\n #![b] mod c; pub mod d { } } use {a::*, b::{self, c as _}}; union U { a: u8 } fn union() {}",
        "c\"a\" k#fn 'r#in z\"b\" #\"c\"# r#\"d\"# br\"e\" x#y",
        "x!{ 1..2 1.max(2) 0x1f_u8 1e5 1.5e-3f32 a....b a..=b <<= >>= => ->-> :: ::: &&& ||| == === !== $ ? ~ @ }",
        "x!(\u{2028}\u{85}größe naïve_\u{301}x 'é' 'ab 'a' '\\'' '\\u{1F_600}' \"\\\n   a\");",
        "auto trait A {} default impl A for B {} pub macro m($a:tt) { } safe! {} default! {} auto::x!();",
        "impl(crate) trait A {} impl(in a::b) unsafe trait B {} impl (u8, u8) {} impl ! {} impl !A for B {}",
        "use ::a::b; pub use ::{c, d}; self::e!(); impl ::f::G for ::h::I {} type J = ::k::L; const M: ::n::O = 1;",
        "struct A<T> where T: Fn(u8) { a: T } struct B<T>(T) where T: C; struct D<T: E<<F as G>::H>>(T);",
    ];
    let mut same = 0;
    for (edition, _) in EDITIONS {
        with_rustc(edition, || {
            for text in texts {
                let verdict = compare(text, edition).unwrap_or_else(|why| panic!("{edition:?}: {text}\n{why}"));
                same += usize::from(verdict == Verdict::Same);
                assert!(!matches!(verdict, Verdict::Deferred(_)), "{edition:?}: {text}\n{verdict:?}");
            }
        });
    }
    // If most were rejected, this test would say little.
    assert!(same >= 45, "only {same} of {} were compared to the end", 4 * texts.len());
}

/// The comparison itself is right only if it sees each kind of mistake.
#[test]
fn a_planted_mistake_is_noticed() {
    let source = "pub(crate) fn a<T>(b: T) -> u8 { r#\"c\"#; 1u8 } #[d] enum E { F(u8), G } mod h { struct I; }";
    let edition = Edition::E2021;
    with_rustc(edition, || {
        assert_eq!(compare(source, edition), Ok(Verdict::Same));
        let text = Text::from_str(source);
        let tokens = || lex::lex(&text, edition);
        let theirs = tokens_of_rustc(source).unwrap();
        let count = theirs.len();
        for at in 0..count {
            // One token is of another kind, one is missing, one starts later, and one ends elsewhere.
            let mut changed = tokens();
            changed.list[at].kind = if changed.list[at].kind == Kind::Comma { Kind::Semi } else { Kind::Comma };
            assert!(difference(&ours(&changed), &theirs).is_err(), "kind of {at}");
            let mut changed = tokens();
            changed.list.remove(at);
            changed.starts.remove(at);
            assert!(difference(&ours(&changed), &theirs).is_err(), "without {at}");
            let mut changed = tokens();
            changed.starts[at] += 1;
            assert!(difference(&ours(&changed), &theirs).is_err(), "start of {at}");
        }
        let (tokens, theirs) = (tokens(), items_of_rustc(source).unwrap());
        let found = || item::items(&text, &tokens);
        assert_eq!(difference(&our_items(&tokens, &found()), &theirs), Ok(()));
        let changes: [(&str, Change); 7] = [
            ("kind", |item| item.kind = ItemKind::Union),
            ("first", |item| item.first += 1),
            ("start", |item| item.start += 1),
            ("name", |item| item.name = if item.name == NONE { 1 } else { item.name + 1 }),
            ("body", |item| item.body = if item.body == NONE { 1 } else { NONE }),
            ("end", |item| item.end += 1),
            ("next", |item| item.next += 1),
        ];
        for at in 0..theirs.len() {
            for (what, change) in changes {
                let mut changed = found();
                // Behind the last item there is only the end of the file.
                if what == "end" && changed.list[at].end as usize == tokens.list.len() - 1 {
                    continue;
                }
                change(&mut changed.list[at]);
                assert!(difference(&our_items(&tokens, &changed), &theirs).is_err(), "{what} of {at}");
            }
        }
        // Another edition finds other tokens.
        assert!(compare("c\"a\"", Edition::E2018).is_err());
    });
}

/// Texts made of pieces that mean something to the lexer. Most of them are wrong, and we must say so when rustc does.
#[test]
fn random_texts_are_read_as_rustc_reads_them() {
    let pieces = [
        "'", "\"", "\\", "r", "b", "c", "k", "br", "cr", "#", "##", "/", "//", "/*", "*/", "*", "!", "\n", " ", "\r",
        "\r\n", "\t", "0", "1", "0x", "0b", "0o", "e", "E", "_", ".", "..", "=", "<", ">", "-", "+", "&", "|", ":",
        "a", "self", "é", "\u{301}", "\u{200e}", "\u{202e}", "😀", "\\n", "\\x41", "\\xff", "\\u{41}", "\\u{", "}",
        "{", "(", ")", "[", "]", ";", ",", "fn", "u8", "\0", "'a", "'a'", "\"s\"", "r#\"", "\"#", "$", "~", "`", "#!",
        "---", "\u{feff}", "№", "\u{a0}", "'r#",
    ];
    let rounds = std::env::var("FRC_ROUNDS").ok().and_then(|rounds| rounds.parse().ok()).unwrap_or(40_000);
    let seed = std::env::var("FRC_SEED").ok().and_then(|seed| seed.parse().ok()).unwrap_or(0x5eed_u64);
    println!("FRC_SEED={seed} FRC_ROUNDS={rounds}");
    for (edition, _) in EDITIONS {
        let mut verdicts: BTreeMap<Verdict, usize> = BTreeMap::new();
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        let mut next = |below: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 16) as usize % below
        };
        // rustc keeps every name it has seen for as long as its session lasts.
        for _ in 0..rounds / 10_000 + 1 {
            with_rustc(edition, || {
                for _ in 0..10_000.min(rounds) {
                    let source: String = (0..1 + next(8)).map(|_| pieces[next(pieces.len())]).collect();
                    let verdict =
                        compare(&source, edition).unwrap_or_else(|why| panic!("{edition:?}: {source:?}\n{why}"));
                    *verdicts.entry(verdict).or_default() += 1;
                }
            });
        }
        println!("{edition:?}: {verdicts:?}");
        let of = |wanted| verdicts.get(&wanted).copied().unwrap_or(0);
        assert!(of(Verdict::Rejected) > rounds / 10 && of(Verdict::RejectedByParser) > rounds / 100, "{verdicts:?}");
    }
}

/// A crate of `FRC_SOURCES`, or everything in a folder.
struct Sources {
    name: String,
    files: Vec<PathBuf>,
}

fn sources() -> Vec<Sources> {
    let from = PathBuf::from(std::env::var_os("FRC_SOURCES").expect("FRC_SOURCES names a folder or a list of files"));
    if from.is_dir() {
        let (mut files, mut folders) = (Vec::new(), vec![from.clone()]);
        while let Some(folder) = folders.pop() {
            for entry in std::fs::read_dir(&folder).unwrap() {
                let entry = entry.unwrap();
                let kind = entry.file_type().unwrap();
                if kind.is_dir() {
                    folders.push(entry.path());
                } else if kind.is_file() && entry.path().extension().is_some_and(|extension| extension == "rs") {
                    files.push(entry.path());
                }
            }
        }
        files.sort();
        return vec![Sources { name: from.display().to_string(), files }];
    }
    let mut crates: Vec<Sources> = Vec::new();
    for line in std::fs::read_to_string(&from).unwrap().lines() {
        match line.strip_prefix("# ") {
            Some(name) => crates.push(Sources { name: name.to_owned(), files: Vec::new() }),
            None => crates.last_mut().expect("a line with # comes first").files.push(line.into()),
        }
    }
    crates
}

/// The edition in the nearest manifest, or in the header of one of rustc's own tests.
fn edition_of(file: &Path, source: &str) -> Edition {
    let from_text = |text: &str| match text.get(..4) {
        Some("2015") => Some(Edition::E2015),
        Some("2018") => Some(Edition::E2018),
        Some("2021") => Some(Edition::E2021),
        Some("2024") => Some(Edition::E2024),
        _ => None,
    };
    if let Some(edition) =
        source.lines().find_map(|line| line.trim_start().strip_prefix("//@")?.trim_start().strip_prefix("edition"))
    {
        // `//@ edition: 2021`, or a range such as `2015..2021` or `2021..`, of which rustc's tests take the start.
        return from_text(edition.trim_start_matches([':', ' ', '='])).unwrap_or(Edition::E2015);
    }
    for folder in file.ancestors().skip(1) {
        let Ok(manifest) = std::fs::read_to_string(folder.join("Cargo.toml")) else { continue };
        let line = manifest.lines().find(|line| line.trim_start().starts_with("edition"));
        match line {
            // The workspace has it, further out.
            Some(line) if line.contains("workspace") => continue,
            Some(line) => {
                return line.split('"').nth(1).and_then(from_text).unwrap_or(Edition::E2015);
            }
            None if manifest.contains("[package]") => return Edition::E2015,
            None => {}
        }
    }
    Edition::E2015
}

#[test]
#[ignore = "needs FRC_SOURCES"]
fn files_are_read_as_rustc_reads_them() {
    let files: Vec<PathBuf> = sources().into_iter().flat_map(|sources| sources.files).collect();
    let (next, bytes) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let verdicts: Mutex<BTreeMap<Verdict, Vec<PathBuf>>> = Mutex::default();
    let wrong: Mutex<Vec<String>> = Mutex::default();
    let threads = std::env::var("FRC_THREADS").ok().and_then(|threads| threads.parse().ok()).unwrap_or(8);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            // rustc's parser recurses, and its own threads have 8 MB.
            let work = || {
                while let Some(file) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let Ok(source) = std::fs::read_to_string(file) else {
                        verdicts
                            .lock()
                            .unwrap()
                            .entry(Verdict::Deferred("a file that cannot be read"))
                            .or_default()
                            .push(file.clone());
                        continue;
                    };
                    bytes.fetch_add(source.len(), Ordering::Relaxed);
                    let edition = edition_of(file, &source);
                    match with_rustc(edition, || compare(&source, edition)) {
                        Ok(verdict) => verdicts.lock().unwrap().entry(verdict).or_default().push(file.clone()),
                        Err(why) => wrong.lock().unwrap().push(format!("{} {edition:?}: {why}", file.display())),
                    }
                }
            };
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).unwrap();
        }
    });
    let (verdicts, mut wrong) = (verdicts.into_inner().unwrap(), wrong.into_inner().unwrap());
    println!("{} files, {} bytes", files.len(), bytes.into_inner());
    for (verdict, files) in &verdicts {
        println!("{:8} {verdict:?}, such as {}", files.len(), files.iter().min().unwrap().display());
    }
    wrong.sort();
    println!("{:8} read differently", wrong.len());
    wrong.iter().take(40).for_each(|line| println!("  {line}"));
    let compared: usize = verdicts.values().map(Vec::len).sum::<usize>() + wrong.len();
    assert_eq!(compared, files.len(), "a file is missing from the count");
    assert!(wrong.is_empty(), "{} files are read differently", wrong.len());
    assert!(verdicts.get(&Verdict::Same).is_some_and(|files| files.len() * 2 > compared), "too few files say anything");
}

/// Spike K9: what the lexer and the items cost, next to rustc's lexer and parser on the same files.
///
/// One thread. Of each step the fastest of several rounds counts, because other programs only add time. rustc's names are
/// interned after its first round, which is in its favour.
#[test]
#[ignore = "needs FRC_SOURCES, and measures"]
fn cost_next_to_rustc() {
    const ROUNDS: usize = 7;
    let steps = ["read text", "our tokens", "our items", "rustc's tokens", "rustc's items"];
    let mut total = [Duration::ZERO; 5];
    let (mut bytes, mut tokens, mut items, mut crates) = (0, 0, 0, 0);
    println!(
        "{:30} {:>9} {:>9} {:>7}  {}",
        "crate",
        "bytes",
        "tokens",
        "items",
        steps.map(|step| format!("{step:>15}")).join("")
    );
    let sources = sources();
    std::thread::scope(|scope| {
        let work = || {
            for Sources { name, files } in &sources {
                let texts: Vec<(Vec<u8>, String, Edition)> = files
                    .iter()
                    .filter_map(|file| std::fs::read_to_string(file).ok().map(|text| (file, text)))
                    .map(|(file, text)| (text.clone().into_bytes(), text.clone(), edition_of(file, &text)))
                    .collect();
                let Some(&(_, _, edition)) = texts.first() else { continue };
                let mut fastest = [Duration::MAX; 5];
                let mut sizes = (0, 0, 0);
                with_rustc(edition, || {
                    for _ in 0..ROUNDS {
                        let copies: Vec<Vec<u8>> = texts.iter().map(|(bytes, ..)| bytes.clone()).collect();
                        let start = Instant::now();
                        let read: Vec<Text> = copies.into_iter().map(|bytes| Text::new(bytes).unwrap()).collect();
                        let after_read = Instant::now();
                        let lexed: Vec<Tokens> = read.iter().map(|text| lex::lex(text, edition)).collect();
                        let after_lexing = Instant::now();
                        let found: Vec<Items> =
                            read.iter().zip(&lexed).map(|(text, tokens)| item::items(text, tokens)).collect();
                        let after_items = Instant::now();
                        sizes = (
                            read.iter().map(Text::len).sum::<usize>(),
                            lexed.iter().map(|tokens| tokens.list.len()).sum::<usize>(),
                            found.iter().map(|items| items.list.len()).sum::<usize>(),
                        );
                        let sessions: Vec<ParseSess> = texts.iter().map(|_| session()).collect();
                        let copies: Vec<String> = texts.iter().map(|(_, text, _)| text.clone()).collect();
                        let before_theirs = Instant::now();
                        for (session, text) in sessions.iter().zip(copies) {
                            let name = FileName::Custom("lexed".into());
                            let _ = std::hint::black_box(catch_fatal_errors(|| {
                                rustc_parse::source_str_to_stream(session, name, text, None).map_err(|errors| {
                                    errors.into_iter().for_each(|error| error.emit());
                                })
                            }));
                        }
                        let after_theirs = Instant::now();
                        let sessions: Vec<ParseSess> = texts.iter().map(|_| session()).collect();
                        let copies: Vec<String> = texts.iter().map(|(_, text, _)| text.clone()).collect();
                        let before_parser = Instant::now();
                        for (session, text) in sessions.iter().zip(copies) {
                            let name = FileName::Custom("parsed".into());
                            let _ = std::hint::black_box(catch_fatal_errors(|| {
                                let strip = StripTokens::ShebangAndFrontmatter;
                                match rustc_parse::new_parser_from_source_str(session, name, text, strip) {
                                    Ok(mut parser) => parser.parse_crate_mod().map_err(|error| error.emit()),
                                    Err(errors) => {
                                        errors.into_iter().for_each(|error| error.emit());
                                        Err(())
                                    }
                                }
                            }));
                        }
                        let after_parser = Instant::now();
                        let round = [
                            after_read - start,
                            after_lexing - after_read,
                            after_items - after_lexing,
                            after_theirs - before_theirs,
                            after_parser - before_parser,
                        ];
                        fastest = std::array::from_fn(|step| fastest[step].min(round[step]));
                    }
                });
                println!(
                    "{name:30} {:9} {:9} {:7}  {}",
                    sizes.0,
                    sizes.1,
                    sizes.2,
                    fastest.map(|time| format!("{:12.1} us", time.as_secs_f64() * 1e6)).join("")
                );
                total = std::array::from_fn(|step| total[step] + fastest[step]);
                (bytes, tokens, items, crates) = (bytes + sizes.0, tokens + sizes.1, items + sizes.2, crates + 1);
            }
        };
        std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).unwrap();
    });
    println!("{crates} crates, {bytes} bytes, {tokens} tokens, {items} items");
    let seconds = total.map(|time| time.as_secs_f64());
    for (step, seconds) in steps.iter().zip(seconds) {
        println!("{step:15} {:10.3} ms {:8.0} MB/s", seconds * 1e3, bytes as f64 / 1e6 / seconds);
    }
    let ours: f64 = seconds[..3].iter().sum();
    println!("rustc's lexer takes {:.1} times as long as our lexer", seconds[3] / (seconds[0] + seconds[1]));
    println!("rustc's parser takes {:.1} times as long as our tokens and items", seconds[4] / ours);
    assert!(crates > 0 && ours > 0.0);
}
