//! Compares Scalpel's syntax tree with that of rustc's parser, node by node, and also which texts are syntax at all.
//!
//! The tests that need files are ignored unless they are asked for. `support/files.rs` says what `FRC_SOURCES` can be.
//!
//! ```text
//! FRC_SOURCES=… cargo test --release --test syntax -- --include-ignored --nocapture
//! ```

#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_expand;
extern crate rustc_parse;
extern crate rustc_parse_format;
extern crate rustc_session;
extern crate rustc_span;

#[path = "support/files.rs"]
mod files;
#[path = "syntax/formats.rs"]
mod formats;
#[path = "syntax/groups.rs"]
mod groups;
#[path = "syntax/random.rs"]
mod random;
#[path = "syntax/theirs.rs"]
mod theirs;

use std::collections::BTreeMap;
use std::mem::discriminant;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use files::{EDITIONS, accepts, edition_of, for_each, session, sources, with_rustc};
use frc_scalpel::lex::{self, Edition};
use frc_scalpel::parse::{self, Why};
use frc_scalpel::text::Text;
use frc_scalpel::token::Tokens;
use frc_scalpel::tree::{Node, NodeKind};
use rustc_parse::lexer::StripTokens;
use rustc_span::FileName;
use rustc_span::fatal_error::catch_fatal_errors;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    /// The same tree, with so many nodes.
    Same(usize),
    /// Both reject the text.
    Rejected,
    /// Unstable syntax that we give to rustc. rustc takes it.
    Unknown,
    /// The same, and rustc rejects it.
    UnknownAndRejected,
    /// Our lexer gives the text to rustc.
    Fault,
}

const SAME: &str = "with the same tree";

/// How the two can differ.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Difference {
    /// We stop, and rustc does not.
    Refused(String),
    /// rustc stops, and we do not.
    Taken,
    Tree(String),
    Gates(String),
}

/// rustc's tree and the unstable features in it, or `None` if it rejects the text. Without `tokens` the tree is empty.
fn theirs(source: &str, tokens: Option<&Tokens>) -> Option<(Vec<Node>, Vec<String>)> {
    let session = session();
    let parsed = catch_fatal_errors(|| {
        let name = FileName::anon_source_code(source);
        let strip = StripTokens::ShebangAndFrontmatter;
        match rustc_parse::new_parser_from_source_str(&session, name, source.to_owned(), strip) {
            Ok(mut parser) => parser.parse_crate_mod().map_err(|error| error.emit()).ok(),
            Err(errors) => {
                errors.into_iter().for_each(|error| error.emit());
                None
            }
        }
    });
    let parsed = parsed.ok().flatten().filter(|_| accepts(&session))?;
    Some((tokens.map_or(Vec::new(), |tokens| theirs::nodes(tokens, &parsed)), theirs::gates(&session)))
}

/// The tree of a file whose functions were left out at first and parsed one by one afterwards.
fn in_two_steps(text: &Text, tokens: &Tokens, edition: Edition) -> parse::Parsed<Vec<Node>> {
    let outline = parse::file(text, tokens, edition, false)?.nodes;
    let mut nodes: Vec<Node> = Vec::new();
    // What the bodies add to the nodes around them.
    let mut open: Vec<(usize, usize)> = Vec::new();
    for (at, node) in outline.iter().enumerate() {
        while open.last().is_some_and(|&(end, _)| end <= at) {
            open.pop();
        }
        open.push((at + node.size as usize, nodes.len()));
        if node.kind == NodeKind::Unread {
            let body = parse::body(text, tokens, edition, node.token)?.nodes;
            open.pop();
            open.iter().for_each(|&(_, outer)| nodes[outer].size += body.len() as u32 - 1);
            nodes.extend(body);
        } else {
            nodes.push(*node);
        }
    }
    Ok(nodes)
}

/// Where a token is, for people.
fn place(text: &Text, tokens: &Tokens, token: u32) -> String {
    let all = text.as_str();
    let byte = tokens.starts[token as usize] as usize;
    let line = all[..byte].matches('\n').count() + 1;
    let start = all[..byte].rfind('\n').map_or(0, |end| end + 1);
    let shown: String = all[start..].lines().next().unwrap_or("").trim().chars().take(110).collect();
    let word: String = all[byte..].chars().take(12).collect();
    format!("line {line} before {word:?} in `{shown}`")
}

fn first_difference(text: &Text, tokens: &Tokens, ours: &[Node], theirs: &[Node]) -> Option<String> {
    if ours == theirs {
        return None;
    }
    // The size of what is around a difference differs too, so look first at everything else.
    let without = |node: &Node| Node { size: 0, ..*node };
    let differs = |(ours, theirs): (&Node, &Node)| without(ours) != without(theirs);
    let shorter = ours.len().min(theirs.len());
    let at = ours.iter().zip(theirs).position(differs).unwrap_or(shorter);
    let show = |nodes: &[Node]| match nodes.get(at) {
        Some(node) => format!("{:?} {:#x} x{} size {}", node.kind, node.flags, node.count, node.size),
        None => "nothing".into(),
    };
    let token = ours.get(at).or(theirs.get(at)).map_or(0, |node| node.token);
    let other = theirs.get(at).map_or(token, |node| node.token);
    let sizes = (at == shorter).then(|| ours.iter().zip(theirs).position(|(a, b)| a != b)).flatten();
    Some(format!(
        "ours {}, rustc's {} at {}{}{}",
        show(ours),
        show(theirs),
        place(text, tokens, token.min(tokens.list.len() as u32 - 1)),
        if token == other { String::new() } else { format!(", rustc's at {}", place(text, tokens, other)) },
        sizes.map_or(String::new(), |at| format!(", sizes differ at {:?}", ours[at])),
    ))
}

fn compare(source: &str, edition: Edition) -> Result<Verdict, Difference> {
    let text = Text::from_str(source);
    let tokens = lex::lex(&text, edition);
    if !tokens.faults.is_empty() {
        return Ok(Verdict::Fault);
    }
    let ours = parse::file(&text, &tokens, edition, true);
    let theirs = match (&ours, theirs(source, ours.is_ok().then_some(&tokens))) {
        (Err(stop), None) if stop.why == Why::Token => return Ok(Verdict::Rejected),
        (Err(_), None) => return Ok(Verdict::UnknownAndRejected),
        (Err(stop), Some(_)) if stop.why == Why::Token => {
            return Err(Difference::Refused(place(&text, &tokens, stop.token)));
        }
        (Err(_), Some(_)) => return Ok(Verdict::Unknown),
        (Ok(_), None) => return Err(Difference::Taken),
        (Ok(_), Some(theirs)) => theirs,
    };
    let ours = ours.expect("it was parsed");
    if let Some(difference) = first_difference(&text, &tokens, &ours.nodes, &theirs.0) {
        return Err(Difference::Tree(difference));
    }
    let gates = theirs::our_gates(&ours, &tokens);
    if gates != theirs.1 {
        return Err(Difference::Gates(format!("ours {gates:?}, rustc's {:?}", theirs.1)));
    }
    let again = in_two_steps(&text, &tokens, edition).expect("the bodies can be parsed later");
    assert!(again == ours.nodes, "the bodies differ if they are parsed later");
    Ok(Verdict::Same(theirs.0.len()))
}

/// The same, with what rustc does when it panics.
fn compare_safely(source: &str, edition: Edition) -> Result<Verdict, Difference> {
    without_panic(|| compare(source, edition))
}

/// A panic is a difference.
fn without_panic<T>(compare: impl FnOnce() -> Result<T, Difference>) -> Result<T, Difference> {
    catch_unwind(AssertUnwindSafe(compare)).unwrap_or_else(|panic| {
        let why = panic.downcast_ref::<String>().cloned();
        let why = why.or_else(|| panic.downcast_ref::<&str>().map(|why| why.to_string()));
        Err(Difference::Tree(format!("panic: {}", why.unwrap_or_default())))
    })
}

#[test]
#[ignore = "needs FRC_SOURCES"]
fn files_have_the_tree_that_rustc_gives_them() {
    let files: Vec<PathBuf> = sources().into_iter().flat_map(|(_, files)| files).collect();
    let (bytes, nodes) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let verdicts: Mutex<BTreeMap<&str, Vec<PathBuf>>> = Mutex::default();
    let wrong: Mutex<Vec<(PathBuf, Difference)>> = Mutex::default();
    let unread = AtomicUsize::new(0);
    for_each(&files, |file| {
        let Ok(source) = std::fs::read_to_string(file) else {
            unread.fetch_add(1, Ordering::Relaxed);
            return;
        };
        bytes.fetch_add(source.len(), Ordering::Relaxed);
        let edition = edition_of(file, &source);
        let verdict = match with_rustc(edition, || compare_safely(&source, edition)) {
            Ok(verdict) => verdict,
            Err(difference) => return wrong.lock().unwrap().push((file.into(), difference)),
        };
        let name = match verdict {
            Verdict::Same(count) => {
                nodes.fetch_add(count, Ordering::Relaxed);
                SAME
            }
            Verdict::Rejected => "rejected by both",
            Verdict::Unknown => "with unstable syntax that we leave to rustc",
            Verdict::UnknownAndRejected => "left to rustc, which rejects them",
            Verdict::Fault => "left to rustc by our lexer",
        };
        verdicts.lock().unwrap().entry(name).or_default().push(file.into());
    });
    let (verdicts, mut wrong) = (verdicts.into_inner().unwrap(), wrong.into_inner().unwrap());
    let (nodes, unread) = (nodes.into_inner(), unread.into_inner());
    println!("{} files, {} bytes, {unread} of them no text; {nodes} equal nodes", files.len(), bytes.into_inner());
    for (verdict, files) in &verdicts {
        println!("{:8} {verdict}, such as {}", files.len(), files.iter().min().unwrap().display());
    }
    wrong.sort_by(|a, b| a.0.cmp(&b.0));
    let shown = std::env::var("FRC_SHOWN").ok().and_then(|shown| shown.parse().ok()).unwrap_or(25);
    type Class = fn(&Difference) -> bool;
    let classes: [(&str, Class); 4] = [
        ("refused, and not by rustc", |difference| matches!(difference, Difference::Refused(_))),
        ("taken, and not by rustc", |difference| matches!(difference, Difference::Taken)),
        ("another tree", |difference| matches!(difference, Difference::Tree(_))),
        ("other unstable features", |difference| matches!(difference, Difference::Gates(_))),
    ];
    for (name, is_one) in classes {
        let ones = wrong.iter().filter(|(_, difference)| is_one(difference));
        println!("{:8} {name}", ones.clone().count());
        ones.take(shown).for_each(|(file, difference)| println!("  {}: {difference:?}", file.display()));
    }
    let compared: usize = verdicts.values().map(Vec::len).sum::<usize>() + wrong.len() + unread;
    assert_eq!(compared, files.len(), "a file is missing from the count");
    assert!(wrong.is_empty(), "{} files are read differently", wrong.len());
    assert!(verdicts.get(SAME).is_some_and(|files| files.len() * 2 > compared), "too few files say anything");
}

#[test]
fn small_texts_have_the_tree_that_rustc_gives_them() {
    let texts = [
        "fn a<'a>(b: &'a str) -> char { 'c' } struct D(pub (u8), pub(crate) u8);",
        "fn f() { let x = a + b * c - d << 2; x.y.0.1.z(1)?; &&x; -!*y; a..=b; ..; if let A(b) = c { } else { 1; } }",
    ];
    for (edition, _) in EDITIONS {
        with_rustc(edition, || {
            for text in texts {
                let verdict = compare(text, edition).unwrap_or_else(|why| panic!("{edition:?}: {text}\n{why:?}"));
                assert!(matches!(verdict, Verdict::Same(_)), "{edition:?}: {text}\n{verdict:?}");
            }
        });
    }
}

/// What rustc's parser does at places where one could easily do something else. Each of these was once read differently.
/// `true` says that rustc takes the text in the edition of 2021.
#[test]
fn odd_texts_are_read_as_rustc_reads_them() {
    let texts = [
        (true, "fn f(a: Vec<-1>) { |a||b| x; | || | {}; a!()..b..c; a.1.match {}; }"),
        (true, "struct A<const B: u8 = #[c] d, const E: u8 = #[c] -1>(); fn f() { a::<{ #![b] }>() }"),
        (true, "trait A<T>= B; final impl () {} async safe fn f() {}"),
        (true, "impl A { fn a(&self:) {} default fn b() {} default type C = u8; }"),
        (true, "fn f() { match a { ! | b!(), c | ! if d, !, } }"),
        (true, "fn f() -> dyn A where fn(): B, fn() -> u8: C { 'a: { break 'a } }"),
        // Only from the edition of 2024 on.
        (false, "type A = (gen fn(), ());"),
        (false, "use a *;"),
        (false, "impl async A {}"),
        (false, "extern { fn a(const B: u8); }"),
        (false, "impl A { fn a(&self: u8) {} }"),
        (false, "type A = dyn B + as;"),
        (false, "type A = (use<>) + B;"),
        (false, "type A = for<'a> for<'b> B;"),
        (false, "const A: B<C: use<'a>>= 1;"),
        (false, "struct A where &fn(): B;"),
        (false, "fn f() { a.use() }"),
        (false, "fn f() { a.await() }"),
        (false, "fn f() { a--_ }"),
        (false, "fn f() { a--/** a */ a }"),
        (true, "fn f() { a::<b>> c; a::<b>> (::c); a::(b)> ::c; a::<b> >= ::c; }"),
        (false, "fn f() { a::<b>> ::c }"),
        (false, "fn f() { a::<> >> ::b::c }"),
        (true, "impl A<dyn Fn() -> _::b, fn(<_>::c) -> u8> {} type A = dyn Fn() -> [u8]::b;"),
        (false, "type A = &_::b;"),
        (false, "type A = dyn Fn() -> &[u8]::b;"),
        (true, "fn f() { match a { -1x => 2, 1f32 => 3, 1..=1x => 4, 0o7_i8 => 5, 1_0_usize => 6 } }"),
        (true, "fn f() { match a { 0x1f32 | 340282366920938463463374607431768211456 => 7 } }"),
        (false, "fn f() { match a { 1x => 2 } }"),
        (false, "fn f() { match a { 1.1u8 => 2 } }"),
        (false, "fn f() { match a { 0b1f32 => 2 } }"),
        (false, "fn f() { match a { 340282366920938463463374607431768211456u128 => 2 } }"),
        (false, "fn f() { !..{} as u8 }"),
        (false, "fn f() { a as unsafe<> &u8 += b }"),
        (false, "fn f() { match a { b if c as fn() => 1 } }"),
        (false, "fn f() { match a { <b!()>::c, } }"),
        (false, "fn f() { match a { 1, 2 => {} } }"),
        (false, "fn f() { a < b < c }"),
        (false, "fn f() { if (let a = b) {} }"),
        (true, "fn f() { k#offset_of(A, a.0.1.b) + k#offset_of(A, 0.1.2) + k#type_ascribe(1, u8) + k#raw_handle(a) }"),
        (true, "fn f() { k#wrap_binder(#[a] b) + k#unwrap_binder(a, unsafe<'a> &'a u8); let k#deref(a) = b; }"),
        (true, "type A = (k#field_of(A, a), k#field_of(A, B.0), k#field_of(A, 0.1), k#gca(1 + 1));"),
        (true, "fn f() { a - -k#gca(b) }"),
        (false, "fn f() { a--k#gca(b) }"),
        (false, "type A = k#pattern_type(impl 'a is 1..);"),
        (true, "type A = (k#pattern_type(u8 is 1.. | (..=9)), k#pattern_type(*const u8 is !null));"),
    ];
    let mut wrong = Vec::new();
    for (edition, _) in EDITIONS {
        with_rustc(edition, || {
            for (is_taken, text) in texts {
                let verdict = compare(text, edition);
                let is_right = match verdict {
                    Ok(_) if edition != Edition::E2021 => true,
                    Ok(Verdict::Same(_)) => is_taken,
                    Ok(Verdict::Rejected) => !is_taken,
                    // Whatever is wrong with such a word in it is left to rustc.
                    Ok(Verdict::UnknownAndRejected) => !is_taken && text.contains("k#"),
                    _ => false,
                };
                if !is_right {
                    wrong.push(format!("{edition:?}: {text}: {verdict:?}"));
                }
            }
            for text in [
                "impl A for .. {}",
                "reuse a::b;",
                "fn f() { while (let 2 = .. .match {}) {} }",
                "extern { pub (in b) extern \"C\" k#fn a(b: _); }",
            ] {
                let verdict = compare(text, edition);
                let is_no_token = edition < Edition::E2021 && text.contains("k#");
                let is_right = match verdict {
                    Ok(Verdict::Unknown) => !is_no_token,
                    Ok(Verdict::Rejected) => is_no_token,
                    _ => false,
                };
                if !is_right {
                    wrong.push(format!("{edition:?}: {text}: {verdict:?}, and it should be left to rustc"));
                }
            }
        });
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Random programs, half of them wrong: both take or reject the same ones, and what both take has the same tree.
#[test]
fn random_programs_are_read_as_rustc_reads_them() {
    const EACH: usize = 10_000;
    let number = |name: &str| std::env::var(name).ok().and_then(|number| number.parse::<usize>().ok());
    let count = number("FRC_PROGRAMS").unwrap_or(40_000);
    let seed = number("FRC_SEED").unwrap_or(0x5eed);
    println!("FRC_SEED={seed} FRC_PROGRAMS={count}");
    let verdicts: Mutex<BTreeMap<&str, usize>> = Mutex::default();
    let wrong: Mutex<Vec<(String, Edition, Difference)>> = Mutex::default();
    let parts: Vec<usize> = (0..count.div_ceil(EACH)).collect();
    for_each(&parts, |&part| {
        let (edition, _) = EDITIONS[part % EDITIONS.len()];
        let mut programs = random::Programs::new((seed + part) as u64);
        let (mut found, mut differences) = (BTreeMap::new(), Vec::new());
        // rustc keeps every name it has seen for as long as its session lasts.
        with_rustc(edition, || {
            for _ in 0..EACH.min(count - part * EACH) {
                let program = programs.program();
                let name = match compare_safely(&program, edition) {
                    Ok(Verdict::Same(_)) => SAME,
                    Ok(Verdict::Rejected) => "rejected by both",
                    Ok(Verdict::Unknown) => "left to rustc",
                    Ok(Verdict::UnknownAndRejected) => "left to rustc, which rejects them",
                    Ok(Verdict::Fault) => "left to rustc by our lexer",
                    Err(difference) => {
                        differences.push(shortened(&program, edition, difference));
                        "read differently"
                    }
                };
                *found.entry(name).or_insert(0) += 1;
            }
        });
        found.into_iter().for_each(|(name, count)| *verdicts.lock().unwrap().entry(name).or_default() += count);
        wrong.lock().unwrap().extend(differences.into_iter().map(|(program, why)| (program, edition, why)));
    });
    let (verdicts, mut wrong) = (verdicts.into_inner().unwrap(), wrong.into_inner().unwrap());
    for (name, count) in &verdicts {
        println!("{count:10} {name}");
    }
    wrong.sort_by(|a, b| (a.0.len(), &a.0).cmp(&(b.0.len(), &b.0)));
    wrong.dedup_by(|a, b| a.0 == b.0);
    let shown = number("FRC_SHOWN").unwrap_or(25);
    wrong.iter().take(shown).for_each(|(text, edition, why)| println!("  {edition:?}: {text}\n    {why:?}"));
    assert!(wrong.is_empty(), "{} programs are read differently", wrong.len());
    let of = |name| verdicts.get(name).copied().unwrap_or(0);
    assert!(of(SAME) > count / 5 && of("rejected by both") > count / 5, "they say too little: {verdicts:?}");
}

#[test]
fn random_formats_are_read_as_rustc_reads_them() {
    const EACH: usize = 100_000;
    let number = |name: &str| std::env::var(name).ok().and_then(|number| number.parse::<usize>().ok());
    let count = number("FRC_FORMATS").unwrap_or(1_000_000);
    let seed = number("FRC_SEED").unwrap_or(0x5eed);
    let (wrong, right) = (Mutex::new(Vec::new()), AtomicUsize::new(0));
    let parts: Vec<usize> = (0..count.div_ceil(EACH)).collect();
    for_each(&parts, |&part| {
        // Seeds next to each other would start with the same texts.
        let (differences, with_argument) =
            formats::compare(EACH, ((seed + part) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        wrong.lock().unwrap().extend(differences);
        right.fetch_add(with_argument, Ordering::Relaxed);
    });
    let (mut wrong, right) = (wrong.into_inner().unwrap(), right.into_inner());
    println!("FRC_SEED={seed} FRC_FORMATS={count}: {right} are right and have an argument");
    wrong.sort_by_key(String::len);
    wrong.iter().take(25).for_each(|wrong| println!("  {wrong}"));
    assert!(wrong.is_empty(), "{} formats are read differently", wrong.len());
    assert!(right > count / 20, "they say too little: {right}");
}

/// Leaves out tokens for as long as the same kind of difference remains, so that a person sees what it is about.
fn shortened(program: &str, edition: Edition, difference: Difference) -> (String, Difference) {
    let (mut program, mut difference) = (program.to_owned(), difference);
    loop {
        let starts = lex::lex(&Text::from_str(&program), edition).starts;
        let shorter = starts.windows(2).find_map(|ends| {
            let without = format!("{} {}", &program[..ends[0] as usize], &program[ends[1] as usize..]);
            let still = compare_safely(&without, edition).err()?;
            (discriminant(&still) == discriminant(&difference)).then_some((without, still))
        });
        match shorter {
            Some(shorter) => (program, difference) = shorter,
            None => return (program.split_whitespace().collect::<Vec<_>>().join(" "), difference),
        }
    }
}

/// Makes one mistake in a node.
type Change = fn(&mut Node);

const PLANTED: &str =
    "pub(crate) fn a<T: B + 'c>(d: &mut T) -> u8 { let e = f(1)?; if let G { h, .. } = e { h.i::<u8>() }
    else { j! { } } } impl<K> L for M<K, 3> where K: N { type O = [K; 2]; } #[p] enum Q { R(u8), S { t: U } = -1 }";

/// The comparison says something only if it sees a mistake in each node.
#[test]
fn a_planted_mistake_in_a_node_is_noticed() {
    let edition = Edition::E2021;
    with_rustc(edition, || {
        let text = Text::from_str(PLANTED);
        let tokens = lex::lex(&text, edition);
        let ours = parse::file(&text, &tokens, edition, true).unwrap().nodes;
        let (theirs, _) = theirs(PLANTED, Some(&tokens)).expect("rustc takes it");
        let is_noticed = |ours: &[Node]| first_difference(&text, &tokens, ours, &theirs).is_some();
        assert!(!is_noticed(&ours));
        let changes: [Change; 5] = [
            |node| node.kind = if node.kind == NodeKind::Paren { NodeKind::Tuple } else { NodeKind::Paren },
            |node| node.flags ^= 1 << 7,
            |node| node.token += 1,
            |node| node.count += 1,
            |node| node.size += 1,
        ];
        for at in 0..ours.len() {
            for (what, change) in changes.iter().enumerate() {
                let mut changed = ours.clone();
                change(&mut changed[at]);
                assert!(is_noticed(&changed), "change {what} of node {at}");
            }
            let mut changed = ours.clone();
            changed.remove(at);
            assert!(is_noticed(&changed), "without node {at}");
        }
    });
}

/// Without one of its tokens, a text is another tree or none. So no token of it can be read wrongly without a trace.
#[test]
fn each_token_makes_a_difference() {
    let edition = Edition::E2021;
    // Other tokens have other numbers, but they stand in the same place.
    let nodes = |source: &str| {
        let text = Text::from_str(source);
        let tokens = lex::lex(&text, edition);
        let tree = parse::file(&text, &tokens, edition, true).ok()?;
        let start = |node: &Node| tokens.starts[node.token as usize];
        let nodes = tree.nodes.iter().map(|node| (node.kind, node.flags, node.count, start(node), node.size));
        Some(nodes.collect::<Vec<_>>())
    };
    let whole = nodes(PLANTED).unwrap();
    let tokens = lex::lex(&Text::from_str(PLANTED), edition);
    let mut trees = 0;
    for at in 0..tokens.list.len() as u32 - 1 {
        let place = tokens.place(at);
        let changed = [&PLANTED[..place.start], &" ".repeat(place.len()), &PLANTED[place.end..]].concat();
        let nodes = nodes(&changed);
        trees += usize::from(nodes.is_some());
        assert_ne!(nodes.as_ref(), Some(&whole), "without {:?}", &PLANTED[place]);
    }
    assert!(trees > 10, "only {trees} are syntax");
}
