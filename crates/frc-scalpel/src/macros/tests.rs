//! Small macros. That real ones are as in rustc is tested in `crates/frc-igor`.

use std::sync::Arc;

use super::*;
use crate::hygiene::ExpansionData;
use crate::lex::lex;
use crate::text::Text;
use crate::token::Source;

/// What the macro with these rules makes of each call.
fn all(rules: &str, edition: Edition, calls: &[&str]) -> Vec<String> {
    let mut files: Vec<Source> = Vec::new();
    let mut from = 0;
    for text in std::iter::once(rules).chain(calls.iter().copied()) {
        files.push((from, Arc::new(Text::from_str(text))));
        from += text.len() as u32 + 1;
    }
    let texts = Texts::All(&files);
    let tokens = |file: usize| {
        let (from, text) = &files[file];
        let mut tokens = lex(text, edition);
        assert_eq!(tokens.faults, []);
        tokens.starts.iter_mut().for_each(|start| *start += *from);
        tokens
    };
    let (mut output, mut hygiene) = (Output::default(), Hygiene::new(edition));
    let definition = tokens(0);
    let definition = Definition {
        tokens: definition.view_in(texts),
        from: 0,
        to: definition.list.len() as u32 - 1,
        edition,
        is_macro_rules: true,
        transparency: Transparency::SemiOpaque,
    };
    let rules = match define(definition, &hygiene) {
        Ok(rules) => rules,
        Err(stop) => return vec![format!("{:?}", stop.why)],
    };
    let mut expander = Expander::default();
    let made = (1..files.len()).map(|file| {
        let tokens = tokens(file);
        let to = tokens.list.len() as u32 - 1;
        let expansion = hygiene.add_expansion(ExpansionData { call: Context::ROOT, edition });
        expander.read(Call { tokens: tokens.view_in(texts), from: 0, to, edition });
        // A second time from the same tokens, because the first one can cut some of them, and once all ways at once.
        let mut made = [false, false, true].map(|only_threads| {
            expander.only_threads = only_threads;
            expander.expand(&rules, texts, expansion, &mut hygiene, &mut output)
        });
        if let [Ok(first), others @ ..] = &mut made {
            let made = output.view(first.tokens.clone(), texts);
            for other in others.iter().flatten() {
                let other = output.view(other.tokens.clone(), texts);
                assert_eq!((made.list, made.marks), (other.list, other.marks), "{}", files[0].1.as_str());
            }
        }
        let [first, others @ ..] = made.map(|made| match made {
            Ok(made) => (Some(made.rule), written(output.view(made.tokens, texts))),
            Err(miss) => (None, format!("{miss:?}")),
        });
        for other in others {
            assert_eq!(first, other, "{} with {}", files[0].1.as_str(), files[file].1.as_str());
        }
        first.1
    });
    made.collect()
}

/// The tokens with spaces in between, and groups as `<Expr …>`.
fn written(tokens: View) -> String {
    let mut words = Vec::new();
    for at in 0..tokens.list.len() as u32 - 1 {
        let token = tokens.list[at as usize];
        match token.kind {
            Kind::OpenGroup => words.push(format!("<{:?}", token.fragment().unwrap())),
            Kind::CloseGroup => words.push(">".into()),
            Kind::DocStr => words.push(format!("{:?}", tokens.text(at))),
            _ if token.kind.is_sign() && token.short == 0 => words.push(format!("{:?}", token.kind)),
            _ if tokens.text(at).is_empty() => words.push(format!("{:?}", token.kind)),
            _ => words.push(tokens.text(at).into()),
        }
        if token.is_open() || token.is_close() {
            assert_eq!(tokens.partner(tokens.partner(at)), at);
        }
    }
    words.join(" ")
}

#[track_caller]
fn assert_made(rules: &str, calls: &[(&str, &str)]) {
    let (calls, wanted): (Vec<&str>, Vec<&str>) = calls.iter().copied().unzip();
    assert_eq!(all(rules, Edition::E2021, &calls), wanted, "{rules}");
}

#[track_caller]
fn assert_wrong(rules: &str) {
    assert_eq!(all(rules, Edition::E2021, &[]), ["Token"], "{rules}");
}

#[test]
fn the_first_rule_that_fits_is_taken() {
    assert_made(
        "() => { none }; (a $x:ident) => { one $x }; ($($x:tt)*) => { [$($x)*] f($($x),*) }",
        &[
            ("", "none"),
            ("a b", "one b"),
            ("a 1", "[ a 1 ] f ( a , 1 )"),
            ("a (b c)", "[ a ( b c ) ] f ( a , ( b c ) )"),
        ],
    );
    assert_made("(a) => { x }; (r#a) => { y }", &[("a", "x"), ("r#a", "y"), ("b", "NoRule"), ("a a", "NoRule")]);
    assert_made("(1 'a \"s\") => {}", &[("1 'a \"s\"", ""), ("1 'a \"t\"", "NoRule"), ("2 'a \"s\"", "NoRule")]);
}

#[test]
fn repetitions_in_repetitions() {
    assert_made(
        "($($name:ident: $($x:expr),*;)+) => { $($name($($x + $name),*))|+ }",
        &[
            (
                "a: 1, 2; b:; c: 3;",
                "a ( <ExprInferred 1 > + a , <ExprInferred 2 > + a ) | b ( ) | \
              c ( <ExprInferred 3 > + c )",
            ),
            ("", "NoRule"),
        ],
    );
    // Both have to be as long.
    assert_made(
        "($($a:ident)* ; $($b:ident)*) => { $($a $b)* }",
        &[("a b; c d", "a c b d"), ("a; c d", "Right { rule: 0 }"), (";", "")],
    );
    assert_made("($($a:ident)*) => { $($a)+ }", &[("a", "a"), ("", "Right { rule: 0 }")]);
    assert_made("($($a:ident)? $($b:literal)*) => { $($a)? $($b)* }", &[("x 1 2", "x <Literal 1 > <Literal 2 >")]);
    assert_made("($($a:ident)*) => { $a }", &[("x", "Right { rule: 0 }")]);
    assert_made("($a:ident) => { $(x)* }", &[("x", "Right { rule: 0 }")]);
    // rustc hangs with the last one.
    assert_made(
        "($($($x:vis),+)*) => {}",
        &[("pub", ""), ("pub, pub", "Ambiguous { rule: 0, token: 1 }"), ("a", "Endless { rule: 0, token: 0 }")],
    );
}

#[test]
fn trees_are_taken_as_a_whole_if_nobody_can_tell() {
    let is_whole = |rules: &str| {
        let text = Text::from_str(rules);
        let tokens = lex(&text, Edition::E2021);
        let definition = Definition {
            tokens: tokens.view(&text),
            from: 0,
            to: tokens.list.len() as u32 - 1,
            edition: Edition::E2021,
            is_macro_rules: true,
            transparency: Transparency::SemiOpaque,
        };
        let rules = define(definition, &Hygiene::new(Edition::E2021)).unwrap();
        rules.steps.iter().any(|step| matches!(step, Step::Start { is_whole: true, .. }))
    };
    for rules in [
        "($($x:tt)*) => {}",
        "($($x:tt)+) => { $($x)* f($($x)+) }",
        "($($a:ident { $($x:tt)* })*) => { $($a($($x)*))* }",
        "($($a:ident { $($x:tt)* })*) => { $(${ignore($x)} $a)* }",
        // Only the brackets have to be as many as the names.
        "($([$($x:tt)*])*; $($a:ident)*) => { $($($x ${ignore($a)})*)* }",
    ] {
        assert!(is_whole(rules), "{rules}");
    }
    for rules in [
        "($($x:tt)?) => { $($x)? }",
        "($($x:tt),*) => { $($x)* }",
        "($($x:tt)* ;) => { $($x)* }",
        "($($x:ident)*) => { $($x)* }",
        "($($x:tt)*) => { $($x),* }",
        "($($x:tt)*) => { $($x)* $(f($x))* }",
        "($($x:tt)*) => { $($x)* ${count($x)} }",
        "($($x:tt)*) => { $(${ignore($x)} y)* }",
        "([$($x:tt)*] $($a:ident)*) => { $($x ${ignore($a)})* }",
    ] {
        assert!(!is_whole(rules), "{rules}");
    }
}

#[test]
fn fragments_end_where_they_end() {
    assert_made(
        "(Vec<$x:ty> $($rest:tt)*) => { $x : $($rest)* }",
        &[
            ("Vec<Vec<u8>> x", "<Ty Vec < u8 > > : x"),
            ("Vec<Vec<Vec<u8>>> x", "<Ty Vec < Vec < u8 >> > : x"),
            ("Vec<Vec<u8>>= x", "NoRule"),
        ],
    );
    assert_made("($a:expr, $b:expr) => { $a * $b }", &[("1 + 1, 2", "<ExprInferred 1 + 1 > * <ExprInferred 2 >")]);
    assert_made(
        "($a:vis $b:ident) => { $a : $b }",
        &[("x", "<Vis > : x"), ("pub(crate) x", "<Vis pub ( crate ) > : x")],
    );
    assert_made("($a:expr) => {}", &[("+", "NoRule"), ("1 +", "Fragment { rule: 0, token: 0 }")]);
    assert_made("($($a:ident)* $b:ident) => {}", &[("a", "Ambiguous { rule: 0, token: 0 }")]);
}

#[test]
fn a_group_is_put_in_once() {
    let rules = "(@ $x:ty) => { $x }; ($x:ty) => { $x }";
    assert_made(rules, &[("@ u8", "<Ty u8 >")]);
}

#[test]
fn documentation_is_an_attribute() {
    assert_made(
        "($(#[$a:meta])* $x:ident) => { $(#[$a])* }; ($(#![doc = $x:tt])*) => { $($x)* }",
        &[("/// a\n#[b] x", "# [ <Meta doc Eq \" a\" > ] # [ <Meta b > ]"), ("//! \"b\"", "\" \\\"b\\\"\"")],
    );
    assert_made("(#[doc = r\" a\"]) => { yes }", &[("/// a", "yes"), ("/// b", "NoRule")]);
    // In a left side it is nothing at all, in a right side it stays what it is.
    assert_made("(/// a\n x) => { /// b\n }", &[("x", "/// b")]);
}

#[test]
fn names_without_a_variable_stay() {
    assert_made("() => { $x $type $r#a $crate::b $ }", &[("", "$ x $ r#type $ a $crate :: b $")]);
}

#[test]
fn special_expressions() {
    assert_made(
        "($($($x:ident)*);*) => { ${count($x)} ${count($x, 1)} $(${ignore($x)} ${index()} ${len()} ${count($x)}),* }",
        &[("a b; c", "3 2 0 2 2 , 1 2 1")],
    );
    assert_made(
        "($a:ident $b:literal) => { ${concat($a, _, $b)} ${concat_str(\"x-\", $a)} $$a }",
        &[("a 1", "a_1 \"x-a\" $ a"), ("a \"b\"", "a_b \"x-a\" $ a"), ("a 1u8", "Right { rule: 0 }")],
    );
    assert_made(
        "($a:ident) => { ${concat(\"ty\", $a)} }",
        &[("pe", "r#type"), ("p", "typ"), ("r#a", "Right { rule: 0 }")],
    );
    for wrong in ["${count(x)}", "${count($x,)}", "${foo($x)}", "${concat($x)}", "${index(1u8)}", "${len() 1}", "$[x]"]
    {
        assert_wrong(&format!("($($x:ident)*) => {{ {wrong} }}"));
    }
}

#[test]
fn wrong_definitions() {
    for rules in [
        "",
        "() = {}",
        "() => x",
        "x => {}",
        "() => {}, () => {}",
        "($x) => {}",
        "($x:foo) => {}",
        "($x:tt $x:tt) => {}",
        "($($x:tt)) => {}",
        "($($x:tt),?) => {}",
        "($()*) => {}",
        "($($x:vis)*) => {}",
        "($($(x)* $(y)?)+) => {}",
        "($$) => {}",
        "($x:expr +) => {}",
        "($x:expr $y:tt) => {}",
        "($(a $x:ty)* b) => {}",
        "($($x:ty $(,)?)+ +) => {}",
        "($x:pat | b) => {}",
        "($x:vis priv) => {}",
    ] {
        assert_wrong(rules);
    }
    for rules in [
        "($x:expr) => {};",
        "($x:expr, $y:expr) => {}",
        "($($x:expr),*) => {}",
        // rustc does not look at the next round if there is no separator.
        "($($x:expr)*) => {}",
        "($(a $x:ty)* ; b) => {}",
        "($x:pat_param | b) => {}",
        "($x:pat if y) => {}",
        "($x:ty { } $y:ty as z) => {}",
        "($x:vis fn) => {}",
        "([$x:ty] $y:tt) => {}",
        "($x:item $y:block $z:stmt; $l:lifetime) => {}",
    ] {
        assert_eq!(all(rules, Edition::E2021, &[]), [""; 0], "{rules}");
    }
    assert_eq!(all("($x:pat | b) => {}", Edition::E2018, &[]), [""; 0]);
}

#[test]
fn what_a_macro_writes_is_its_own() {
    let files = [(0, "($x:ident) => { let y = $x; }"), (100, "y")];
    let files = files.map(|(from, text)| (from, Arc::new(Text::from_str(text))));
    let texts = Texts::All(&files);
    let (mut output, mut hygiene) = (Output::default(), Hygiene::new(Edition::E2024));
    let tokens = lex(&files[0].1, Edition::E2018);
    let definition = Definition {
        tokens: tokens.view_in(texts),
        from: 0,
        to: tokens.list.len() as u32 - 1,
        edition: Edition::E2018,
        is_macro_rules: true,
        transparency: Transparency::SemiOpaque,
    };
    let rules = define(definition, &hygiene).unwrap();
    let mut tokens = lex(&files[1].1, Edition::E2024);
    tokens.starts.iter_mut().for_each(|start| *start += 100);
    let expansion = hygiene.add_expansion(ExpansionData { call: Context::ROOT, edition: Edition::E2018 });
    let mut expander = Expander::default();
    expander.read(Call { tokens: tokens.view_in(texts), from: 0, to: 1, edition: Edition::E2024 });
    let made = expander.expand(&rules, texts, expansion, &mut hygiene, &mut output).unwrap();
    let made = output.view(made.tokens, texts);
    assert_eq!(written(made), "let y = y ;");
    let [own, theirs] = [1, 3].map(|at| made.marks[at]);
    assert_eq!((own.edition(), theirs.edition()), (Edition::E2018, Edition::E2024));
    assert_eq!((own.is_fragment(), theirs.is_fragment()), (false, true));
    assert_eq!(theirs.context(), Context::ROOT);
    assert_ne!(hygiene.of_macro_rules(own.context()), Context::ROOT);
    // For a macro that stands on its own, the name would be hidden.
    assert_eq!(hygiene.of_macros(own.context()), Context::ROOT);
}

/// Numbers that look random (xorshift).
struct Random(u64);

impl Random {
    fn below(&mut self, count: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % count
    }

    fn one<'a>(&mut self, all: &[&'a str]) -> &'a str {
        all[self.below(all.len())]
    }
}

/// A piece of a left side.
#[derive(Clone)]
enum Piece {
    Token(&'static str),
    /// `$x0:tt` and the like.
    Variable(usize, &'static str),
    Group(Vec<Piece>),
    /// With the separator and the sign.
    Repeat(Vec<Piece>, &'static str, &'static str),
}

fn left(random: &mut Random, depth: usize, variables: &mut usize) -> Vec<Piece> {
    let count = 1 + random.below(3);
    let mut pieces = Vec::new();
    for _ in 0..count {
        match random.below(8) {
            0 | 1 => pieces.push(Piece::Token(random.one(&["a", "b", ",", ";", "=>", "1"]))),
            2 | 3 => {
                let takes = random.one(&["tt", "tt", "ident", "expr", "ty", "vis", "literal"]);
                pieces.push(Piece::Variable(*variables, takes));
                *variables += 1;
                if matches!(takes, "expr" | "ty") && random.below(4) > 0 {
                    let ends: &[_] = if takes == "ty" { &[",", "=>", ">", ">"] } else { &[",", ";", "=>"] };
                    pieces.push(Piece::Token(random.one(ends)));
                }
            }
            4 if depth < 3 => pieces.push(Piece::Group(left(random, depth + 1, variables))),
            5..=7 if depth < 3 => {
                let inner = left(random, depth + 1, variables);
                let separator = random.one(&["", "", "", ",", ";", "a"]);
                let often = random.one(if separator.is_empty() { &["*", "*", "+", "?"] } else { &["*", "+"] });
                pieces.push(Piece::Repeat(inner, separator, often));
            }
            _ => {}
        }
    }
    pieces
}

fn count(pieces: &[Piece]) -> usize {
    let one = |piece: &Piece| match piece {
        Piece::Token(_) => 0,
        Piece::Variable(..) => 1,
        Piece::Group(inner) | Piece::Repeat(inner, ..) => count(inner),
    };
    pieces.iter().map(one).sum()
}

/// Another left side that starts like this one.
fn vary(random: &mut Random, pieces: &[Piece], variables: &mut usize) -> Vec<Piece> {
    let mut kept = pieces[..random.below(pieces.len() + 1)].to_vec();
    if random.below(2) == 0
        && let Some(Piece::Group(inner)) = kept.last()
    {
        let inner = inner.clone();
        kept.pop();
        *variables += count(&kept);
        kept.push(Piece::Group(vary(random, &inner, variables)));
    } else {
        *variables += count(&kept);
    }
    kept.extend(left(random, 1, variables));
    kept
}

fn left_text(pieces: &[Piece], text: &mut String) {
    for piece in pieces {
        match piece {
            Piece::Token(token) => *text += token,
            Piece::Variable(number, takes) => *text += &format!("$x{number}:{takes}"),
            Piece::Group(inner) => {
                text.push('(');
                left_text(inner, text);
                text.push(')');
            }
            Piece::Repeat(inner, separator, often) => {
                *text += "$(";
                left_text(inner, text);
                *text += &format!("){separator}{often}");
            }
        }
        text.push(' ');
    }
}

/// Mostly puts each variable where it can stand.
fn right_text(random: &mut Random, pieces: &[Piece], variables: usize, text: &mut String) {
    for piece in pieces {
        match piece {
            Piece::Token(token) if random.below(3) == 0 => *text += token,
            Piece::Token(_) => {}
            Piece::Variable(number, _) => {
                let number = if random.below(40) == 0 { random.below(variables) } else { *number };
                match random.below(30) {
                    0 => *text += &format!("${{count($x{number})}}"),
                    1 => *text += &format!("${{ignore($x{number})}}"),
                    2 => *text += "${index()}",
                    3 => {}
                    _ => *text += &format!("$x{number}"),
                }
            }
            Piece::Group(inner) => {
                text.push('[');
                right_text(random, inner, variables, text);
                text.push(']');
            }
            Piece::Repeat(inner, ..) => {
                *text += "$(";
                right_text(random, inner, variables, text);
                *text += random.one(&[")*", ")*", ")*", "),*", ")+"]);
            }
        }
        text.push(' ');
    }
}

/// A call that fits, or nearly.
fn call_text(random: &mut Random, pieces: &[Piece], text: &mut Vec<&'static str>) {
    for piece in pieces {
        match piece {
            Piece::Token(token) => text.push(token),
            Piece::Variable(_, takes) => match *takes {
                "tt" if random.below(4) == 0 => text.extend(["(", "a", ",", ")"]),
                "tt" => text.push(random.one(&["a", "b", ",", ";", "1", "=>", "+"])),
                "ident" => text.push(random.one(&["a", "b", "c"])),
                "vis" => text.push(random.one(&["", "", "pub", "pub(crate)"])),
                "literal" => text.push(random.one(&["1", "\"a\"", "-1", "true"])),
                "ty" => text.push(random.one(&["a", "u8", "Vec<a>", "Vec<Vec<a>>", "[b; 1]", "&a", "a::b"])),
                _ => text.push(random.one(&["a", "1", "1 + b", "a(b, 1)", "-1", "{ a }", "a::b", "\"a\""])),
            },
            Piece::Group(inner) => {
                text.push("(");
                call_text(random, inner, text);
                text.push(")");
            }
            Piece::Repeat(inner, separator, often) => {
                let count = match *often {
                    "?" => random.below(2),
                    "+" => 1 + random.below(3),
                    _ => random.below(4),
                };
                for round in 0..count {
                    if round > 0 {
                        text.push(separator);
                    }
                    call_text(random, inner, text);
                }
            }
        }
    }
}

/// Following one way as long as there is only one, and going on where the rule before failed, gives what trying all ways of
/// each rule at once gives: [`all`] compares the two. `FRC_ROUNDS` sets how many macros there are, `FRC_SEED` which one
/// comes first. A single one is shown.
#[test]
fn one_way_is_as_good_as_all_at_once() {
    let number = |name: &str, otherwise: u64| std::env::var(name).map_or(otherwise, |text| text.parse().unwrap());
    let (seed, rounds) = (number("FRC_SEED", 1), number("FRC_ROUNDS", 4000));
    let [mut right, mut made, mut no_rule, mut ambiguous, mut other] = [0; 5];
    for round in seed..seed + rounds {
        let mut random = Random(round.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut rules = String::new();
        let mut calls = Vec::new();
        let mut pieces = Vec::new();
        for _ in 0..1 + random.below(4) {
            let mut variables = 0;
            pieces = if random.below(3) > 0 {
                vary(&mut random, &pieces, &mut variables)
            } else {
                left(&mut random, 0, &mut variables)
            };
            rules.push('(');
            left_text(&pieces, &mut rules);
            rules += ") => { ";
            right_text(&mut random, &pieces, variables.max(1), &mut rules);
            rules += "};\n";
            for _ in 0..8 {
                let mut call = Vec::new();
                call_text(&mut random, &pieces, &mut call);
                if random.below(3) == 0 && !call.is_empty() {
                    let at = random.below(call.len());
                    // Brackets have to stay in pairs.
                    if !matches!(call[at], "(" | ")") {
                        call[at] = random.one(&["", "a", ",", ";", "1", "+", "a a", "=>"]);
                    }
                }
                // Some fragments end within a `>>`.
                calls.push(call.join(" ").replace("> >", ">>"));
            }
        }
        let calls: Vec<&str> = calls.iter().map(String::as_str).collect();
        if rounds == 1 {
            println!("{rules}{}", calls.join("\n"));
        }
        let results = all(&rules, Edition::E2021, &calls);
        if results.len() != calls.len() || results.iter().any(|result| result == "Token") {
            continue;
        }
        right += 1;
        for result in results {
            match result.split([' ', '{']).next() {
                Some("NoRule") => no_rule += 1,
                Some("Ambiguous") => ambiguous += 1,
                Some("Fragment" | "Right" | "Unknown" | "Endless") => other += 1,
                _ => made += 1,
            }
        }
    }
    println!(
        "{right} of {rounds} macros are right; {made} calls made, {no_rule} fit no rule, {ambiguous} ambiguous, {other} others"
    );
    assert!(right > rounds / 5 && made > right * 4 && no_rule > right / 4 && ambiguous > right / 20);
}
