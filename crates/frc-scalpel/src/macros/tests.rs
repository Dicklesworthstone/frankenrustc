//! Small macros. That real ones are as in rustc is tested in `crates/frc-igor`.

use super::*;
use crate::hygiene::ExpansionData;
use crate::lex::lex;
use crate::text::Text;

/// What the macro with these rules makes of each call.
fn all(rules: &str, edition: Edition, calls: &[&str]) -> Vec<String> {
    let texts: Vec<Text> = std::iter::once(rules).chain(calls.iter().copied()).map(Text::from_str).collect();
    let mut files = Vec::new();
    let mut from = 0;
    for text in &texts {
        files.push((from, text));
        from += text.len() as u32 + 1;
    }
    let tokens = |file: usize| {
        let (from, text): Source = files[file];
        let mut tokens = lex(text, edition);
        assert_eq!(tokens.faults, []);
        tokens.starts.iter_mut().for_each(|start| *start += from);
        tokens
    };
    let mut output = Output::new(edition);
    let definition = tokens(0);
    let definition = Definition {
        tokens: definition.view(&files),
        from: 0,
        to: definition.list.len() as u32 - 1,
        edition,
        is_macro_rules: true,
        transparency: Transparency::SemiOpaque,
    };
    let rules = match define(definition, &output.hygiene) {
        Ok(rules) => rules,
        Err(stop) => return vec![format!("{:?}", stop.why)],
    };
    let mut expander = Expander::default();
    let made = (1..files.len()).map(|file| {
        let tokens = tokens(file);
        let to = tokens.list.len() as u32 - 1;
        let expansion = output.hygiene.add_expansion(ExpansionData { call: Context::ROOT, edition });
        expander.read(Call { tokens: tokens.view(&files), from: 0, to, edition });
        let first = expander.expand(&rules, &files, expansion, &mut output);
        // A second time from the same tokens, because the first one can cut some of them.
        let made = expander.expand(&rules, &files, expansion, &mut output);
        let text = |made: Result<Made, Miss>| match made {
            Ok(made) => written(output.view(made.tokens, &files)),
            Err(miss) => format!("{miss:?}"),
        };
        assert_eq!(text(first), text(made.clone()));
        text(made)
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
    let text = Text::from_str("($x:ident) => { let y = $x; }");
    let call = Text::from_str("y");
    let files = [(0, &text), (100, &call)];
    let mut output = Output::new(Edition::E2024);
    let tokens = lex(&text, Edition::E2018);
    let definition = Definition {
        tokens: tokens.view(&files),
        from: 0,
        to: tokens.list.len() as u32 - 1,
        edition: Edition::E2018,
        is_macro_rules: true,
        transparency: Transparency::SemiOpaque,
    };
    let rules = define(definition, &output.hygiene).unwrap();
    let mut tokens = lex(&call, Edition::E2024);
    tokens.starts.iter_mut().for_each(|start| *start += 100);
    let expansion = output.hygiene.add_expansion(ExpansionData { call: Context::ROOT, edition: Edition::E2018 });
    let mut expander = Expander::default();
    expander.read(Call { tokens: tokens.view(&files), from: 0, to: 1, edition: Edition::E2024 });
    let made = expander.expand(&rules, &files, expansion, &mut output).unwrap();
    let made = output.view(made.tokens, &files);
    assert_eq!(written(made), "let y = y ;");
    let [own, theirs] = [1, 3].map(|at| made.marks[at]);
    assert_eq!((own.edition(), theirs.edition()), (Edition::E2018, Edition::E2024));
    assert_eq!((own.is_fragment(), theirs.is_fragment()), (false, true));
    assert_eq!(theirs.context(), Context::ROOT);
    assert_ne!(output.hygiene.of_macro_rules(own.context()), Context::ROOT);
    // For a macro that stands on its own, the name would be hidden.
    assert_eq!(output.hygiene.of_macros(own.context()), Context::ROOT);
}
