//! `#[test]`, `#[bench]` and the `main` that runs them.
//!
//! After `rustc_builtin_macros/src/test.rs` and `rustc_builtin_macros/src/test_harness.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::collections::HashMap;
use std::sync::Arc;

use super::super::{Crate, Left, Others};
use super::{Native, Written, says, unknown};
use crate::files::Directory;
use crate::hygiene::{Context, Expansion, Transparency};
use crate::literal;
use crate::macros::bare;
use crate::names::ModuleId;
use crate::parse::Slot;
use crate::piece::{Call, Called, Piece, Spot, Told};
use crate::token::{Kind, Mark, Spacing, Token};
use crate::tree::{ASYNC, GEN, Node, NodeKind, UNSAFE, children};

/// A function with `#[test]` or `#[bench]`.
pub(in crate::expand) struct Test {
    /// The call of the attribute.
    by: Expansion,
    name: String,
    /// The name of the value that describes it, as it is written.
    value: (Token, u32, Mark),
}

impl<W: Others> Crate<'_, W> {
    /// `#[test] fn f() { … }`, and before it a value for the harness. The name of the test and the place where it stands are
    /// not written yet, and neither are attributes that say nothing about names.
    pub(super) fn test(&mut self, call: &Call, by: Expansion, is_bench: bool) -> Result<Piece, Left> {
        let &Called::Attribute { node, .. } = &call.what else { unreachable!("it is one") };
        let held = self.hold(call.input);
        let on = self.input(&held, call.input);
        let item = on.nodes[node];
        if item.kind != NodeKind::Fn || !matches!(call.spot, Spot::Items | Spot::Statements) {
            return Err(unknown(&Native::Test { is_bench }));
        }
        if !self.rules.is_test {
            return Ok(Piece::default());
        }
        let mut parameters = 0;
        let (mut is_right, mut has_output) = (true, false);
        for child in children(on.nodes, node) {
            let Node { kind, size, .. } = on.nodes[child];
            match kind {
                NodeKind::Generics => {
                    let is_lifetime = |child: usize| on.nodes[child].kind == NodeKind::LifetimeParam;
                    is_right &= is_bench || children(on.nodes, child).all(is_lifetime);
                }
                NodeKind::Param | NodeKind::SelfParam => parameters += 1,
                NodeKind::Output => has_output = size != 2 || on.nodes[child + 1].kind != NodeKind::TupleType,
                _ => {}
            }
        }
        is_right &= parameters == u32::from(is_bench) && !says(&on, node, "naked");
        is_right &= is_bench || !item.has(UNSAFE | ASYNC | GEN) && !(has_output && says(&on, node, "should_panic"));
        if !is_right {
            return Err(unknown(&Native::Test { is_bench }));
        }
        let mut said = [None, None];
        self.walk(call.input, call, false, |walk, on| {
            said = [walk.said_by(on, node, "ignore")?, walk.said_by(on, node, "should_panic")?];
            Ok(())
        })?;
        let on = self.input(&held, call.input);
        let is_message = |group: u32| {
            let kind = |at: u32| on.tokens.list[at as usize].kind;
            let value = group + 3;
            let is_group = kind(value) == Kind::OpenGroup;
            let behind = if is_group { on.tokens.partner(value) + 1 } else { value + 1 };
            on.tokens.text(group + 1) == "expected"
                && kind(group + 2) == Kind::Eq
                && literal::string(on.tokens, value + u32::from(is_group)).is_some()
                && behind + u32::from(kind(behind) == Kind::Comma) == on.tokens.partner(group)
        };
        let is_right = matches!(said[0], None | Some(Told::Nothing | Told::Text(_)))
            && match said[1] {
                Some(Told::Group(group)) => is_message(group),
                Some(Told::Other) => false,
                _ => true,
            };
        if !is_right {
            return Err(unknown(&Native::Test { is_bench }));
        }
        let text = self.description(is_bench, said);
        let (token, start, mark) = self.name_of(&on, item.token);
        let name = bare(on.tokens.text(item.token)).to_owned();
        let mut written = Written::new(self, by, call.input);
        // The value has the name of the function, but nobody else can use it. The first `$` stands for it.
        let value = (token, start, Mark::new(written.own, mark.edition(), Spacing::Alone));
        if call.spot == Spot::Items {
            written.on.tests.push(Test { by, name, value });
        }
        let mut next = value.2;
        written.text(&text, |tokens| tokens.push(token, start, std::mem::replace(&mut next, mark)));
        let tokens = written.end();
        let slot = call.spot.slot().expect("items can stand there");
        let made = self.parse(tokens, slot, call, by)?;
        self.again_with(call, by, [Some(made), None])
    }

    /// What the harness gets to know. `said` is what `#[ignore]` and `#[should_panic]` say.
    fn description(&self, is_bench: bool, [ignore, should_panic]: [Option<Told>; 2]) -> String {
        let function = if is_bench {
            "test::StaticBenchFn(|__bench| test::assert_test_result($(__bench)))"
        } else {
            "test::StaticTestFn(|| test::assert_test_result($()))"
        };
        let message = match &ignore {
            Some(Told::Text(text)) => format!("$crate::option::Option::Some({text:?})"),
            _ => "$crate::option::Option::None".to_owned(),
        };
        let should_panic = match should_panic {
            None => "No",
            Some(Told::Nothing) => "Yes",
            // The text is not written yet.
            Some(_) => "YesWithMessage(\"\")",
        };
        let root = self.files.list[0].path.parent();
        let is_in = |name| root.is_some_and(|root| root.ends_with(name));
        let kind = match () {
            () if is_in("src") => "UnitTest",
            () if is_in("tests") => "IntegrationTest",
            () => "Unknown",
        };
        format!(
            "extern crate test;
            pub static $: test::TestDescAndFn = test::TestDescAndFn {{
                desc: test::TestDesc {{
                    name: test::StaticTestName(\"\"), ignore: {}, ignore_message: {message},
                    source_file: \"\", start_line: 0, start_col: 0, end_line: 0, end_col: 0,
                    compile_fail: false, no_run: false,
                    should_panic: test::ShouldPanic::{should_panic}, test_type: test::TestType::{kind},
                }},
                testfn: {function},
            }};",
            ignore.is_some()
        )
    }

    /// Adds `main` for a test build, which stands behind all else.
    pub(in crate::expand) fn harness(&mut self, input: u32, directory: Arc<Directory>) -> Result<(), Left> {
        let mut tests = Vec::new();
        for Test { by, name, value } in std::mem::take(&mut self.tests) {
            let module = self.names.start(by).module;
            // One that stands in a function cannot be named.
            let Some(around) = self.names.modules_around(module) else { continue };
            let mut path: Vec<&str> = around.into_iter().map(|def| bare(self.text_of(def.number))).collect();
            path.push(&name);
            tests.push((path.join("::"), module, value));
        }
        tests.sort_by(|one, other| one.0.cmp(&other.0));
        // It names the value of a test as if it stood in the module of the test.
        let mut homes = HashMap::new();
        let mut names = Vec::new();
        for (_, module, (token, start, mark)) in tests {
            let home = *homes.entry(module).or_insert_with(|| self.of_compiler(module));
            let context = self.names.contexts.hygiene.apply(mark.context(), home, Transparency::Opaque);
            names.push((token, start, Mark::new(context, mark.edition(), Spacing::Alone)));
        }
        let list = "&$, ".repeat(names.len());
        let main = if self.rules.aborts_tests { "test_main_env_args_abort" } else { "test_main_env_args" };
        let text = format!("extern crate test; pub fn main() -> test::ExitCode {{ test::{main}(&[{list}]) }}");
        let by = self.of_compiler(ModuleId::EMPTY);
        let mut names = names.into_iter();
        let mut written = Written::new(self, by, input);
        written.text(&text, |tokens| {
            let (token, start, mark) = names.next().expect("there is a `$` for each");
            tokens.push(token, start, mark);
        });
        let tokens = written.end();
        let site = Call {
            what: Called::Bang { group: 0 },
            spot: Spot::Items,
            path: 0..0,
            writers: [Context::ROOT; 2],
            input,
            directory,
            is_in_block: false,
        };
        let text = self.parse(tokens, Slot::Items, &site, by)?;
        let piece = self.walk(text, &site, false, |walk, on| walk.made(on, Spot::Items))?;
        self.take(piece, Expansion::ROOT, 0)?;
        self.names.resolve_imports();
        Ok(())
    }
}
