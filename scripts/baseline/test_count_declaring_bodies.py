"""Tests of count_declaring_bodies.py. Run: python3 -m unittest discover scripts/baseline"""
import json
import os
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count_declaring_bodies as bodies  # noqa: E402

LIBRARY = """
macro_rules! vec { ($($x:expr),*) => { <[_]>::into_vec(Box::new([$($x),*])) }; }
macro_rules! include { ($file:expr $(,)?) => {{ /* compiler built-in */ }}; }
macro_rules! println { ($($arg:tt)*) => {{ $crate::io::_print(format_args!($($arg)*)); }}; }
macro_rules! format_args { ($fmt:expr) => {{ /* compiler built-in */ }}; }
"""


def count(source, expanded="", library=LIBRARY, others=()):
    """The verdicts on one crate, with a standard library and other crates beside it."""
    with tempfile.TemporaryDirectory() as folder:
        def file(name, text):
            path = os.path.join(folder, name)
            with open(path, "w") as f:
                f.write(text)
            return path
        records = [{"crate": "std", "files": [file("std.rs", library)]},
                   {"crate": "one", "files": [file("one.rs", source)], "expanded": file("expanded.rs", expanded)}]
        records += [{"crate": f"other{i}", "files": [file(f"other{i}.rs", text)]} for i, text in enumerate(others)]
        crates = [bodies.crate(record) for record in records]
        assert not any(unread for *_, unread in crates), crates
        return bodies.Count(crates)


class Rule(unittest.TestCase):
    def why(self, *args, **more):
        return dict(count(*args, **more).why)

    def test_ordinary_bodies_are_clear(self):
        source = """
            /* a comment /* in a comment */ with impl */
            fn a<'a>(x: &'a str) -> char { if !(x == "impl") { println!("{}", vec![1, 2].len()) } 'i' }
            impl T { const fn b(&self) -> Foo<{ N + 1 }> where [(); { N }]: Sized, { r#"macro_rules! "extern" "#; 0..10 } }
            trait U { fn without_body(&self); fn c() {} }"""
        c = count(source)
        self.assertEqual((c.bodies, dict(c.why)), (3, {}))

    def test_every_declaring_word_counts(self):
        for word in bodies.DECLARING:
            self.assertEqual(self.why(f"fn a() {{ #[{word}] static X: u8 = 0; }}"), {"declaring word": 1}, word)
        self.assertEqual(self.why("fn a(used: bool) { let lang = used; f(lang) }"), {})

    def test_attributes_inside_a_body(self):
        proc = "#[proc_macro_attribute] pub fn traced(a: T, b: T) -> T { b }"
        for text in ("#[derive(Debug, Clone)] enum E {}", "#[allow(unused)] let x = 1;", "#[other(derive)] let x = 1;"):
            self.assertEqual(self.why(f"fn a() {{ {text} }}", others=[proc]), {}, text)
        for text in ("#[derive(Debug, Serialize)] enum E {}", "#[cfg_attr(x, derive(serde::Serialize))] enum E {}",
                     "#[log::traced(skip)] fn b() {}"):
            self.assertEqual(self.why(f"fn a() {{ {text} }}", others=[proc]), {"procedural macro": 1}, text)

    def test_an_impl_behind_two_macros(self):
        source = """
            macro_rules! outer { ($t:ident) => { let x = 1; inner!($t) }; }
            macro_rules! inner { () => {}; ($t:ident) => { impl Clone for $t {} }; }
            fn a() { struct Local; outer!(Local); }
            fn b() { println!("{}", 1) }"""
        self.assertEqual(self.why(source), {"macro": 1})
        self.assertEqual(self.why(source.replace("impl Clone for $t {}", "$t")), {})

    def test_macros_that_call_each_other(self):
        circle = "macro_rules! p { () => { q!() }; } macro_rules! q { () => { p!(); %s }; } fn a() { p!() }"
        self.assertEqual(self.why(circle % "1"), {})
        self.assertEqual(self.why(circle % "impl T {}"), {"macro": 1})

    def test_tokens_handed_to_a_macro_belong_to_the_body(self):
        self.assertEqual(self.why("macro_rules! id { ($($t:tt)*) => { $($t)* }; } fn a() { id! { impl T for U {} } }"),
                         {"declaring word": 1})

    def test_macros_nobody_can_look_into(self):
        proc = "#[proc_macro] pub fn sql(input: TokenStream) -> TokenStream { input }"
        self.assertEqual(self.why("fn a() { db::sql!(select) }", others=[proc]), {"procedural macro": 1})
        self.assertEqual(self.why("fn a() { other!() }"), {"unknown macro": 1})
        self.assertEqual(self.why('fn a() { include!("b.rs") }'), {"included file": 1})
        self.assertEqual(self.why("macro_rules! m { ($n:ident) => { $n!() }; } fn a() { m!(b) }"), {"macro": 1})

    def test_a_name_without_a_path_means_the_standard_library(self):
        proc = "#[proc_macro] pub fn vec(input: TokenStream) -> TokenStream { input }"
        self.assertEqual(self.why("fn a() { vec![1]; std::vec![1]; }", others=[proc]), {})
        self.assertEqual(self.why("fn a() { other::vec![1] }", others=[proc]), {"procedural macro": 1})

    def test_input_of_attribute_macros(self):
        proc = "#[proc_macro_attribute] pub fn main(a: T, b: T) -> T { b } #[proc_macro_attribute] pub fn traced(a: T, b: T) -> T { b }"
        c = count("""
            #[tokio::main] async fn a() {}
            #[cfg_attr(feature = "log", traced(skip))] fn b() { impl T for U {} }
            #[traced] impl X { #[inline] fn c() {} fn d() {} }
            #[main] fn e() {}""", others=[proc])
        self.assertEqual(dict(c.why), {"input of an attribute macro": 4})

    def test_bodies_for_tests_are_left_out(self):
        c = count("#[test] fn a() {} #[cfg(test)] mod tests { use super::*; fn b() {} } #[cfg(not(test))] fn c() {}")
        self.assertEqual(c.bodies, 1)


class Truth(unittest.TestCase):
    def test_a_missed_body_is_reported(self):
        expanded = "fn a() { impl Clone for S {} } fn b(x: impl Copy) { fn c() -> impl Copy {} }"
        c = count("fn a() { hidden!() } fn b(x: impl Copy) {}", expanded, LIBRARY + "macro_rules! hidden { () => {}; }")
        self.assertEqual((c.declare["outside"], c.missed), (1, ["one: a"]))
        c = count("fn a() { impl Clone for S {} }", expanded)
        self.assertEqual((c.declare["outside"], c.missed), (1, []))

    def test_a_body_made_by_a_macro_is_not_compared_with_a_written_one(self):
        # As in zerocopy, where `transmute_ref!` puts `impl SizeEq` into such bodies.
        source = "macro_rules! make { ($t:ty, $e:expr) => { impl Valid for $t { fn valid() -> bool { $e } } }; } impl Valid for A { fn valid() {} }"
        c = count(source, "impl Valid for A { fn valid() {} } impl Valid for B { fn valid() { impl SizeEq<A> for B {} } }")
        self.assertEqual((c.missed, c.made_by_macros), ([], ["one: valid"]))

    def test_impls_for_types_of_the_body_itself(self):
        def what(text):
            return bodies.declares(bodies.tokens(text))
        visitor = "struct V<'de> { x: &'de str } impl<'de, F: Fn() -> u8> de::Visitor<'de> for V<'de> where F: Copy { type Value = (); }"
        self.assertEqual(what(visitor), "own")
        self.assertEqual(what("trait Own {} impl Own for u32 {}"), "own")
        self.assertEqual(what("enum E {} impl E {}"), "own")
        self.assertEqual(what("struct V; impl From<V> for super::T {}"), "outside")
        self.assertEqual(what(visitor + "impl T {}"), "outside")
        self.assertEqual(what("let x: Box<dyn Fn() -> u8> = f::<impl_>();"), None)

    def test_with_the_compiler(self):
        source = """
            pub struct Seen;
            macro_rules! outer { ($t:ident) => { let _x = 1; inner!($t); }; }
            macro_rules! inner { ($t:ident) => { impl Clone for $t { fn clone(&self) -> Self { Seen } } }; }
            pub fn plants() { outer!(Seen); }
            pub fn plain() -> usize { vec![1, 2].len() }"""
        with tempfile.TemporaryDirectory() as folder:
            path, out, notes = (os.path.join(folder, name) for name in ("planted.rs", "out", "notes"))
            os.mkdir(out)
            os.mkdir(notes)
            with open(path, "w") as f:
                f.write(source)
            # rustup chooses the compiler by folder.
            subprocess.run([sys.executable, bodies.__file__, "rustc", "--crate-name", "planted", "--crate-type=lib", "--edition=2024",
                            "--cap-lints=allow", "--emit=dep-info,metadata", "-C", "metadata=1", "--out-dir", out, path],
                           cwd=os.path.dirname(bodies.__file__), env={**os.environ, "FRC_SOURCES": notes}, check=True)
            with open(os.path.join(notes, "planted-1.json")) as f:
                planted = bodies.crate(json.load(f))
            library = os.path.join(folder, "library.rs")
            with open(library, "w") as f:
                f.write(LIBRARY)
            c = bodies.Count([bodies.crate({"crate": "std", "files": [library]}), planted])
        self.assertEqual((dict(c.why), c.declare["outside"], c.missed), ({"macro": 1}, 1, []))

    def test_a_crate_built_twice_counts_once(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "one.rs")
            with open(path, "w") as f:
                f.write("fn a(x: A) { x.b(1) } fn c(y: D) { y.e(2) } fn d() { impl T for U {} }")
            library = bodies.crate({"crate": "std", "files": []})
            once, other = (bodies.crate({"crate": name, "files": [path], "expanded": path}) for name in ("one", "other"))
        for crates in ([library, once], [library, once, once]):
            c = bodies.Count(crates)
            self.assertEqual((c.bodies, sum(c.why.values()), c.after, c.repeats), (3, 1, 3, 1))
        # Another crate with the same source does repeat.
        self.assertEqual((bodies.Count([library, once, other]).after, bodies.Count([library, once, other]).repeats), (6, 4))

    def test_equal_up_to_names(self):
        c = count("", "fn a(x: A) { x.b(1) } fn c(y: D) { y.e(2) } fn f(x: A) { x.x(1) }")
        self.assertEqual((c.after, c.repeats), (3, 1))


if __name__ == "__main__":
    unittest.main()
