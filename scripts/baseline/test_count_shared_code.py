"""Tests of count_shared_code.py. Run: python3 -m unittest discover scripts/baseline"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import count_shared_code as shared  # noqa: E402

# Symbols of the generic functions `one::f` and `one::g`, made for u32 (m), i32 (l) and f32 (f) by the crates `one` and `two`.
F = "_RINvCs1_3one1f{}ECs{}_3{}"
G = "_RINvCs1_3one1g{}ECs{}_3{}"


def function(symbol, *lines, sort="i32"):
    body = "".join(f"  {line}\n" for line in lines)
    return f"; {symbol}\n; Function Attrs: uwtable\ndefine internal {sort} @{symbol}({sort} %x) #0 {{\nstart:\n{body}  ret {sort} %x\n}}\n\n"


def call(symbol, result="%y", sort="i32"):
    return f"{result} = call {sort} @{symbol}({sort} %x), !range !1"


class Symbols(unittest.TestCase):
    def split(self, symbol):
        return shared.Symbol(symbol).split()

    def test_the_instantiating_crate_is_no_part_of_the_identity(self):
        ours, theirs = self.split(F.format("m", 1, "one")), self.split(F.format("m", 2, "two"))
        self.assertEqual(ours, theirs)
        self.assertEqual(ours[0], "_RINvCs1_3one1fmE")

    def test_types_are_part_of_the_identity_but_not_of_the_item(self):
        a, b = self.split(F.format("m", 1, "one")), self.split(F.format("l", 1, "one"))
        self.assertNotEqual(a[0], b[0])
        self.assertEqual(a[1], b[1])
        self.assertNotEqual(a[1], self.split(G.format("m", 1, "one"))[1])

    def test_symbols_seen_in_ripgrep(self):
        # A constructor, whose name is empty, and references back into the symbol.
        whole = "_RNcNtNtNtCs2gp6p4AF4gs_10serde_json5value5Value6Number0"
        self.assertEqual(self.split(whole)[0], whole)
        found = self.split("_RINvMNtCs4Wnssr6e0QF_4core5sliceSh12strip_prefixBu_ECse0XuyDS9Cev_6ignore")
        self.assertEqual(found[0], "_RINvMNtCs4Wnssr6e0QF_4core5sliceSh12strip_prefixBu_E")
        self.assertTrue(found[1].endswith("impl >::vstrip_prefix"), found[1])


def shared_read(text):
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "crate.ll")
        with open(path, "w") as f:
            f.write("\n" + text + "\nattributes #0 = { uwtable }\n!1 = !{i32 0, i32 9}\n!2 = !{i32 0, i32 9}\n!3 = !{i32 0, i32 8}\n")
        return shared.read(path)


class Sharing(unittest.TestCase):
    def count(self, *crates):
        """Numbers of functions: generated, for different types, same generic code, outside of cycles, any equal code."""
        c = shared.Count(shared_read(text) for text in crates)
        return [c.copies, len(c.functions), *(c.left(found)[0] for found in (c.same_item, c.same_item_no_cycles, c.any_item))]

    def test_the_same_function_in_two_crates(self):
        one, two = (function(F.format("m", n, name)) for n, name in ((1, "one"), (2, "two")))
        self.assertEqual(self.count(one, two), [2, 1, 1, 1, 1])

    def test_linkage_is_no_difference(self):
        one, two = (function(F.format("m", n, name)) for n, name in ((1, "one"), (2, "two")))
        two = two.replace("define internal", "define hidden")
        self.assertEqual(shared.Count([shared_read(one), shared_read(two)]).differing, 0)

    def test_a_file_that_holds_other_crates_again_is_refused(self):
        # As with link-time optimization: the second copy was changed.
        with self.assertRaisesRegex(ValueError, "1 of 1 exact repeats"):
            self.count(function(F.format("m", 1, "one")), function(F.format("m", 2, "two"), "%y = add i32 %x, 1"))

    def test_other_types_with_the_same_code(self):
        u32, i32, f32 = (F.format(t, 1, "one") for t in "mlf")
        self.assertEqual(self.count(function(u32) + function(i32)), [2, 2, 1, 1, 1])
        self.assertEqual(self.count(function(u32) + function(f32, sort="float")), [2, 2, 2, 2, 2])

    def test_a_difference_two_calls_down_keeps_callers_apart(self):
        def chain(kind, last):
            f, g = F.format(kind, 1, "one"), G.format(kind, 1, "one")
            return function(f, call(g)) + function(g, call(last))
        self.assertEqual(self.count(chain("m", "same") + chain("l", "same")), [4, 4, 2, 2, 2])
        self.assertEqual(self.count(chain("m", "this") + chain("l", "that")), [4, 4, 4, 4, 4])

    def test_a_different_constant_keeps_functions_apart(self):
        def pair(contents):
            text = f"@alloc_a = private unnamed_addr constant [1 x i8] c\"a\", align 1\n@alloc_b = private unnamed_addr constant {contents}, align 1\n"
            return text + "".join(function(F.format(t, 1, "one"), f"%p = load i8, ptr @alloc_{name}") for t, name in ("ma", "lb"))
        self.assertEqual(self.count(pair('[1 x i8] c"a"')), [2, 2, 1, 1, 1])
        self.assertEqual(self.count(pair('[1 x i8] c"b"')), [2, 2, 2, 2, 2])

    def test_metadata_counts_by_content(self):
        def pair(number):
            u32, i32 = (F.format(t, 1, "one") for t in "ml")
            return function(u32, "%y = load i32, ptr %x, !range !1") + function(i32, f"%y = load i32, ptr %x, !range !{number}")
        self.assertEqual(self.count(pair(2)), [2, 2, 1, 1, 1])
        self.assertEqual(self.count(pair(3)), [2, 2, 2, 2, 2])

    def test_functions_that_call_each_other(self):
        def circle(kind):
            f, g = F.format(kind, 1, "one"), G.format(kind, 1, "one")
            return function(f, call(g)) + function(g, call(f))
        # Each only calls the other, so in the end there is one function that calls itself.
        self.assertEqual(self.count(circle("m") + circle("l")), [4, 4, 2, 4, 1])

    def test_members_of_cycles(self):
        # 0 calls itself, 1 and 2 call each other and 2 also itself, 3 only calls into a cycle.
        found = shared.cycles([[0], [2], [1, 2], [1]])
        self.assertEqual(sorted(found), [0, 1, 2])
        self.assertEqual(found[1], found[2])
        self.assertNotEqual(found[0], found[1])

    def test_one_body_for_many_layouts(self):
        def bodies(*texts):
            c = shared.Count([shared_read("".join(texts))])
            return c.left(c.any_item)[0], c.left(c.one_body)[0]
        u32, f32 = (F.format(t, 1, "one") for t in "mf")
        drops = ["_RINvNtCs4_4core3ptr9drop_glue" + t + "E" for t in "mf"]
        self.assertEqual(bodies(function(u32, "%p = alloca i32, align 4"), function(f32, "%p = alloca i8, align 1", sort="float")), (2, 1))
        self.assertEqual(bodies(function(u32, call(drops[0])), function(f32, call(drops[1]))), (2, 1))
        # Which other function is called decides, and the drop code itself needs one body per type.
        self.assertEqual(bodies(function(u32, call("this")), function(f32, call("that"))), (2, 2))
        self.assertEqual(bodies(function(drops[0], "%y = add i32 %x, 1"), function(drops[1])), (2, 2))

    def test_other_items_with_the_same_code(self):
        self.assertEqual(self.count(function(F.format("m", 1, "one")) + function(G.format("m", 1, "one"))), [2, 2, 2, 2, 1])


if __name__ == "__main__":
    unittest.main()
