"""Tests of compare_goals.py. Run: python3 -m unittest discover -s scripts/baseline"""
import contextlib
import io
import os
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compare_goals  # noqa: E402

HEAD = "one\t100 lines\t10 bodies\t9000\t4000"
# kind, count, rustc, table, rule, shape, empty, full, lookup, environment, trait, goal
ROWS = [
    ("trait", 6, "yes", "yes", "scalar", "ground", 900, 100, 9, "0", "std::marker::Copy", "u8: Copy"),
    ("trait", 1, "maybe", "pass", "-", "open", 500, 200, 9, "0", "std::marker::Send", "?T: Send"),
    ("well-formed", 3, "yes", "pass", "-", "ground", 2100, 100, 0, "0", "-", "Vec<u8> well-formed"),
    # The table knows that `Vec<u8>: IntoIterator` holds. That does not answer what the `Item` is.
    ("projection", 1, "no", "yes", "impl", "ground", 1300, 300, 9, "0", "std::iter::IntoIterator", "Vec<u8>::Item == u16"),
]


class Goals(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = pathlib.Path(folder.name)

    def write(self, *rows):
        (self.folder / "deps").mkdir()
        text = "\n".join([HEAD] + ["\t".join(map(str, row)) for row in rows])
        (self.folder / "deps" / "one-1.goals").write_text(text + "\n")

    def run_it(self):
        out = io.StringIO()
        with mock.patch.object(sys, "argv", ["compare_goals.py", str(self.folder)]), contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            return compare_goals.main(), out.getvalue()

    def test_counts_and_costs(self):
        self.write(*ROWS)
        recorded = compare_goals.Recorded(self.folder)
        # Ten are decided. The table answers six, two repeat a type that is known to be well-formed, and two are left.
        self.assertEqual(compare_goals.shares(recorded.goals), (10, 6, 2, 2))
        # Cached answers: 6 * 100 + 200 + 3 * 100 + 300.
        self.assertEqual(compare_goals.cost(recorded), (5000, 1400, 2600))
        code, text = self.run_it()
        self.assertEqual(code, 0)
        self.assertIn("differs from rustc in 0 of 1 answers", text)
        self.assertIn("100.0% scalar", text)

    def test_one_wrong_answer_is_enough(self):
        self.write(*ROWS, ("trait", 1, "no", "yes", "part", "ground", 1, 1, 1, "0", "std::marker::Send", "&Cell<u8>: Send"))
        code, text = self.run_it()
        self.assertEqual(code, 1)
        self.assertIn("one: rustc no, table yes (part): &Cell<u8>: Send", text)

    def test_an_answer_where_rustc_cannot_decide_is_wrong(self):
        self.write(*ROWS, ("trait", 1, "maybe", "yes", "scalar", "open", 1, 1, 1, "0", "std::clone::Clone", "{integer}: Clone"))
        self.assertEqual(self.run_it()[0], 1)

    def test_nothing_recorded(self):
        self.assertEqual(self.run_it()[0], 2)
        self.write(ROWS[2])
        self.assertEqual(self.run_it()[0], 2)


if __name__ == "__main__":
    unittest.main()
