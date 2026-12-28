"""Tests of compare_names.py. Run: python3 -m unittest discover scripts/baseline"""
import os
import pathlib
import struct
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compare_names import best, load, report  # noqa: E402

COLUMNS = ("process", "files", "bytes", "tokens", "items", "faults", "macro_files", "macro_file_bytes", "macro_input_bytes", "first_read", "first_lex",
           "first_items", "fastest_read", "fastest_lex", "fastest_items", "rustc_root_to_expanded")


def profile(*events):
    """A self-profile with these events, each (name, start, end) and in the order in which they end."""
    names = sorted({name for name, _, _ in events})
    strings, index, records = b"", b"MMPI" + (9).to_bytes(4, "little"), b"MMPE" + (9).to_bytes(4, "little")
    for number, name in enumerate(names, 1):
        index += struct.pack("<QQ", number, len(strings))
        strings += name.encode() + b"\xff"
    for name, start, end in events:
        number = names.index(name) + 1
        records += struct.pack("<QQIIII", number, number, 0, start, end, 0)
    pages = b"".join(struct.pack("<BI", kind, len(data)) + data for kind, data in ((0, records), (1, strings), (2, index)))
    return b"MMPD" + (9).to_bytes(4, "little") + pages


def record(run, process, times, events, key="a-1"):
    (run / "target/debug/deps").mkdir(parents=True, exist_ok=True)
    (run / "profiles").mkdir(exist_ok=True)
    values = [process, 2, 1000, 200, 20, 0, 1, 250, 100, *times, 9]
    (run / f"target/debug/deps/{key}.names").write_text("\t".join(("crate", *COLUMNS)) + "\n" + "\t".join(map(str, ("a", *values))) + "\n")
    if events is not None:
        (run / f"profiles/a-{process:07}.mm_profdata").write_bytes(profile(*events))


class Names(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.run = pathlib.Path(folder.name)

    def test_rustc_is_charged_without_what_the_two_steps_call(self):
        # A procedural macro runs for 300 of the 1000 of expand_crate, and the profile holds other work as well.
        events = [("parse_crate", 0, 100), ("expand_proc_macro", 300, 600), ("expand_crate", 200, 1200), ("typeck", 1200, 9000)]
        record(self.run, 77, (10, 20, 10, 5, 10, 5), events)
        unit = load(self.run)["a-1"]
        self.assertEqual(unit["rustc"], 100 + 700)
        text = "\n".join(report({"a-1": unit}))
        self.assertIn("1 files (50.0%) call macros where items stand. They have 25.0% of the bytes, and the calls themselves 10.0%", text)
        self.assertIn("first round: 0.00 ms", text)
        self.assertIn("takes 20.0 times", text)
        self.assertIn("takes 40.0 times", text)

    def test_the_best_of_several_runs_counts_on_both_sides(self):
        one = {"rustc": 100, "first_read": 1, "first_lex": 9, "first_items": 1, "fastest_read": 1, "fastest_lex": 5, "fastest_items": 1}
        two = {"rustc": 90, "first_read": 2, "first_lex": 4, "first_items": 2, "fastest_read": 1, "fastest_lex": 7, "fastest_items": 1}
        self.assertEqual(best([{"a": one}, {"a": two, "b": one}]),
                         {"a": {"rustc": 90, "first_read": 2, "first_lex": 4, "first_items": 2, "fastest_read": 1, "fastest_lex": 5, "fastest_items": 1}, "b": one})

    def test_a_compilation_without_a_profile_is_no_result(self):
        record(self.run, 78, (1,) * 6, None)
        with self.assertRaises(LookupError):
            load(self.run)


if __name__ == "__main__":
    unittest.main()
