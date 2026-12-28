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


def record(run, process, times, events, file="deps/a-1", crate="a", size=1000, tokens=200):
    path = run / f"target/debug/{file}.names"
    path.parent.mkdir(parents=True, exist_ok=True)
    (run / "profiles").mkdir(parents=True, exist_ok=True)
    values = [process, 2, size, tokens, 20, 0, 1, 250, 100, *times, 9]
    path.write_text("\t".join(("crate", *COLUMNS)) + "\n" + "\t".join(map(str, (crate, *values))) + "\n")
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
        [unit] = load(self.run).values()
        self.assertEqual(unit["rustc"], 100 + 700)
        text = "\n".join(report({"a": unit}))
        self.assertIn("1 files (50.0%) call macros where items stand. They have 25.0% of the bytes, and the calls themselves 10.0%", text)
        self.assertIn("first round: 0.00 ms", text)
        self.assertIn("takes 20.0 times", text)
        self.assertIn("takes 40.0 times", text)

    def test_the_best_of_several_runs_counts_on_both_sides(self):
        # Cargo's names differ, because the folders do. A build script wrote the time into a file, and all build scripts have the same name.
        for run, times, rustc, size in (("one", (1, 9, 1, 1, 5, 1), 100, 1000), ("two", (2, 4, 2, 1, 7, 1), 90, 999)):
            events = [("parse_crate", 0, rustc), ("expand_crate", rustc, 2 * rustc)]
            record(self.run / run, 1, times, events, f"deps/a-{run}", size=size)
            for process, package in ((2, "b"), (3, "c")):
                record(self.run / run, process, times, events, f"build/{package}-{run}/build_script_build", "build_script_build", 500)
        units = best([load(self.run / "one"), load(self.run / "two")])
        self.assertEqual([(unit["crate"], unit["compilations"], unit["bytes"], unit["rustc"]) for unit in units.values()],
                         [("a", 1, 1000, 180), ("build_script_build", 2, 1000, 360)])
        text = "\n".join(report(units))
        self.assertIn("3 compilations, 6 files, 2000 bytes", text)
        # In the first round the second run was the faster one, in the fastest round the first.
        self.assertIn("rustc takes 22.5 times", text)
        self.assertIn("rustc takes 25.7 times", text)

    def test_runs_that_compiled_something_else_are_no_result(self):
        for run, tokens in (("one", 200), ("two", 201)):
            record(self.run / run, 1, (1,) * 6, [("parse_crate", 0, 9), ("expand_crate", 9, 20)], tokens=tokens)
        with self.assertRaisesRegex(LookupError, "not the same in all runs: a, a"):
            best([load(self.run / "one"), load(self.run / "two")])

    def test_a_compilation_without_a_profile_is_no_result(self):
        record(self.run, 78, (1,) * 6, None)
        with self.assertRaises(LookupError):
            load(self.run)


if __name__ == "__main__":
    unittest.main()
