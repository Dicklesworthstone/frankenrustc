"""Tests of compare_generators.py. Run: python3 -m unittest discover scripts/baseline"""
import json
import os
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compare_generators  # noqa: E402


class Charged(unittest.TestCase):
    def test_only_code_generation_counts(self):
        for activity in ("codegen_module", "LLVM_module_codegen_emit_obj", "LLVM_module_optimize", "Register allocation", "write object file"):
            self.assertTrue(compare_generators.is_code(activity), activity)
        for activity in ("typeck_root", "mir_borrowck", "optimized_mir", "run_linker", "symbol_name", "fn_abi_of_instance", "generate_crate_metadata"):
            self.assertFalse(compare_generators.is_code(activity), activity)

    def test_build_scripts_and_macros_are_left_out(self):
        """The profile counts elapsed time. The process needed half of that in CPU time, so everything is halved."""
        with tempfile.TemporaryDirectory() as folder:
            for name, target in (("library", "x86_64-unknown-linux-gnu"), ("macros", None)):
                with open(os.path.join(folder, name + ".json"), "w") as f:
                    json.dump({"target": target, "cpu": 5.0, "work": {"typeck_root": 6.0, "codegen_module": 4.0}}, f)
            self.assertEqual(compare_generators.code_time(folder), {"codegen_module": 2.0})

    def test_sizes(self):
        """Declarations and data are no code, and readelf writes large sizes in hexadecimal."""
        printed = ("   Num:    Value          Size Type    Bind   Vis      Ndx Name\n"
                   "     1: 0000000000000000    17 FUNC    GLOBAL DEFAULT    1 one\n"
                   "     2: 0000000000000000 0x186a0 FUNC  LOCAL  DEFAULT    2 large\n"
                   "     3: 0000000000000000     0 FUNC    GLOBAL DEFAULT  UND elsewhere\n"
                   "     4: 0000000000000000     8 OBJECT  GLOBAL DEFAULT    3 data\n")
        with mock.patch("subprocess.run", return_value=mock.Mock(stdout=printed)):
            self.assertEqual(compare_generators.sizes(["a.o"]), {"one": 17, "large": 100000})


if __name__ == "__main__":
    unittest.main()
