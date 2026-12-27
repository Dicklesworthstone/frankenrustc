"""Tests of attribute_work.py. Run: python3 -m unittest discover scripts/baseline"""
import os
import struct
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from attribute_work import Unit, activities, by_class, class_of, longest, package, self_times, stage_of, without_threads  # noqa: E402


class Chains(unittest.TestCase):
    """The costs of a unit are names, signatures, outline, check and code."""

    def test_a_diamond(self):
        #      top
        #     /   \
        #  left   right
        #     \   /
        #     base
        top, left, right, base = range(4)
        units = [Unit("top", "bin", [left, right], 1, 0, 0, 10, 100), Unit("left", "lib", [base], 0, 2, 0, 50, 100),
                 Unit("right", "lib", [base], 1, 0, 2, 10, 100), Unit("base", "lib", [], 1, 2, 1, 10, 100)]
        self.assertEqual(longest(units, "names"), (1 + 1 + 1, [base, right, top]))
        self.assertEqual(longest(units, "signatures"), (3 + 2 + 1, [base, left, top]))
        self.assertEqual(longest(units, "outline"), (4 + 3 + 1, [base, right, top]))
        self.assertEqual(longest(units, "check"), (14 + 52 + 11, [base, left, top]))
        self.assertEqual(longest(units, None), (0, []))

    def test_a_macro_needs_the_code_of_everything_below(self):
        app, derive, syn, big = range(4)
        units = [Unit("app", "bin", [derive, big], 1), Unit("derive", "tool", [syn], 0, 0, 1, 2, 4), Unit("syn", "lib", [], 10, 0, 0, 20, 40),
                 Unit("big", "lib", [], 30)]
        # syn's code is ready after 70. The macro could start on syn's outline at 10 and be ready at 17, but it cannot run before.
        self.assertEqual(longest(units), (71, [syn, app]))
        units[derive].code = 100
        self.assertEqual(longest(units), (10 + 103 + 1, [syn, derive, app]))
        self.assertEqual(longest(units, tools=False), (31, [big, app]))

    def test_build_scripts(self):
        app, library, runs, script, other_runs = range(5)
        units = [Unit("app", "bin", [library], 1), Unit("library", "lib", [runs], 2), Unit("runs", "run", [script, other_runs], run=5),
                 Unit("script", "tool", [], 1, 1, 1), Unit("other runs", "run", [], run=7)]
        self.assertEqual(longest(units), (7 + 5 + 2 + 1, [other_runs, runs, library, app]))
        self.assertEqual(longest(units, None), (12, [other_runs, runs]))
        self.assertEqual(longest(units, tools=False), (3, [library, app]))

    def test_a_cycle(self):
        with self.assertRaisesRegex(ValueError, "needs itself"):
            longest([Unit("a", "lib", [1]), Unit("b", "lib", [0])])


class Profiles(unittest.TestCase):
    """The cases and their results are those of the tests in analyzeme/src/analysis.rs of measureme."""

    def times(self, *events):
        """What `self_times` finds for events, each given as kind, activity, thread, start and end."""
        strings, numbers = bytearray(b"MMSD\x09\0\0\0"), {}

        def number(*parts):
            if parts not in numbers:
                encoded = [b"\xfe" + number(part[0]).to_bytes(8, "little") if isinstance(part, tuple) else part.encode() for part in parts]
                numbers[parts] = len(strings) + 100_000_003
                strings.extend(b"".join(encoded) + b"\xff")
            return numbers[parts]

        # Activity 7 has a number that the index translates. All others are addresses. Its name is put together from two parts.
        index = b"MMSI\x09\0\0\0" + struct.pack("<QQ", 7, number(("type",), "_of\x1ean argument") - 100_000_003)
        raw = b"MMES\x09\0\0\0" + b"".join(
            struct.pack("<QQIIII", number(kind), 7 if activity == "type_of" else number(activity), thread, start & 0xFFFFFFFF, end & 0xFFFFFFFF,
                        start >> 32 << 16 | end >> 32) for kind, activity, thread, start, end in events)
        # Every stream comes in several pages.
        return dict(self_times(b"MMPD\x09\0\0\0" + b"".join(
            struct.pack("<BI", tag, len(page)) + page
            for tag, stream in ((0, raw), (1, bytes(strings)), (2, index)) for page in (stream[:50], stream[50:]) if page)))

    def test_nested(self):
        self.assertEqual(self.times(("Query", "q3", 0, 120, 180), ("Query", "q2", 0, 110, 190), ("Query", "q1", 0, 100, 200)),
                         {"q1": 20, "q2": 20, "q3": 60})

    def test_the_same_start_or_end(self):
        self.assertEqual(self.times(("Query", "e1", 0, 100, 200), ("Query", "e4", 0, 200, 220), ("Query", "e3", 0, 200, 250), ("Query", "e2", 0, 200, 300)),
                         {"e1": 100, "e2": 50, "e3": 30, "e4": 20})
        self.assertEqual(self.times(("Query", "e1", 0, 100, 200), ("Query", "e4", 0, 280, 300), ("Query", "e3", 0, 250, 300), ("Query", "e2", 0, 200, 300)),
                         {"e1": 100, "e2": 50, "e3": 30, "e4": 20})

    def test_threads_and_large_times(self):
        late = 5 << 32
        self.assertEqual(self.times(("Query", "e2", 0, late + 20, late + 80), ("GenericActivity", "type_of", 1, late + 30, late + 90),
                                    ("Query", "e1", 1, late, late + 100), ("Query", "e1", 0, late, late + 100)),
                         {"e1": 40 + 40, "e2": 60, "type_of": 60})

    def test_waiting_and_counts(self):
        """Waiting for another thread is not work, neither of the query that waits nor of the one that called it."""
        self.assertEqual(self.times(("QueryBlocked", "q2", 0, 110, 150), ("QueryCacheHitCount", "q3", 0, 12, 2**48 - 2),
                                    ("QueryCacheHit", "q3", 0, 160, 2**48 - 1), ("Query", "q1", 0, 100, 200)), {"q1": 60})

    def test_another_format(self):
        with self.assertRaisesRegex(ValueError, "format 9"):
            self_times(b"MMPD\x0a\0\0\0")


class Names(unittest.TestCase):
    def test_classes(self):
        for name, found in {
                "waiting": "LLVM_passes codegen_crate", "back end": "LLVM_module_optimize codegen_module_perform_lto fn_abi_of_instance_raw",
                "instances": "codegen_select_candidate layout_of resolve_instance_raw needs_drop_raw", "generic MIR passes": "mir_pass_inline optimized_mir",
                "bodies": "mir_borrowck typeck_root evaluate_root_goal_for_proof_tree_raw check_match lint_mod type_of_opaque",
                "item checks": "late_resolve_crate check_well_formed early_lint_checks lower_to_hir coherent_trait compare_impl_item",
                "names": "parse_crate expand_crate finalize_imports crate_name resolver_for_lowering_raw",
                "signatures": "type_of explicit_clauses_of associated_item trait_impls_of resolve_bound_vars",
                "macros": "expand_proc_macro", "metadata": "generate_crate_metadata metadata_decode_entry_type_of", "link": "run_linker link_rlib",
                "incremental": "incr_comp_encode_dep_graph encode_query_results_for drop_dep_graph",
                "other": "something_new"}.items():
            for activity in found.split():
                self.assertEqual(class_of(activity), name, activity)

    def test_waiting_is_not_work(self):
        # The clock counted 4 s of work, and the operating system 2 s of CPU time.
        times = activities({"cpu": 2, "work": {"LLVM_passes": 5e9, "LLVM_module_optimize": 2e9, "LLVM_lto_optimize": 1e9, "type_of": 1e9}})
        self.assertEqual(by_class(times), {"back end": 1.5, "signatures": 0.5})

    def test_stages(self):
        self.assertEqual([stage_of(name, False) for name in ("macros", "other", "metadata", "bodies", "instances", "link")],
                         ["names", "signatures", "outline", "check", "code", "code"])
        self.assertEqual(stage_of("instances", True), "check")

    def test_threads_of_the_project(self):
        self.assertEqual(without_threads(["a.rs", "-Z", "threads=4", "-Zthreads=8", "-Z", "no-codegen", "-O"]),
                         ["a.rs", "-Z", "no-codegen", "-O"])

    def test_packages(self):
        self.assertEqual(package("registry+https://github.com/rust-lang/crates.io-index#cfg-if@1.0.5"), ("cfg-if", "1.0.5"))
        self.assertEqual(package("path+file:///work/ripgrep/crates/matcher#grep-matcher@0.1.8"), ("grep-matcher", "0.1.8"))
        self.assertEqual(package("path+file:///work/ripgrep#15.1.0"), ("ripgrep", "15.1.0"))


if __name__ == "__main__":
    unittest.main()
