"""Tests of attribute_work.py. Run: python3 -m unittest discover scripts/baseline"""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from attribute_work import Unit, activities, by_class, class_of, longest, package, stage_of, without_threads  # noqa: E402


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
