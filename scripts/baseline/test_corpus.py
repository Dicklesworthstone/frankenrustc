"""Tests of corpus.py. Run: python3 -m unittest discover scripts/baseline"""
import hashlib
import os
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import corpus  # noqa: E402

GOOD = {"name": "a", "corpus": "S", "url": "u", "commit": "0" * 40, "lock": "1" * 64, "suite": False, "packages": 1,
        "lines": 1, "needs": [], "builds": {}}


class Rules(unittest.TestCase):
    def wrong(self, *projects, removed=(), earlier=()):
        return corpus.rules({"project": list(projects), "removed": list(removed)}, earlier)

    def test_a_complete_manifest(self):
        self.assertEqual(self.wrong(GOOD, {**GOOD, "name": "b"}, earlier=["a"]), [])

    def test_incomplete_entries(self):
        self.assertEqual(self.wrong({**GOOD, "commit": "0123abc"}), ["a: commit is not a full digest"])
        self.assertEqual(self.wrong({**GOOD, "corpus": "XL"}), ["a: corpus is not S, M or L"])
        self.assertEqual(self.wrong({**GOOD, "pakages": 3}), ["a: unknown field pakages"])
        self.assertEqual(self.wrong({k: v for k, v in GOOD.items() if k != "lines"}), ["a: no lines"])
        self.assertEqual(self.wrong(GOOD, GOOD), ["a: listed twice"])

    def test_nothing_leaves_without_a_reason(self):
        gone = "b: gone from the manifest, and not under [[removed]]"
        self.assertEqual(self.wrong(GOOD, earlier=["a", "b"]), [gone])
        self.assertEqual(self.wrong(GOOD, earlier=["b"], removed=[{"name": "b"}]), ["b: removed without a reason"])
        self.assertEqual(self.wrong(GOOD, earlier=["b"], removed=[{"name": "b", "reason": "repository deleted"}]), [])

    def test_a_third_from_outside(self):
        suite = [{**GOOD, "name": name, "suite": True} for name in "bcd"]
        self.assertEqual(self.wrong(GOOD, *suite), ["only 1 of 4 projects come from outside the suite"])
        self.assertEqual(self.wrong(GOOD, *suite[:2]), [])


class Checkout(unittest.TestCase):
    def test_changes_are_found(self):
        with tempfile.TemporaryDirectory() as folder:
            def git(*args):
                subprocess.run(["git", "-C", folder, "-c", "user.name=t", "-c", "user.email=t@t", *args], check=True)

            def write(name, text):
                with open(os.path.join(folder, name), "w") as f:
                    f.write(text)

            git("init", "-q")
            write("Cargo.lock", "version = 4\n")
            write("a.rs", "")
            git("add", ".")
            git("commit", "-q", "-m", "a")
            project = {**GOOD, "commit": corpus.git(folder, "rev-parse", "HEAD").strip(),
                       "lock": hashlib.sha256(b"version = 4\n").hexdigest()}
            self.assertEqual(corpus.differences(project, folder), [])
            write("target.txt", "untracked files do not matter")
            self.assertEqual(corpus.differences(project, folder), [])
            write("Cargo.lock", "version = 3\n")
            digest = hashlib.sha256(b"version = 3\n").hexdigest()
            self.assertEqual(corpus.differences(project, folder), [f"a: Cargo.lock has digest {digest}", "a: changed: Cargo.lock"])
            git("commit", "-q", "-a", "-m", "b")
            self.assertEqual(len(corpus.differences(project, folder)), 2)


if __name__ == "__main__":
    unittest.main()
