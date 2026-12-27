"""Tests of check.py. Run: python3 -m unittest discover -s scripts"""
import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check import LANES, Lane, check, stop, verdict  # noqa: E402

TESTS = next(lane for lane in LANES if lane.name == "tests")


def shell(name, script, **more):
    return Lane(name, ["sh", "-c", script], r"^(\d+) checks", **more)


class Verdicts(unittest.TestCase):
    def test_what_cargo_prints(self):
        passed = "test result: ok. 20 passed; 0 failed; 0 ignored\n\ntest result: ok. 3 passed; 0 failed; 1 ignored\n"
        nothing = "running 0 tests\n\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 5 filtered out\n"
        refused = "[RCH] remote required; refusing local fallback (no worker) - retryable\n"
        busy = "[RCH] remote worker did not start: remote worker CPU admission refused: capacity_busy\n"
        for code, output, expected in [
            (0, passed, ("passed", 23, "")),
            (0, nothing, ("did not run", 0, "it made no check")),
            (101, passed + "test result: FAILED. 1 passed; 1 failed\n", ("failed", 23, "exit code 101")),
            (101, "error: could not compile `frc-isa`\n", ("failed", 0, "exit code 101")),
            (103, refused, ("did not run", 0, "refused with exit code 103")),
            (1, refused, ("did not run", 0, "refused with exit code 1")),
            (102, passed, ("did not run", 0, "refused with exit code 102")),
            (120, busy, ("did not run", 0, "refused with exit code 120")),
        ]:
            with self.subTest(code=code, output=output):
                self.assertEqual(verdict(TESTS, code, output), expected)


class Runs(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.repository, self.root = os.path.join(folder.name, "repository"), os.path.join(folder.name, "root")
        os.mkdir(self.root)
        self.git("init", "-q", self.repository, at=folder.name)
        self.write("1 checks")
        self.git("add", "file")
        self.git("-c", "user.name=t", "-c", "user.email=t@example.com", "commit", "-q", "-m", "one")

    def git(self, *args, at=None):
        subprocess.run(["git", *args], cwd=at or self.repository, check=True)

    def write(self, text):
        with open(os.path.join(self.repository, "file"), "w") as f:
            f.write(text + "\n")

    def check(self, *lanes, commit="HEAD", keep_free=0):
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            code = check(self.repository, commit, self.root, lanes, 0.02, keep_free)
        return code, [" ".join(line.split()) for line in printed.getvalue().splitlines()[1:]]

    def test_the_commit_counts_and_not_the_checkout(self):
        self.write("unfinished")
        self.assertEqual(self.check(shell("one", "cat file")), (0, ["one passed 1 checks"]))

    def test_the_index(self):
        self.write("2 checks")
        self.git("add", "file")
        self.write("unfinished")
        self.assertEqual(self.check(shell("one", "cat file"), commit=None), (0, ["one passed 2 checks"]))

    def test_one_lane_that_did_not_run_is_enough(self):
        good, silent = shell("good", "echo 5 checks"), shell("silent", "true")
        missing, slow = Lane("missing", ["no-such-tool"], "x"), shell("slow", "sleep 5; echo 1 checks")
        self.assertEqual(self.check(good, silent, missing, slow, shell("local", "echo 1 checks", local=True), keep_free=10**9), (2, [
            "good passed 5 checks",
            "silent did not run 0 checks it made no check",
            "missing did not run 0 checks no-such-tool is missing",
            "slow did not run 0 checks not done after 0.02 minutes",
            "local did not run 0 checks it builds here, and less than 1e+09 GB are free"]))

    @unittest.skipUnless(hasattr(os, "waitid"), "needs os.waitid")
    def test_the_time_is_up_when_the_lane_ends(self):
        child = subprocess.Popen(["true"], start_new_session=True)
        os.waitid(os.P_PID, child.pid, os.WEXITED | os.WNOWAIT)
        stop(child)
        self.assertEqual(child.returncode, 0)

    def test_a_failure_weighs_more(self):
        self.assertEqual(self.check(shell("bad", "echo 5 checks; exit 1"), shell("silent", "true")), (1, [
            "bad failed 5 checks exit code 1", "silent did not run 0 checks it made no check"]))


if __name__ == "__main__":
    unittest.main()
