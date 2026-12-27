"""Tests of compare_builds.py. Run: python3 -m unittest discover scripts/baseline"""
import json
import math
import os
import random
import signal
import sys
import tempfile
import time
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compare_builds as compare  # noqa: E402

# Stands for cargo: says which compiler it used and makes a program.
BUILD = """
mkdir -p "$CARGO_TARGET_DIR/release" "$PWD/$1/bin" "$PWD/$1/lib" && echo $1 > "$PWD/$1/bin/rustc"
[ $2 = 0 ] || sleep $2
printf '{"outputs": {"1": {"stdout": "unix"}, "2": {"stdout": "rustc 1.0 commit-hash: 0"}, "3": {"stdout": "off\\\\n%s"}}}' "$PWD/$1" > "$CARGO_TARGET_DIR/.rustc_info.json"
echo $1 > "$CARGO_TARGET_DIR/release/program" && chmod +x "$CARGO_TARGET_DIR/release/program"
exit $3
"""


def arm(compiler="aaa", sleep=0, status=0, tests="exit 0", name="arm", **more):
    return compare.Arm(name, ["sh", "-c", BUILD, "sh", compiler, str(sleep), str(status)], ["sh", "-c", tests], dict(os.environ), **more)


class Paced(compare.Experiment):
    """The first arm takes 2 seconds and the second takes 1, whatever this host is doing."""
    first = 1.0

    def elapsed(self, which, start):
        self.first *= self.drift
        return (2.0, 1.0)[which] * self.first


class Statistics(unittest.TestCase):
    def test_ranks_with_known_errors(self):
        # Two sides, n blocks: extremes 2/2^n, one rank inside 2(1+n)/2^n, and so on.
        self.assertEqual(compare.ranks([6]), [0])
        self.assertEqual(compare.ranks([12]), [2])
        self.assertEqual(compare.ranks([6, 12, 24]), [0, 1, 5])
        with self.assertRaisesRegex(compare.Refused, "5 blocks are too few"):
            compare.ranks([5])

    def test_interval(self):
        self.assertEqual(compare.interval([5, 1, 3, 2, 4, 6], 0), (3.5, 1, 6))
        self.assertEqual(compare.interval([5, 1, 3, 2, 4, 6], 1), (3.5, 2, 5))

    def test_a_known_ratio_and_a_drift(self):
        def block(first, a, b, drift):
            order = (first, 1 - first, 1 - first, first)
            return [(which, (b if which else a) * drift**place) for place, which in enumerate(order)]
        found = compare.judge([block(i % 2, 3.0, 1.5, 1.0) for i in range(6)], 0, 0.02)
        self.assertAlmostEqual(found["ratio"], 2)
        self.assertTrue(found["steady"] and found["narrow"])
        # A host that slows down by 5% with every run does not move the ratio. The arms against themselves show it.
        found = compare.judge([block(i % 2, 3.0, 1.5, 1.05) for i in range(6)], 0, 0.02)
        self.assertAlmostEqual(found["ratio"], 2)
        self.assertFalse(found["steady"])

    def test_the_stopping_rule_keeps_the_error(self):
        rng = random.Random(1)
        looks = [6, 12, 24]
        planned, wrong, experiments = compare.ranks(looks), 0, 3000
        for _ in range(experiments):
            blocks, missed = [], False
            for look, rank in zip(looks, planned):
                while len(blocks) < look:
                    # Skewed noise, as from other work on the host. Both arms are equally fast.
                    blocks.append([(which, math.exp(rng.expovariate(20))) for which in (0, 1, 1, 0)])
                found = compare.judge(blocks, rank, 0.02)
                missed = missed or not found["low"] <= 1 <= found["high"]
            wrong += missed
        self.assertLess(wrong / experiments, 0.05)
        # The error is not zero either, or the intervals would be wider than they need to be.
        self.assertGreater(wrong / experiments, 0.02)


class Settings(unittest.TestCase):
    def test_settings_from_outside_the_project_are_found(self):
        listed = f"""alias.l = "x" # /home/me/.cargo/config.toml
build.rustflags = [
    "--cfg", # /work/tiny/.cargo/config.toml
    "own", # /work/tiny/.cargo/config.toml
]
build.rustc-wrapper = "sccache" # /home/me/.cargo/config.toml
target.x.rustflags = [
    "-Clink-arg=-fuse-ld=mold", # /home/me/.cargo/config.toml
]
profile.dev.package."*".debug = false # /work/tiny2/.cargo/config.toml
# The following environment variables may affect the loaded values.
# CARGO_BUILD_JOBS=8000
# CARGO_HOME=/work/home
"""
        self.assertEqual(compare.foreign_settings(listed, "/work/tiny"), [
            'build.rustc-wrapper = "sccache" # /home/me/.cargo/config.toml', '"-Clink-arg=-fuse-ld=mold", # /home/me/.cargo/config.toml',
            'profile.dev.package."*".debug = false # /work/tiny2/.cargo/config.toml', "CARGO_BUILD_JOBS=8000"])
        self.assertEqual(compare.foreign_settings(f"# CARGO_BUILD_JOBS={os.cpu_count()}", "/work"), [])

    def test_the_tuned_arm_adds_the_front_end_flag(self):
        for lane, profile in compare.PROFILE.items():
            command = " ".join(compare.cargo_arm("tuned", lane, "nightly", {}).command)
            self.assertIn(f'profile.{profile}.rustflags=["-Zunstable-options","--jobs-frontend=8"]', command)
            self.assertNotIn("jobs-frontend", " ".join(compare.cargo_arm("default", lane, "nightly", {}).command))


class Experiments(unittest.TestCase):
    def experiment(self, *arms, control=False, drift=1.0):
        with tempfile.TemporaryDirectory() as folder:
            experiment = (compare.Experiment if control else Paced)(folder, folder, "release", arms, [6], 0.02, control)
            experiment.drift = drift
            found = experiment.run()
            with open(os.path.join(folder, "runs.jsonl")) as f:
                return found, [json.loads(line) for line in f]

    def test_two_arms(self):
        found, runs = self.experiment(arm("aaa", name="slow"), arm("bbb", name="fast"))
        self.assertEqual([found[key] for key in ("ratio", "low", "high", "steady", "narrow")], [2, 2, 2, True, True])
        self.assertEqual([run["place"] for run in runs], list("ab" + "abbabaab" * 3))
        self.assertEqual([run["timed"] for run in runs], [False] * 2 + [True] * 24)

    def test_processes_are_watched_only_when_nothing_is_timed(self):
        with tempfile.TemporaryDirectory() as folder:
            experiment = compare.Experiment(folder, folder, "release", [arm(sleep=3)] * 2, [6], 0.02)
            experiment.build(0, timed=False)
            experiment.build(1)
            with open(os.path.join(folder, "runs.jsonl")) as f:
                watched, timed = map(json.loads, f)
        self.assertGreater(min(watched["seen"].values()), 0)
        self.assertIsNone(timed["seen"])
        self.assertGreaterEqual(timed["seconds"], 3)

    def test_the_same_compiler_twice(self):
        # All compilers in these tests give the same version. Only their files differ.
        with self.assertRaisesRegex(compare.Refused, "same compiler with the same settings"):
            self.experiment(arm(name="one"), arm(name="two"))
        with self.assertRaisesRegex(compare.Refused, "two equal arms"):
            self.experiment(arm("aaa"), arm("bbb"), control=True)

    def test_a_store_that_is_not_empty(self):
        with tempfile.TemporaryDirectory() as store:
            with open(os.path.join(store, "left over"), "w"):
                pass
            with self.assertRaisesRegex(compare.Refused, "is not empty before a cold run"):
                self.experiment(arm("aaa"), arm("bbb", also_empty=[store]))

    def test_a_program_that_fails_its_own_tests(self):
        with self.assertRaisesRegex(compare.Void, "arm broken built fails its own tests"):
            self.experiment(arm("aaa"), arm("bbb", tests="raise SystemExit(1)", name="broken"))

    def test_a_build_that_fails(self):
        with self.assertRaisesRegex(compare.Void, "failed with exit code 7"):
            self.experiment(arm("aaa"), arm("bbb", status=7))

    def test_an_interrupt_stops_the_build(self):
        def interrupt(*_):
            raise KeyboardInterrupt

        with tempfile.TemporaryDirectory() as folder:
            endless = compare.Arm("endless", ["sh", "-c", "echo $$ > pid; sleep 60; sleep 60"], [], dict(os.environ))
            experiment = compare.Experiment(folder, folder, "release", [endless] * 2, [6], 0.02)
            before = signal.signal(signal.SIGALRM, interrupt)
            signal.alarm(3)
            try:
                with self.assertRaises(KeyboardInterrupt):
                    experiment.build(0)
            finally:
                signal.alarm(0)
                signal.signal(signal.SIGALRM, before)
            with open(os.path.join(folder, "pid")) as f:
                group = int(f.read())
        for _ in range(50):
            try:
                os.killpg(group, 0)
            except (ProcessLookupError, PermissionError):  # macOS says the latter of a group with only dead processes
                return
            time.sleep(0.1)
        self.fail("the build is still running")

    def test_an_unsteady_host(self):
        with self.assertRaisesRegex(compare.Void, "an arm against itself"):
            self.experiment(arm("aaa"), arm("bbb"), drift=1.05)


if __name__ == "__main__":
    unittest.main()
