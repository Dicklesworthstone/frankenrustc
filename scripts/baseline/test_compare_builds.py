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
import unittest.mock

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


class Quiet(unittest.TestCase):
    def test_the_share_of_others(self):
        second = os.sysconf("SC_CLK_TCK")
        cores = os.cpu_count()
        # In 10 seconds the host was busy for 3 core-seconds per core. A third of that was ours.
        share = compare.share_of_others([5, 7], [5 + 20 * cores * second, 7 + 10 * cores * second], 10 * cores, 10)
        self.assertAlmostEqual(share, 2)
        self.assertEqual(compare.share_of_others([0], [second], 5, 10), 0)
        # A counter that started again at 0.
        self.assertAlmostEqual(compare.share_of_others([2**32 - second], [cores * second - second], 0, 1), 1)

    def test_work_on_this_host_is_counted(self):
        before, start, cpu = compare.busy_ticks(), time.monotonic(), time.process_time()
        while time.process_time() - cpu < 1:
            pass
        after, seconds = compare.busy_ticks(), time.monotonic() - start
        # Our own second is in the count, and it goes away when we say that it is ours.
        with_us, without_us = (compare.share_of_others(before, after, own, seconds) * seconds * os.cpu_count() for own in (0, 1))
        self.assertGreater(with_us, 0.9)
        self.assertAlmostEqual(with_us - without_us, 1, delta=0.1)

    def test_waiting_for_quiet(self):
        busy, quiet = 0.5, 0.01
        for shares, minutes, calls in (([quiet] * 6, 0, 6), ([busy, quiet, busy] + [quiet] * 6, 1, 9)):
            with unittest.mock.patch.object(compare, "share_of_others", side_effect=shares) as asked:
                compare.wait_for_quiet(minutes, pause=0)
            self.assertEqual(asked.call_count, calls)
        with unittest.mock.patch.object(compare, "share_of_others", side_effect=[quiet, busy]):
            with self.assertRaisesRegex(compare.Refused, "other processes use 50% of its cores"):
                compare.wait_for_quiet(0, pause=0)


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


class Builds(unittest.TestCase):
    """What happens in one run. Each test starts real processes."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = folder.name

    def experiment(self, *arms, control=False, busy_host=True):
        return compare.Experiment(self.folder, self.folder, "release", arms, [6], 0.02, control, busy_host)

    def runs(self):
        with open(os.path.join(self.folder, "runs.jsonl")) as f:
            return [json.loads(line) for line in f]

    def test_what_a_run_records(self):
        experiment = self.experiment(arm(sleep=3), arm("bbb"), busy_host=False)
        with unittest.mock.patch.object(compare, "share_of_others", return_value=0.01):
            experiment.build(0, timed=False)
            self.assertGreaterEqual(experiment.build(0), 3)
            experiment.build(1)
        watched, timed, other = self.runs()
        # Processes are watched only when nothing is timed.
        self.assertGreater(min(watched["seen"].values()), 0)
        self.assertIsNone(timed["seen"])
        self.assertEqual(timed["others"], 0.01)
        self.assertEqual(timed["programs"], watched["programs"])
        self.assertNotEqual(timed["programs"], other["programs"])
        self.assertEqual(sorted(os.listdir(self.folder)), ["001-a.log", "002-a.log", "003-b.log", "aaa", "bbb", "runs.jsonl"])

    def test_the_same_compiler_twice(self):
        # All compilers in these tests give the same version. Only their files differ.
        with self.assertRaisesRegex(compare.Refused, "same compiler with the same settings"):
            self.experiment(arm(name="one"), arm(name="two")).run()

    def test_a_control_with_two_compilers(self):
        with self.assertRaisesRegex(compare.Refused, "two equal arms"):
            self.experiment(arm("aaa"), arm("bbb"), control=True).run()

    def test_a_compiler_that_changes(self):
        experiment = self.experiment(arm("aaa"), arm("bbb"))
        experiment.build(0)
        experiment.arms = [arm("ccc")] * 2
        with self.assertRaisesRegex(compare.Void, "compiler of arm arm changed"):
            experiment.build(0)

    def test_a_store_that_is_not_empty(self):
        store = os.path.join(self.folder, "store")
        os.mkdir(store)
        experiment = self.experiment(arm(also_empty=[store]))
        experiment.build(0)
        with open(os.path.join(store, "left over"), "w"):
            pass
        with self.assertRaisesRegex(compare.Refused, "is not empty before a cold run"):
            experiment.build(0)

    def test_a_program_that_fails_its_own_tests(self):
        with self.assertRaisesRegex(compare.Void, "arm broken built fails its own tests"):
            self.experiment(arm(tests="exit 1", name="broken")).build(0)

    def test_a_build_that_fails(self):
        with self.assertRaisesRegex(compare.Void, "failed with exit code 7"):
            self.experiment(arm(status=7)).build(0)

    def test_a_host_that_loses_its_quiet(self):
        with unittest.mock.patch.object(compare, "share_of_others", return_value=0.5):
            self.experiment(arm(), busy_host=True).build(0)
            experiment = self.experiment(arm(), busy_host=False)
            experiment.count = 1
            experiment.build(0, timed=False)
            with self.assertRaisesRegex(compare.Refused, "used 50% of its cores during run 3"):
                experiment.build(0)

    def test_an_interrupt_stops_the_build(self):
        def interrupt(*_):
            raise KeyboardInterrupt

        experiment = self.experiment(compare.Arm("endless", ["sh", "-c", "echo $$ > pid; sleep 60; sleep 60"], [], dict(os.environ)))
        before = signal.signal(signal.SIGALRM, interrupt)
        signal.alarm(3)
        try:
            with self.assertRaises(KeyboardInterrupt):
                experiment.build(0)
        finally:
            signal.alarm(0)
            signal.signal(signal.SIGALRM, before)
        with open(os.path.join(self.folder, "pid")) as f:
            group = int(f.read())
        for _ in range(50):
            try:
                os.killpg(group, 0)
            except (ProcessLookupError, PermissionError):  # macOS says the latter of a group with only dead processes
                return
            time.sleep(0.1)
        self.fail("the build is still running")


class Paced(compare.Experiment):
    """Starts nothing. The first arm takes 2 seconds and the second takes 1."""

    def build(self, which, timed=True):
        self.compilers[which] = which
        self.order.append(("ab"[which], timed))
        return (2.0, 1.0)[which] * self.drift ** len(self.order)


class Experiments(unittest.TestCase):
    """The order of the runs, and the verdict."""

    def run_paced(self, drift=1.0, looks=(6,)):
        with tempfile.TemporaryDirectory() as folder:
            experiment = Paced(folder, folder, "release", [arm(), arm()], looks, 0.02)
            experiment.order, experiment.drift = [], drift
            return experiment.run(), experiment.order

    def test_two_arms(self):
        found, order = self.run_paced(looks=(6, 12))
        self.assertEqual([found[key] for key in ("ratio", "low", "high", "steady", "narrow")], [2, 2, 2, True, True])
        self.assertEqual("".join(place for place, _ in order), "ab" + "abbabaab" * 3)
        self.assertEqual([timed for _, timed in order], [False] * 2 + [True] * 24)

    def test_an_unsteady_host(self):
        with self.assertRaisesRegex(compare.Void, "an arm against itself"):
            self.run_paced(drift=1.05)


if __name__ == "__main__":
    unittest.main()
