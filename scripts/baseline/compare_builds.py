#!/usr/bin/env python3
"""Compare the time two compilers need for the same cold build, under the rules of plan section 23.1.

usage: compare_builds.py [--arms A B] [--control] [--busy-host] <new folder> <checkout> <check|dev|release>

Arms: `default` is cargo as shipped. `tuned` is the fastest cargo configuration known for the lane (plan section 23.1).
The ratio says how many times faster the second arm is. --control compares an arm with itself.

Runs come in blocks, ABBA and BAAB in turn. Each block gives one ratio. The result is the median of the blocks, with an
interval from their order, which needs no assumption about the distribution. The numbers of blocks after which the
experiment may stop are fixed before it starts. It stops when the interval is within the precision. Together, all looks at
the data are wrong in at most 5% of experiments.

Each arm is also compared with itself, the first run of a block with the second. If that interval is not within the
precision of 1, the host changed during the blocks and the experiment is void.

Nothing is measured if cargo has settings from outside the project, if a store is not empty before a run, or if both arms
are the same compiler with the same settings. The experiment is void if a build fails or if the program fails its own tests.

The host must be quiet: other processes use under 5% of all cores, before the start and during every timed run. That share is
the CPU time that the whole host spent during a run without the CPU time of the build. --wait gives the host time to become
quiet. An experiment that loses quiet ends, and reports that it did not run. This script stops no process that it did not start.

On a host that stays busy, --busy-host compares the CPU time of the builds and not how long they take. That is `indicative`: it
may guide work, and it supports no claim.
"""
import argparse
import ctypes
import dataclasses
import hashlib
import json
import math
import os
import platform
import re
import shutil
import signal
import statistics
import subprocess
import sys
import threading
import time

LANES = {"check": ["check"], "dev": ["build"], "release": ["build", "--release"]}
PROFILE = {"check": "dev", "dev": "dev", "release": "release"}
ERROR = 0.05
QUIET = 0.05
# What a build needs from the environment. Everything else could change it.
KEPT = ("PATH", "HOME", "USER", "TMPDIR", "RUSTUP_HOME", "LANG", "SDKROOT", "DEVELOPER_DIR")
# Settings of cargo that do not change what is built or how fast.
HARMLESS = ("alias.", "net.", "http.", "registry.", "registries.", "source.", "term.", "cargo-new.", "credential-alias.")


class Refused(Exception):
    """Nothing was measured."""


class Void(Exception):
    """Something was measured and must not be used."""


@dataclasses.dataclass
class Arm:
    name: str
    command: list
    tests: list  # empty if the lane makes no program
    env: dict
    also_empty: list = dataclasses.field(default_factory=list)  # stores besides the target folder

    def settings(self):
        return self.command, {k: v for k, v in self.env.items() if k != "RUSTC"}


def cargo_arm(name, lane, toolchain, env):
    tuned = []
    if name == "tuned":
        profile = PROFILE[lane]
        # As flags of the profile they are added to those of the project. RUSTFLAGS would replace them.
        tuned = ["-Zprofile-rustflags", "--config", f'profile.{profile}.rustflags=["-Zunstable-options","--jobs-frontend=8"]']
        if lane == "dev":
            tuned += ["-Zcodegen-backend", "--config", 'profile.dev.codegen-backend="cranelift"']
    cargo = ["cargo", "+" + toolchain, *tuned]
    tests = [] if lane == "check" else [*cargo, "test", "--locked", *(["--release"] if lane == "release" else [])]
    return Arm(name, [*cargo, *LANES[lane], "--locked"], tests, env)


def ranks(looks):
    """For each look the rank whose blocks bound the interval: 0 for the extremes, 1 for the next ones inside.

    With n blocks, the true median lies outside of the extremes with probability 2 / 2^n. The first look takes the
    narrowest interval that leaves an equal share of ERROR to the later ones, or the extremes if there is none.
    """
    found, left = [], ERROR
    for i, n in enumerate(looks):
        share = left / (len(looks) - i)
        cost, rank = 2 / 2**n, 0
        while True:
            more = cost + 2 * math.comb(n, rank + 1) / 2**n
            if more > share or 2 * (rank + 2) > n:
                break
            cost, rank = more, rank + 1
        left -= cost
        if left < 0:
            raise Refused(f"{n} blocks are too few for an error of {ERROR:.0%}")
        found.append(rank)
    return found


def interval(values, rank):
    ordered = sorted(values)
    return statistics.median(ordered), ordered[rank], ordered[-1 - rank]


def judge(blocks, rank, precision):
    """The ratio of the arms, each arm against itself, and whether that is precise enough. A block is [(arm, seconds)] * 4."""
    ratios, own = [], ([], [])
    for block in blocks:
        times = [[t for arm, t in block if arm == which] for which in (0, 1)]
        ratios.append(math.sqrt(math.prod(times[0]) / math.prod(times[1])))
        for which in (0, 1):
            own[which].append(times[which][0] / times[which][1])
    ratio, low, high = interval(ratios, rank)
    controls = [interval(values, rank) for values in own]
    steady = all(1 - precision <= c_low and c_high <= 1 + precision for _, c_low, c_high in controls)
    narrow = low >= ratio * (1 - precision) and high <= ratio * (1 + precision)
    return {"blocks": len(blocks), "ratio": ratio, "low": low, "high": high, "controls": controls, "steady": steady, "narrow": narrow}


def prove_empty(folder):
    if os.path.exists(folder) and os.listdir(folder):
        raise Refused(f"the store {folder} is not empty before a cold run")


def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def reported_compiler(target):
    """The version that the compiler started by cargo gives, and the digests of its files in the folder that it names itself.

    cargo keeps both answers in the target folder.
    """
    try:
        with open(os.path.join(target, ".rustc_info.json")) as f:
            answers = [x["stdout"] for x in json.load(f)["outputs"].values()]
    except FileNotFoundError:
        answers = []
    version = [answer for answer in answers if "commit-hash:" in answer]
    roots = {line for answer in answers for line in answer.splitlines() if os.path.isabs(line) and os.path.isdir(line)}
    if len(version) != 1 or len(roots) != 1:
        raise Void("the build does not say which compiler it used")
    root = roots.pop()
    # rustc is a small program. The compiler itself is in the libraries next to it.
    files = [os.path.join(root, "bin", "rustc"), *(entry.path for entry in os.scandir(os.path.join(root, "lib")) if entry.is_file())]
    return {"says": version[0], "files": {os.path.basename(path): digest(path) for path in sorted(files)}}


def programs(target, lane):
    """Digests of the programs a build made."""
    folder = os.path.join(target, PROFILE[lane])
    found = {}
    for entry in os.scandir(folder) if os.path.isdir(folder) else ():
        if entry.is_file(follow_symlinks=False) and entry.stat().st_mode & 0o111:
            found[entry.name] = digest(entry.path)
    return found


def busy_ticks():
    """How long the cores of this host have been busy, in ticks by kind of work. Each number starts again at 0 after 2^32."""
    if sys.platform == "linux":
        with open("/proc/stat") as f:
            user, nice, system, _idle, _waiting, irq, softirq, stolen = map(int, f.readline().split()[1:9])
        return [user, nice, system, irq, softirq, stolen]
    system_library = ctypes.CDLL(None)
    ticks, length = (ctypes.c_uint32 * 4)(), ctypes.c_uint32(4)
    if system_library.host_statistics(system_library.mach_host_self(), 3, ticks, ctypes.byref(length)):  # 3 is HOST_CPU_LOAD_INFO
        raise Refused("this host does not tell how busy it is")
    user, system, _idle, nice = ticks
    return [user, system, nice]


def share_of_others(before, after, own, seconds):
    """The share of all cores that was used by other processes. `own` is the CPU time that is not theirs."""
    busy = sum((b - a) % 2**32 for a, b in zip(before, after)) / os.sysconf("SC_CLK_TCK")
    return max(0.0, busy - own) / (seconds * os.cpu_count())


def wait_for_quiet(minutes, pause=5):
    """Returns after six quiet samples in a row."""
    end, quiet = time.monotonic() + 60 * minutes, 0
    while quiet < 6:
        before, start = busy_ticks(), time.monotonic()
        time.sleep(pause)
        share = share_of_others(before, busy_ticks(), 0, time.monotonic() - start)
        quiet = quiet + 1 if share < QUIET else 0
        if not quiet and time.monotonic() >= end:
            raise Refused(f"the host is busy: other processes use {share:.0%} of its cores")


class Watch(threading.Thread):
    """The largest number of processes and threads seen in a process group. Used only for the build that is not timed."""

    def __init__(self, group):
        super().__init__(daemon=True)
        self.group, self.processes, self.threads, self.over = str(group), 0, 0, threading.Event()

    def run(self):
        while not self.over.wait(0.25):
            if sys.platform == "linux":
                rows = subprocess.run(["ps", "-o", "nlwp=", "-g", self.group], capture_output=True, text=True).stdout.split()
                processes, threads = len(rows), sum(map(int, rows))
            else:
                # One line per thread under a title. Only the first thread of a process has a user.
                rows = subprocess.run(["ps", "-M", "-g", self.group], capture_output=True, text=True).stdout.splitlines()[1:]
                processes, threads = sum(not row.startswith(" ") for row in rows), len(rows)
            self.processes, self.threads = max(self.processes, processes), max(self.threads, threads)


def foreign_settings(text, checkout):
    """The settings that `cargo config get --show-origin` lists and that do not come from the project."""
    found, key = [], ""
    for line in text.splitlines():
        if m := re.match(r"# (CARGO_\w+|RUST\w+)=(.*)", line):
            # cargo's own default is one job per core. It is set because wrappers around cargo may choose fewer.
            if m[1] not in ("CARGO_HOME", "CARGO_TERM_COLOR", "RUSTUP_HOME") and m.groups() != ("CARGO_BUILD_JOBS", str(os.cpu_count())):
                found.append(line[2:])
        elif " # " in line:
            key = line.split(" = ")[0] if " = " in line else key
            origin = line.rsplit(" # ", 1)[1]
            if not key.startswith(HARMLESS) and not origin.startswith(os.path.join(checkout, "")):
                found.append(line.strip())
        elif line.endswith(" = ["):
            key = line[:-4]
    return found


def tidy_home(folder):
    """A home for cargo with the downloaded sources and without the user's settings."""
    os.mkdir(folder)
    usual = os.environ.get("CARGO_HOME") or os.path.expanduser("~/.cargo")
    for part in ("registry", "git"):
        os.makedirs(os.path.join(usual, part), exist_ok=True)
        os.symlink(os.path.join(usual, part), os.path.join(folder, part))
    return folder


class Experiment:
    def __init__(self, folder, checkout, lane, arms, looks, precision, control=False, busy_host=False):
        self.folder, self.checkout, self.lane, self.arms = folder, checkout, lane, arms
        self.looks, self.precision, self.control, self.busy_host = looks, precision, control, busy_host
        self.ranks = ranks(looks)
        self.compilers = [None, None]
        self.tested = [set(), set()]
        self.count = 0

    def note(self, name, data, mode="x"):
        with open(os.path.join(self.folder, name), mode) as f:
            f.write(json.dumps(data) + "\n")

    def measure(self, which, seconds, cpu, ticks):
        """What counts for the comparison, and the share of the cores that others used."""
        return cpu if self.busy_host else seconds, share_of_others(ticks, busy_ticks(), cpu, seconds)

    def build(self, which, timed=True):
        """One cold build. The store is made for it, proved empty, and removed afterwards."""
        arm = self.arms[which]
        # Both arms get paths of the same length, and the same path every time.
        target = os.path.join(self.folder, "ab"[which])
        os.mkdir(target)
        for store in [target, *arm.also_empty]:
            prove_empty(store)
        env = dict(arm.env, CARGO_TARGET_DIR=target)
        self.count += 1
        log_path = os.path.join(self.folder, f"{self.count:03}-{'ab'[which]}.log")
        with open(log_path, "x") as log:
            ticks = busy_ticks()
            start = time.monotonic()
            child = subprocess.Popen(arm.command, cwd=self.checkout, env=env, stdin=subprocess.DEVNULL, stdout=log, stderr=log,
                                     start_new_session=True)
            watch = None if timed else Watch(child.pid)
            if watch:
                watch.start()
            try:
                _, status, usage = os.wait4(child.pid, 0)
            except BaseException:
                # The build has its own process group, so an interrupt that stops this script does not reach it.
                os.killpg(child.pid, signal.SIGTERM)
                child.wait()
                raise
            seconds = time.monotonic() - start
            measured, others = self.measure(which, seconds, usage.ru_utime + usage.ru_stime, ticks)
            child.returncode = os.waitstatus_to_exitcode(status)
            if watch:
                watch.over.set()
                watch.join()
            if child.returncode:
                raise Void(f"arm {arm.name} failed with exit code {child.returncode}, see {log_path}")
            compiler = reported_compiler(target)
            if self.compilers[which] not in (None, compiler):
                raise Void(f"the compiler of arm {arm.name} changed during the experiment")
            self.compilers[which] = compiler
            made = programs(target, self.lane)
            if arm.tests and str(made) not in self.tested[which]:
                log.write("\n--- the program's own tests\n")
                log.flush()
                if subprocess.run(arm.tests, cwd=self.checkout, env=env, stdin=subprocess.DEVNULL, stdout=log, stderr=log).returncode:
                    raise Void(f"what arm {arm.name} built fails its own tests, see {log_path}")
                self.tested[which].add(str(made))
        self.note("runs.jsonl", {
            "run": self.count, "arm": arm.name, "place": "ab"[which], "timed": timed, "seconds": seconds, "user": usage.ru_utime,
            "system": usage.ru_stime, "largest_process": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
            "others": others, "programs": made,
            "seen": {"processes": watch.processes, "threads": watch.threads} if watch else None}, "a")
        shutil.rmtree(target)
        if timed and not self.busy_host and others >= QUIET:
            raise Refused(f"the host lost its quiet: other processes used {others:.0%} of its cores during run {self.count}")
        return measured

    def run(self):
        for which in (0, 1):
            self.build(which, timed=False)
        self.note("compilers.json", self.compilers)
        same = self.compilers[0] == self.compilers[1] and self.arms[0].settings() == self.arms[1].settings()
        if same != self.control:
            raise Refused("both arms are the same compiler with the same settings" if same else "a control needs two equal arms")
        blocks = []
        for look, rank in zip(self.looks, self.ranks):
            while len(blocks) < look:
                order = (0, 1, 1, 0) if len(blocks) % 2 == 0 else (1, 0, 0, 1)
                blocks.append([(which, self.build(which)) for which in order])
            found = judge(blocks, rank, self.precision)
            self.note("looks.jsonl", found, "a")
            if found["steady"] and found["narrow"]:
                break
        if not found["steady"]:
            raise Void(f"an arm against itself is not within {self.precision:.0%} of 1: {found['controls']}")
        if self.control and not 1 - self.precision <= found["low"] <= found["high"] <= 1 + self.precision:
            raise Void(f"the control is not within {self.precision:.0%} of 1: {found['low']:.4f} to {found['high']:.4f}")
        return found


def host():
    facts = {"machine": platform.machine(), "system": platform.platform(), "cores": os.cpu_count(), "load": os.getloadavg()}
    if hasattr(os, "sched_getaffinity"):
        facts["usable_cores"] = len(os.sched_getaffinity(0))
    for name, path in (("processor", "/proc/cpuinfo"), ("governor", "/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor")):
        if os.path.exists(path):
            with open(path) as f:
                text = f.read()
            facts[name] = re.search(r"model name\s*: (.*)", text)[1] if name == "processor" and "model name" in text else text.strip()[:80]
    if sys.platform == "darwin":
        facts["processor"] = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()
    return facts


def clean_environment(folder, checkout, toolchain, keep_free):
    """An environment in which cargo sees only the settings of the project, and the list of these settings."""
    env = {k: os.environ[k] for k in KEPT if k in os.environ}
    env.update(CARGO_HOME=tidy_home(os.path.join(folder, "cargo-home")), CARGO_TERM_COLOR="never", CARGO_BUILD_JOBS=str(os.cpu_count()))
    # Where cargo is wrapped by a remote build helper, this tells it to build here.
    helper = os.path.join(checkout, ".rch", "config.toml")
    if shutil.which("rch") and not os.path.exists(helper):
        raise Refused(f"a build may run on another host. Put force_local = true under [general] into {helper}")
    asked = subprocess.run(["cargo", "+" + toolchain, "-Zunstable-options", "config", "get", "--show-origin"], cwd=checkout, env=env,
                           capture_output=True, text=True)
    if asked.returncode:
        raise Refused("cargo does not list its settings: " + asked.stderr.strip())
    foreign = foreign_settings(asked.stdout, checkout)
    if foreign:
        raise Refused("cargo has settings from outside the project:\n  " + "\n  ".join(foreign))
    free = shutil.disk_usage(folder).free // 10**9
    if free < keep_free:
        raise Refused(f"only {free} GB are free, and {keep_free} GB must stay free")
    subprocess.run(["cargo", "+" + toolchain, "fetch", "--locked"], cwd=checkout, env=env, check=True, capture_output=True)
    return env, asked.stdout


def prepare(a):
    """Checks everything that can be checked before a build, and returns the experiment."""
    checkout, folder = os.path.realpath(a.checkout), os.path.abspath(a.folder)
    os.mkdir(folder)
    env, settings = clean_environment(folder, checkout, a.toolchain, a.keep_free)
    arms = [cargo_arm(name, a.lane, a.toolchain, env) for name in a.arms]
    experiment = Experiment(folder, checkout, a.lane, arms, a.looks, a.precision, a.control, a.busy_host)
    commit = subprocess.run(["git", "-C", checkout, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    facts = host()
    if facts.get("usable_cores", facts["cores"]) != facts["cores"]:
        raise Refused(f"this process may use only {facts['usable_cores']} of {facts['cores']} cores")
    experiment.note("experiment.json", {
        "checkout": checkout, "commit": commit, "lane": a.lane, "arms": [[arm.name, arm.command, arm.env] for arm in arms], "control": a.control,
        "busy_host": a.busy_host, "looks": a.looks, "ranks": experiment.ranks, "precision": a.precision, "host": facts, "cargo": shutil.which("cargo"),
        "settings": settings})
    if not a.busy_host:
        wait_for_quiet(a.wait)
    return experiment


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("folder")
    ap.add_argument("checkout")
    ap.add_argument("lane", choices=LANES)
    ap.add_argument("--arms", nargs=2, choices=("default", "tuned"), default=("default", "tuned"))
    ap.add_argument("--control", action="store_true")
    ap.add_argument("--busy-host", action="store_true")
    ap.add_argument("--wait", type=float, default=0, metavar="MINUTES")
    ap.add_argument("--toolchain", default="nightly")
    ap.add_argument("--looks", type=lambda text: sorted({int(n) for n in text.split(",")}), default=[6, 12, 24])
    ap.add_argument("--precision", type=float, default=0.02)
    ap.add_argument("--keep-free", type=int, default=100, metavar="GB")
    a = ap.parse_args()
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    try:
        experiment = prepare(a)
        found = experiment.run()
    except Refused as why:
        print(f"did not run: {why}")
        sys.exit(3)
    except Void as why:
        print(f"void: {why}")
        sys.exit(1)
    found["state"] = "indicative, supports no claim" if a.busy_host else "admissible"
    found["measured"] = "CPU time" if a.busy_host else "time"
    found["reached_precision"] = found["narrow"]
    experiment.note("result.json", found)
    print(f"{a.lane}, {found['measured']} of {a.arms[0]} / {a.arms[1]}: {found['ratio']:.3f}, between {found['low']:.3f} and {found['high']:.3f}, "
          f"{found['blocks']} blocks. {found['state']}")


if __name__ == "__main__":
    main()
