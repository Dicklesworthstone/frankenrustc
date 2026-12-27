#!/usr/bin/env python3
"""CPU time for the code of one program: LLVM -O0, Cranelift and Reflex on the same functions (spike K5, plan section 26.3).

usage: compare_generators.py <new folder> <checkout> <program> --igor <frc-igor> --reflex <frc-reflex> [--blocks N]
       compare_generators.py --report <folder>

Igor builds the program once in the dev profile and leaves one export per crate. Then the three generators take turns, forwards
and backwards. For LLVM and Cranelift, cargo builds the program again with attribute_work.py as RUSTC_WRAPPER, one thread per
process, and only the time of code generation counts: MIR to machine code to object file. Reflex is charged the whole CPU time
of one process per crate, from start to object file.

All of them get the same functions to make, for crates of the program only, without build scripts and procedural macros. LLVM drops
private functions that nobody calls any more, so its archives hold fewer. The report compares the size of those that all three
made. Reflex can make neither clean-up code, debug information nor unwind tables yet, so the others do not make them either.
"""
import argparse
import collections
import glob
import json
import os
import re
import statistics
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from attribute_work import activities, class_of  # noqa: E402
from compare_builds import busy_ticks, clean_environment, share_of_others  # noqa: E402

PROFILE = {"CARGO_PROFILE_DEV_PANIC": "abort", "CARGO_PROFILE_DEV_DEBUG": "0", "CARGO_INCREMENTAL": "0"}
FLAGS = "-Cforce-unwind-tables=no"
# What rustc does around code generation, whatever the generator. Reflex finds the results in the export.
NOT_CODE = re.compile(r"symbol_name|fn_abi_\w+|size_estimate|find_cgu_reuse|cgu_partitioning\w*|\w*distinct\w*")


def is_code(activity):
    """Whether an activity of rustc turns MIR into an object file."""
    return class_of(activity) == "back end" and not NOT_CODE.fullmatch(activity) or " " in activity


def code_time(folder):
    """CPU seconds of code generation in the crates of the program, by activity."""
    times = collections.Counter()
    for path in glob.glob(os.path.join(folder, "*.json")):
        with open(path) as f:
            record = json.load(f)
        if record["target"]:
            times.update({a: t for a, t in activities(record).items() if is_code(a)})
    return times


def sizes(files):
    """The functions that ELF files and archives define, with their bytes of code."""
    found = {}
    for file in files:
        for line in subprocess.run(["readelf", "-sW", file], capture_output=True, text=True, check=True).stdout.splitlines():
            columns = line.split()
            if len(columns) > 7 and columns[3] == "FUNC" and columns[6] != "UND":
                found[columns[7]] = int(columns[2], 0)
    return found


def spent(command):
    """CPU seconds of a process, and what it printed."""
    child = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
    printed = child.stdout.read()
    _, status, usage = os.wait4(child.pid, 0)
    child.stdout.close()
    if status:
        sys.exit(f"{command} failed")
    return usage.ru_utime + usage.ru_stime, printed


def report(folder):
    with open(os.path.join(folder, "rounds.json")) as f:
        found = json.load(f)
    seconds = collections.defaultdict(list)
    for arm, cpu, _ in found["rounds"]:
        seconds[arm].append(cpu)
    print(f"{found['functions']} functions in {found['crates']} crates, {len(found['skipped'])} of them skipped by Reflex:")
    reasons = collections.Counter(line.split("\t")[1] for line in found["skipped"])
    print("\n".join(f"  {number:4} {reason}" for reason, number in reasons.most_common()))
    print(f"other processes used {found['others']:.0%} of the cores")
    middle = {arm: statistics.median(values) for arm, values in seconds.items()}
    for arm, values in seconds.items():
        half = len(values) // 2
        print(f"  {arm:10}{middle[arm]:8.2f} s, {1e6 * middle[arm] / found['functions']:7.1f} µs per function, "
              f"{middle[arm] / middle['reflex']:5.1f} times Reflex, rounds {min(values):.2f} to {max(values):.2f}, "
              f"first half against second {statistics.median(values[:half]) / statistics.median(values[half:]):.2f}")
    made = {arm: sizes(glob.glob(os.path.join(folder, f"{arm}-0-*", "**", "*.rlib"), recursive=True)
                       or glob.glob(os.path.join(folder, f"{arm}-0-*", "*.o"))) for arm in seconds}
    common = set.intersection(*map(set, made.values()))
    print(f"  bytes of code for the {len(common)} library functions that all of them made: " + ", ".join(
        f"{arm} {sum(all_of_them[name] for name in common)} (it made {len(all_of_them)})" for arm, all_of_them in made.items()))
    for arm in ("llvm", "cranelift"):
        times = collections.Counter()
        for name in os.listdir(folder):
            if name.startswith(arm + "-"):
                times.update(code_time(os.path.join(folder, name, "records")))
        print(f"  {arm}: " + ", ".join(f"{a} {t / sum(times.values()):.0%}" for a, t in times.most_common(8)))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("folder")
    ap.add_argument("checkout", nargs="?")
    ap.add_argument("program", nargs="?")
    ap.add_argument("--report", action="store_true")
    ap.add_argument("--igor")
    ap.add_argument("--reflex")
    ap.add_argument("--blocks", type=int, default=2)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--toolchain", default="nightly-2026-12-26")
    ap.add_argument("--keep-free", type=int, default=100, metavar="GB")
    a = ap.parse_args()
    if a.report:
        return report(a.folder)
    folder, checkout = os.path.abspath(a.folder), os.path.realpath(a.checkout)
    os.mkdir(folder)
    env, _ = clean_environment(folder, checkout, a.toolchain, a.keep_free)
    sysroot = subprocess.run(["rustc", "+" + a.toolchain, "--print=sysroot"], capture_output=True, text=True, check=True).stdout.strip()
    host = os.path.basename(sysroot).split("-", 4)[-1]
    cargo = ["cargo", "+" + a.toolchain, "build", "--locked", f"--jobs={a.jobs}", "--target", host, "--bin", a.program]

    def build(name, flags, more):
        """Everything from nothing, in a folder of its own."""
        with open(os.path.join(folder, name + ".log"), "x") as log:
            subprocess.run(cargo, cwd=checkout, stdout=log, stderr=log, check=True,
                           env=env | PROFILE | more | {"RUSTFLAGS": flags, "CARGO_TARGET_DIR": os.path.join(folder, name, "target")})

    build("igor", FLAGS, {"RUSTC": os.path.abspath(a.igor), "LD_LIBRARY_PATH": sysroot + "/lib", "FRC_IGOR_PHASES": "runtime", "RUSTC_ICE": "0"})
    exports = sorted(glob.glob(os.path.join(folder, "igor", "target", host, "**", "*.frcx"), recursive=True))
    functions, skipped = 0, []
    for export in exports:
        _, printed = spent([a.reflex, "time", export])
        functions += int(printed.split()[0])
    rounds, before, used = [], busy_ticks(), sum(os.times()[2:4])
    start = os.times().elapsed
    for block in range(a.blocks):
        order = ["llvm", "cranelift", "reflex"]
        for turn, arm in enumerate(order + order[::-1]):
            name = f"{arm}-{block}-{turn}"
            if arm == "reflex":
                os.mkdir(os.path.join(folder, name))
                done = [spent([a.reflex, "object", export, os.path.join(folder, name, f"{i}.o")]) for i, export in enumerate(exports)]
                cpu, skipped = sum(seconds for seconds, _ in done), [line for _, printed in done for line in printed.splitlines()]
            else:
                records = os.path.join(folder, name, "records")
                os.makedirs(records)
                build(name, FLAGS + " -Zcodegen-backend=" + arm, {
                    "RUSTC_WRAPPER": os.path.join(os.path.dirname(os.path.abspath(__file__)), "attribute_work.py"), "FRC_RECORDS": records})
                cpu = sum(code_time(records).values())
            rounds.append((arm, cpu, name))
            print(f"{name}: {cpu:.2f} s", flush=True)
    others = share_of_others(before, busy_ticks(), sum(os.times()[2:4]) - used, os.times().elapsed - start)
    with open(os.path.join(folder, "rounds.json"), "x") as f:
        json.dump({"functions": functions + len(skipped), "skipped": skipped, "crates": len(exports), "others": others, "rounds": rounds}, f)
    report(folder)


if __name__ == "__main__":
    main()
