#!/usr/bin/env python3
"""Compares what Scalpel and rustc spend on the names of crates, from the same processes (spike K9, plan §26.3).

Usage: compare_names.py RUN...

Each RUN is a new folder in which a project was built once, with Igor as the compiler:
  RUSTC=<frc-igor> FRC_IGOR_PHASES=names CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=RUN/target \\
  RUSTFLAGS="-Zself-profile=RUN/profiles -Zself-profile-events=default" cargo check -j 1
Of several runs, the smallest time counts for each compilation and for each side. A compilation is the same one in another run if
its crate has as many files, tokens and items. Cargo's names for them depend on the folder of the run, and the number of bytes
on the time of day, because some build scripts write it into a source file.

rustc's side is the time of `parse_crate` and `expand_crate` without what they call: procedural macros and the loading of other
crates are not in it. Scalpel's side is reading the files, tokens and items. It is less than what rustc does: it does not
expand macros and does not resolve imports. How many files call macros where items stand is in the report. The columns of a
file are explained in crates/frc-igor/src/names.rs.

Exit code: 0 if there is a result, 2 if nothing was recorded, a compilation has no profile, or the runs did not compile the same.
"""
import concurrent.futures
import os
import pathlib
import re
import sys

from attribute_work import self_times

THRESHOLD = 28
SAME = ("crate", "files", "tokens", "items")
OURS = ("read", "lex", "items")


def rustc_time(profile):
    times = self_times(profile.read_bytes())
    return times["parse_crate"] + times["expand_crate"]


def load(run):
    """What one run recorded: for each compilation its columns, with rustc's time as `rustc`. Those that look the same are one."""
    run, profiles = pathlib.Path(run), {}
    for file in (run / "profiles").glob("*.mm_profdata"):
        profiles[int(re.search(r"-(\d+)\.mm_profdata$", file.name)[1])] = file
    found = []
    for file in (run / "target").rglob("*.names"):
        names, values = (line.split("\t") for line in file.read_text().splitlines())
        found.append({name: value if name == "crate" else int(value) for name, value in zip(names, values, strict=True)})
        if found[-1]["process"] not in profiles:
            raise LookupError(f"{file} has no profile")
    # The profiles of a large project have gigabytes.
    with concurrent.futures.ProcessPoolExecutor(min(16, os.cpu_count() or 1)) as pool:
        times = list(pool.map(rustc_time, [profiles[unit["process"]] for unit in found]))
    units = {}
    for unit, time in zip(found, times, strict=True):
        unit["rustc"], unit["compilations"] = time, 1
        known = units.setdefault(tuple(unit[name] for name in SAME), unit)
        if known is not unit:
            known.update({name: known[name] + value for name, value in unit.items() if name != "crate"})
    return units


def best(runs):
    """One record for each compilation, with the smallest times of all runs."""
    units = {key: dict(unit) for key, unit in runs[0].items()}
    for run in runs[1:]:
        if other := sorted(key[0] for key in units.keys() ^ run.keys()):
            raise LookupError(f"not the same in all runs: {', '.join(other)}")
        for key, unit in run.items():
            known = units[key]
            for side in ("rustc", "first", "fastest"):
                names = [side] if side == "rustc" else [f"{side}_{step}" for step in OURS]
                # The steps of a round stay together, so that they add up to a time that was measured.
                if sum(unit[name] for name in names) < sum(known[name] for name in names):
                    known.update({name: unit[name] for name in names})
    return units


def report(units):
    total = {name: sum(unit[name] for unit in units.values()) for name in next(iter(units.values())) if name != "crate"}
    lines = [f"{total['compilations']} compilations, {total['files']} files, {total['bytes']} bytes, {total['tokens']} tokens, {total['items']} items",
             f"{total['faults']} files with something that Scalpel does not know",
             f"{total['macro_files']} files ({100 * total['macro_files'] / total['files']:.1f}%) call macros where items stand. They have "
             f"{100 * total['macro_file_bytes'] / total['bytes']:.1f}% of the bytes, and the calls themselves {100 * total['macro_input_bytes'] / total['bytes']:.1f}%",
             f"rustc, parse_crate and expand_crate: {total['rustc'] / 1e6:.2f} ms"]
    for side in ("first", "fastest"):
        steps = [total[f"{side}_{step}"] for step in OURS]
        lines.append(f"Scalpel, {side} round: {sum(steps) / 1e6:.2f} ms = " + " + ".join(f"{step} {t / 1e6:.2f}" for step, t in zip(OURS, steps))
                     + f"; rustc takes {total['rustc'] / sum(steps):.1f} times as long (threshold {THRESHOLD})")
    return lines


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    try:
        units = best([load(run) for run in sys.argv[1:]])
    except LookupError as error:
        print(error, file=sys.stderr)
        sys.exit(2)
    if not units:
        print("nothing was recorded", file=sys.stderr)
        sys.exit(2)
    print("\n".join(report(units)))


if __name__ == "__main__":
    main()
