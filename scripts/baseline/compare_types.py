#!/usr/bin/env python3
"""Adds up what Igor recorded about Cortex's type checker: are the types rustc's, what do they cost, and does the work spread?

Usage: compare_types.py FOLDER [REASONS] [EXAMPLES]

To record them, build the project with Igor as the compiler:
  RUSTC=<frc-igor> FRC_IGOR_PHASES=types CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=FOLDER cargo check
For the part about several workers, add FRC_IGOR_REPLAY=6 and `cargo -j 1`, on a machine that does nothing else. The columns
of a file are explained in crates/frc-igor/src/types.rs. Spike K7 of the plan (§26.3) is answered with this script.

Exit code: 0 if all types that were compared agree, 1 if some differ or a replay failed, 2 if nothing was recorded.
"""
import collections
import pathlib
import statistics
import sys

# Times are in nanoseconds. `clock`, `work` and `longest` are lists: [with empty caches, with full ones].
Sample = collections.namedtuple("Sample", "team name threads clock work longest different asked")


class Crate:
    def __init__(self, text):
        first, *rest = text.splitlines()
        self.name, *numbers = first.split("\t")
        self.all, self.compared, self.exprs, self.types, *times = (int(number.split()[0]) for number in numbers)
        self.ours, self.theirs, self.whole = times[0:2], times[2:4], times[4:6]
        self.samples, self.failed, self.left_out, self.memory = [], [], [], None
        for line in rest:
            columns = line.split("\t")
            if columns[0] == "memory":
                self.memory = [int(kilobytes) for kilobytes in columns[1:]]
            elif columns[0] != "replay":
                self.left_out.append((int(columns[0]), columns[1], columns[2]))
            elif columns[1] == "failed":
                self.failed.append(columns[2])
            else:
                team, name = int(columns[2]), columns[3]
                threads, *times, different, asked = map(int, columns[4:])
                clock, work, longest = times[0::3], times[1::3], times[2::3]
                self.samples.append(Sample(team, name, threads, clock, work, longest, different, asked))

    def median(self, team, value, names="ab"):
        """Of all rounds. `names` chooses between the two measurements that a round has for each number of workers."""
        return statistics.median(value(s) for s in self.samples if s.team == team and s.name in names)


def report_types(crates, reasons, examples):
    bodies, compared = sum(c.all for c in crates), sum(c.compared for c in crates)
    print(f"{len(crates)} crates, {bodies} bodies, {compared} with the same types = {100 * compared / max(bodies, 1):.2f}%, "
          f"{sum(c.exprs for c in crates)} expressions, {sum(c.types for c in crates)} types")
    ours, theirs, whole = ([sum(getattr(c, side)[n] for c in crates) for n in (0, 1)] for side in ("ours", "theirs", "whole"))
    # With FRC_IGOR_TRIES=0 nothing was measured.
    if all(ours):
        for n, caches in enumerate(("empty", "full")):
            print(f"{caches} caches, us per body: Cortex {ours[n] / compared / 1e3:.1f}, rustc {theirs[n] / compared / 1e3:.1f}, "
                  f"ratio {theirs[n] / ours[n]:.1f}; rustc for all bodies {whole[n] / bodies / 1e3:.1f}")
    counts, texts = collections.Counter(), collections.defaultdict(list)
    for crate in crates:
        for count, reason, text in crate.left_out:
            counts[reason] += count
            texts[reason].append(f"{crate.name}: {text}")
    for reason, count in counts.most_common(reasons):
        print(f"{count:6} {reason}")
        for text in texts[reason][:examples]:
            print("         ", text[:400])
    return sum(count for reason, count in counts.items() if reason.startswith("another type"))


def report_replay(crates):
    """The sum over the crates, one after the other, of the medians over the rounds."""
    teams = sorted({sample.team for crate in crates for sample in crate.samples})
    # A crate counts for every number of workers or for none.
    crates = [crate for crate in crates if {sample.team for sample in crate.samples} == set(teams)]
    if not teams or not crates:
        return
    print(f"\nreplay, {len(crates)} crates one after the other, ms")
    print(f"{'':>8}{'empty caches':>32}{'full caches':>46}")
    head = f"{'clock':>12}{'least':>8}{'speedup':>10}{'work':>8}{'a/b':>8}"
    print(f"{'workers':>8}" + head * 2 + f"{'all threads':>14}{'facts':>8}")
    base = None
    for team in teams:
        line, now = f"{team:>8}", []
        for n in (0, 1):
            clock = sum(crate.median(team, lambda s: s.clock[n]) for crate in crates)
            work = sum(crate.median(team, lambda s: s.work[n]) for crate in crates)
            least = sum(crate.median(team, lambda s: max(s.longest[n], s.work[n] / team)) for crate in crates)
            a, b = (sum(crate.median(team, lambda s: s.clock[n], name) for crate in crates) for name in "ab")
            now.append((clock, work))
            old_clock, old_work = (base or now)[n]
            line += f"{clock / 1e6:>12.2f}{least / 1e6:>8.2f}{old_clock / clock:>10.1f}{work / old_work:>8.2f}"
            line += f"{100 * (a / b - 1):>+7.1f}%"
        base = base or now
        samples = [sample for crate in crates for sample in crate.samples if sample.team == team]
        full = sum(sample.threads == team for sample in samples)
        print(line + f"{100 * full / len(samples):>13.0f}%{sum(sample.asked for sample in samples):>8}")


def main():
    if len(sys.argv) not in (2, 3, 4):
        print(__doc__, file=sys.stderr)
        return 2
    reasons, examples = (int(sys.argv[n]) if len(sys.argv) > n else default for n, default in ((2, 20), (3, 1)))
    crates = [Crate(path.read_text()) for path in sorted(pathlib.Path(sys.argv[1]).rglob("*.types"))]
    if not crates:
        print(f"no .types files below {sys.argv[1]}", file=sys.stderr)
        return 2
    wrong = report_types(crates, reasons, examples)
    if any(crate.samples for crate in crates):
        print("\nwork: the time inside of the checks, compared with that of the smallest number of workers\n"
              "least: what no schedule can beat, which is the longest body or the work divided by the workers")
    report_replay(crates)
    large = sorted((crate for crate in crates if crate.samples), key=lambda crate: -crate.exprs)[:3]
    for crate in large:
        print(f"\nonly {crate.name}: {crate.compared} bodies, {crate.exprs} expressions", end="")
        if crate.memory:
            print(", peak memory for these bodies: Cortex {:.1f} MB, rustc {:.1f} MB".format(
                *(kilobytes / 1000 for kilobytes in crate.memory)), end="")
        report_replay([crate])
    different = sum(sample.different for crate in crates for sample in crate.samples)
    failed = [f"{crate.name}: {why}" for crate in crates for why in crate.failed]
    for text in failed:
        print("replay failed:", text)
    if any(crate.samples for crate in crates):
        print(f"\nbodies in which a worker of the replay found other types: {different}")
    return 1 if wrong or different or failed else 0


if __name__ == "__main__":
    sys.exit(main())
