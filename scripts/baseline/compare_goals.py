#!/usr/bin/env python3
"""Reads the trait goals that Igor recorded for a project: does the fast table agree with rustc, and what do goals cost?

Usage: compare_goals.py FOLDER

To record them, build the project with Igor as the compiler:
  RUSTC=<frc-igor> FRC_IGOR_PHASES=goals CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=FOLDER cargo check
Goals that rustc answers without its solver are missing. RUSTFLAGS=-Zdisable-fast-paths adds them, but the times are then
too high. Spike K6 of the plan (§26.3) is answered with this script.

Exit code: 0 if the table agrees, 1 if an answer differs, 2 if nothing was recorded.
"""
import collections
import pathlib
import sys

Goal = collections.namedtuple("Goal", "crate kind count rustc table rule shape empty full lookup environment trait text")


class Recorded:
    """All .goals files below a folder. Times are in nanoseconds."""

    def __init__(self, folder):
        self.goals, self.crates, self.lines, self.bodies, self.empty, self.full = [], 0, 0, 0, 0, 0
        for path in sorted(pathlib.Path(folder).rglob("*.goals")):
            head, *rows = path.read_text().splitlines()
            crate, lines, bodies, empty, full = head.split("\t")
            self.crates += 1
            self.lines += int(lines.split()[0])
            self.bodies += int(bodies.split()[0])
            self.empty += int(empty)
            self.full += int(full)
            for row in rows:
                kind, count, rustc, table, rule, shape, *times, environment, trait, text = row.split("\t")
                self.goals.append(Goal(crate, kind, int(count), rustc, table, rule, shape, *map(int, times), environment, trait, text))


def answered(goal):
    """Whether the table answers. It is asked about the trait of a projection too, but that does not answer the projection."""
    return goal.kind == "trait" and goal.table != "pass"


def wrong(goals):
    return [goal for goal in goals if answered(goal) and goal.table != goal.rustc]


def cost(recorded):
    """What rustc's solver costs and what the rest of type checking costs, in ns for the whole project.

    All bodies were checked twice: starting with an empty cache of the solver, and with the full one. The difference is the
    price of first evaluations. To that comes a cached answer for each evaluation that Igor saw. It does not see all of
    them, which makes the solver's part too small, and the clock around each answer makes it slightly too large."""
    cached = sum(goal.count * goal.full for goal in recorded.goals)
    return recorded.empty - recorded.full, cached, recorded.full - cached


def shares(goals):
    """Decided goals: answered by the table, repeats of a goal without open types, and the rest."""
    decided = [goal for goal in goals if goal.rustc != "maybe"]
    total = sum(goal.count for goal in decided)
    table = sum(goal.count for goal in decided if answered(goal))
    repeats = sum(goal.count - 1 for goal in decided if not answered(goal) and goal.shape != "open")
    return total, table, repeats, total - table - repeats


def weigh(goals, key, value):
    sums = collections.Counter()
    for goal in goals:
        sums[key(goal)] += value(goal)
    return sums.most_common()


def first(goal):
    """The price of the first evaluation. Too high by what other goals would have left in the cache."""
    return max(0, goal.empty - goal.full)


def group(goal):
    if answered(goal):
        return "answered by the table"
    if goal.kind in ("trait", "projection") and goal.trait != "-":
        return f"{goal.kind}, {goal.trait.split('::')[-1]}"
    return goal.kind


def report(recorded):
    goals = recorded.goals
    decided = [goal for goal in goals if goal.rustc != "maybe"]
    asked = sum(1 for goal in goals if answered(goal))
    differ = wrong(goals)
    yield f"{recorded.crates} crates, {recorded.lines} lines, {recorded.bodies} bodies, {len(goals)} distinct goals per crate"
    yield f"the table differs from rustc in {len(differ)} of {asked} answers"
    yield from (f"  {goal.crate}: rustc {goal.rustc}, table {goal.table} ({goal.rule}): {goal.text}" for goal in differ[:30])

    total, table, repeats, rest = shares(goals)
    undecided = sum(goal.count for goal in goals) - total
    yield f"\n{total} decided goals, {total / recorded.bodies:.1f} per body, and {undecided} evaluations without a decision"
    yield f"  table {table / total:.1%}, repeats of closed goals {repeats / total:.1%}, rest {rest / total:.1%}"
    yield from (f"  {n / total:6.1%} {kind}" for kind, n in weigh(decided, lambda goal: goal.kind, lambda goal: goal.count))
    traits = [goal for goal in decided if goal.kind == "trait"]
    rules = weigh(traits, lambda goal: goal.rule if answered(goal) else "left to the solver", lambda goal: goal.count)
    of_traits = sum(n for _, n in rules)
    yield f"\nwhat decides the {of_traits} trait goals"
    yield from (f"  {n / of_traits:6.1%} {rule}" for rule, n in rules)

    yield "\ntype checking"
    parts = zip(("first evaluations", "cached answers", "everything else"), cost(recorded))
    yield from (f"  {ns / recorded.lines:7.0f} ns per line, {ns / recorded.bodies / 1000:6.1f} us per body: {part}" for part, ns in parts)
    prices = weigh(goals, group, first)
    of_prices = sum(n for _, n in prices)
    yield "\nfirst evaluations, each from an empty cache"
    yield from (f"  {n / of_prices:6.1%} {name}" for name, n in prices[:20])
    by_price = sorted(map(first, goals), reverse=True)
    yield f"  the dearest hundredth of the goals takes {sum(by_price[:len(goals) // 100]) / of_prices:.0%} of it"


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    recorded = Recorded(sys.argv[1])
    if not any(answered(goal) for goal in recorded.goals):
        print("no recorded answers of the table", file=sys.stderr)
        return 2
    for line in report(recorded):
        print(line)
    return 1 if wrong(recorded.goals) else 0


if __name__ == "__main__":
    sys.exit(main())
