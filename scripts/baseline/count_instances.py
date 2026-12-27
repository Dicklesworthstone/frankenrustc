#!/usr/bin/env python3
"""Count the function copies a cargo build generates, and how many repeat an earlier one.

usage: count_instances.py <out>/<name>     (a result directory of measure_cargo.py, step "mono")

Host tools (build scripts, procedural macros and their dependencies) are counted apart, because they are not part
of the program. cargo compiles them without optimization in a release build, which is how they are recognized.
Functions are compared by printed name, so different functions that print alike count as one.
"""
import collections
import glob
import gzip
import json
import os
import sys


def main():
    out = sys.argv[1]
    result = {}
    groups = {"target": [], "host": []}
    for path in sorted(glob.glob(os.path.join(out, "mono", "*.gz"))):
        with open(os.path.join(out, "mono.meter", os.path.basename(path)[:-3] + ".json")) as f:
            rec = json.load(f)
        host = rec["crate"].startswith("build_script") or "proc-macro" in rec["types"] or rec["opt"] == "0"
        groups["host" if host else "target"].append(path)
    if not any(groups.values()):
        sys.exit(f"no mono dumps under {out}/mono")
    for group, paths in groups.items():
        copies = pairs = 0
        crates = collections.defaultdict(set)
        for path in paths:
            seen = collections.Counter()
            with gzip.open(path, "rt", errors="replace") as lines:
                for line in lines:
                    # MONO_ITEM fn <name> @@ <unit>[<linkage>] <unit>[<linkage>] ...
                    head, _, units = line.partition(" @@ ")
                    if head.startswith("MONO_ITEM fn "):
                        seen[head[len("MONO_ITEM fn "):]] += max(1, units.count("["))
            copies += sum(seen.values())
            pairs += len(seen)
            for name in seen:
                crates[name].add(path)
        result[group] = {
            "crates": len(paths),
            "copies": copies,
            "distinct_by_name": len(crates),
            "extra_copies_within_a_crate": copies - pairs,
            "extra_copies_between_crates": pairs - len(crates),
        }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
