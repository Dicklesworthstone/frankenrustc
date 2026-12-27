#!/usr/bin/env python3
"""Count the Rust source in a project's build graph as written, before `cfg` and macro expansion.

usage: count_source.py <project-dir> [extra `cargo tree` arguments]

Counts every .rs file of each package in the graph, without its tests, benches, examples and nested packages.
Needs fetched dependencies, since it runs cargo with --offline.
"""
import json
import os
import subprocess
import sys

SKIP = {"tests", "benches", "examples", "target", ".git"}


def cargo(project, *args):
    return subprocess.run(["cargo", *args, "--offline"], cwd=project, capture_output=True, text=True, check=True).stdout


def main():
    project, extra = sys.argv[1], sys.argv[2:]
    packages = json.loads(cargo(project, "metadata", "--format-version", "1"))["packages"]
    used = set()
    for line in cargo(project, "tree", "-e", "normal,build", "--prefix", "none", "-f", "{p}", *extra).splitlines():
        parts = line.split()
        if len(parts) >= 2:
            used.add((parts[0], parts[1].removeprefix("v")))

    rows = []
    for package in packages:
        if (package["name"], package["version"]) not in used:
            continue
        root = os.path.dirname(package["manifest_path"])
        lines = size = 0
        for base, dirs, files in os.walk(root):
            nested = base != root and "Cargo.toml" in files
            if nested or os.path.relpath(base, root).split(os.sep)[0] in SKIP:
                dirs[:] = []
                continue
            for name in files:
                if name.endswith(".rs"):
                    with open(os.path.join(base, name), "rb") as f:
                        text = f.read()
                    lines += text.count(b"\n")
                    size += len(text)
        rows.append({"package": package["name"], "version": package["version"], "local": package["source"] is None, "lines": lines, "bytes": size})

    rows.sort(key=lambda r: -r["lines"])
    print(json.dumps({
        "packages": len(rows),
        "lines": sum(r["lines"] for r in rows),
        "bytes": sum(r["bytes"] for r in rows),
        "local_lines": sum(r["lines"] for r in rows if r["local"]),
        "largest": rows[:10],
    }, indent=2))


if __name__ == "__main__":
    main()
