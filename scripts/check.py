#!/usr/bin/env python3
"""Exports a commit to a new folder and runs every check there, so that unfinished work in the checkout changes nothing.

usage: check.py [COMMIT | --index] [--into FOLDER] [--only LANE,LANE] [--limit MINUTES] [--keep-free GB]

Each lane is a command that also runs by hand. It passed, failed, or did not run, and says how many checks it made. A lane without
a single check did not run. Neither did one whose tool is missing, whose time was up, or whose build was refused by rch.
Exit code: 0 if all lanes passed, 1 if one failed, 2 if none failed and one did not run.

The folder stays: it holds the output of each lane. Cargo's own builds need a folder below the root that rch knows.
"""
import argparse
import collections
import concurrent.futures
import contextlib
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile

Lane = collections.namedtuple("Lane", "name command count folder local refusals", defaults=(".", False, ()))
PYTHON = [sys.executable, "-B"]
LANES = [
    Lane("format", ["cargo", "fmt", "--all", "--", "--check", "--verbose"], r"^Formatting ()"),
    Lane("clippy", ["cargo", "clippy", "--workspace", "--all-targets", "-v", "--", "-D", "warnings"], r"^\s+(?:Checking|Fresh|Dirty) (frc-)"),
    Lane("tests", ["cargo", "test", "--workspace"], r"^test result: ok\. (\d+) passed"),
    # Igor links the installed compiler, so it is always built here.
    Lane("igor", ["cargo", "test", "--release", "-p", "frc-igor", "-p", "frc-export"], r"^test result: ok\. (\d+) passed", "crates/frc-igor", True),
    Lane("registries", PYTHON + ["scripts/registry_check.py"], r"^(\d+) crates agree"),
    Lane("scripts", PYTHON + ["-m", "unittest", "discover", "-s", "scripts"], r"^Ran (\d+) test"),
    Lane("measurements", PYTHON + ["-m", "unittest", "discover", "-s", "scripts/baseline"], r"^Ran (\d+) test"),
]
REFUSED = re.compile(r"^\[RCH\] remote required; refusing|RCH-E\d+", re.M)
# rch could not bring the results back (102), or refused the build: no worker (103), or none with room for it (120).
RCH = (102, 103, 120)


def verdict(lane, code, output):
    """What an exit code and the output of a lane mean: the verdict, the number of checks, and a reason."""
    count = sum(int(n) if n.isdigit() else 1 for n in re.findall(lane.count, output, re.M))
    if code in RCH + lane.refusals or (code and REFUSED.search(output)):
        return "did not run", 0, f"refused with exit code {code}"
    if code:
        return "failed", count, f"exit code {code}"
    if not count:
        return "did not run", 0, "it made no check"
    return "passed", count, ""


def stop(child):
    """Stops a lane and what it started, such as a request that waits in rch's queue."""
    with contextlib.suppress(ProcessLookupError, PermissionError):  # it has just ended by itself; macOS says "not permitted"
        os.killpg(child.pid, signal.SIGTERM)
    child.wait()


def run(lane, root, limit, keep_free):
    log = os.path.join(root, lane.name + ".log")
    if lane.local and shutil.disk_usage(root).free < keep_free * 10**9:
        return "did not run", 0, f"it builds here, and less than {keep_free:g} GB are free"
    env = os.environ | ({} if lane.local else {"RCH_REQUIRE_REMOTE": "1"})
    with open(log, "w") as out:
        try:
            child = subprocess.Popen(lane.command, cwd=os.path.join(root, "tree", lane.folder), env=env, stdin=subprocess.DEVNULL,
                                     stdout=out, stderr=subprocess.STDOUT, start_new_session=True)
        except FileNotFoundError as error:
            return "did not run", 0, f"{error.filename} is missing"
        try:
            code = child.wait(limit * 60)
        except subprocess.TimeoutExpired:
            stop(child)
            return "did not run", 0, f"not done after {limit:g} minutes"
    with open(log, errors="replace") as f:
        return verdict(lane, code, f.read())


def export(repository, commit, root):
    """Writes the files of a commit, or of the index, to `root`/tree. Returns the hash of the tree."""
    git = ["git", "-C", repository]
    name = ["write-tree"] if commit is None else ["rev-parse", "--verify", "--end-of-options", commit + "^{tree}"]
    tree = subprocess.run(git + name, check=True, capture_output=True, text=True).stdout.strip()
    os.mkdir(os.path.join(root, "tree"))
    # Not through a pipe: tar stops reading at the end mark, and git then sometimes dies while it writes the padding.
    archive = os.path.join(os.path.abspath(root), "tree.tar")
    subprocess.run(git + ["archive", "--output", archive, tree], check=True)
    subprocess.run(["tar", "-x", "-f", archive, "-C", os.path.join(root, "tree")], check=True)
    return tree


def check(repository, commit, root, lanes, limit, keep_free):
    print(f"tree {export(repository, commit, root)}, exported to {root}", flush=True)
    codes = set()
    with concurrent.futures.ThreadPoolExecutor(len(lanes)) as pool:
        for lane, result in [(lane, pool.submit(run, lane, root, limit, keep_free)) for lane in lanes]:
            outcome, count, why = result.result()
            codes.add(outcome)
            print(f"{lane.name:14}{outcome:12}{count:6} checks{'  ' + why if why else ''}", flush=True)
    return 1 if "failed" in codes else 2 if "did not run" in codes else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("commit", nargs="?", default="HEAD")
    ap.add_argument("--index", action="store_true", help="check what is staged")
    ap.add_argument("--into", metavar="FOLDER", help="where to make the new folder")
    ap.add_argument("--only", help="run these lanes, separated by commas; the others did not run")
    ap.add_argument("--limit", type=float, default=60, metavar="MINUTES")
    ap.add_argument("--keep-free", type=float, default=100, metavar="GB")
    a = ap.parse_args()
    wanted = a.only.split(",") if a.only else [lane.name for lane in LANES]
    lanes = [lane for lane in LANES if lane.name in wanted]
    if len(lanes) < len(wanted):
        ap.error("there are only the lanes " + ", ".join(lane.name for lane in LANES))
    root = tempfile.mkdtemp(prefix="frc-check-", dir=a.into)
    code = check(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), None if a.index else a.commit, root, lanes, a.limit, a.keep_free)
    left_out = [lane.name for lane in LANES if lane not in lanes]
    if left_out:
        print("not asked for: " + ", ".join(left_out))
    sys.exit(code or (2 if left_out else 0))


if __name__ == "__main__":
    main()
