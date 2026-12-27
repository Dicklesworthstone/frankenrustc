#!/usr/bin/env python3
"""Record what `cargo` with nightly `rustc` does on a project: wall time, CPU time and the cost of every rustc process.

usage: measure_cargo.py <workdir> <name> [<git-url> <commit>] [--jobs N] [--toolchain T] [--steps LIST] [--touch FILE]
                        [-- <cargo package arguments>]

Address and commit of a project in registries/corpora.toml come from there. Its checkout must match the entry, lock file
included, or nothing is measured.

Results go to <workdir>/out/<name>/, which must not exist yet. Files are created exclusively and never overwritten.
Every record holds the load average before and after. A timing from a busy host is indicative and supports no claim
(plan section 23.1).
"""
import argparse
import json
import os
import resource
import shutil
import subprocess
import sys
import time

import corpus

HERE = os.path.dirname(os.path.abspath(__file__))
STEPS = ("check", "release", "dev", "inc", "mono")


def write_new(path, data):
    with open(path, "x") as f:
        f.write(data)


def append(path, text):
    with open(path, "a") as f:
        f.write(text)


def parse():
    argv = sys.argv[1:]
    cut = argv.index("--") if "--" in argv else len(argv)
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("workdir")
    ap.add_argument("name")
    ap.add_argument("url", nargs="?")
    ap.add_argument("commit", nargs="?")
    ap.add_argument("--jobs", default=str(os.cpu_count()))
    ap.add_argument("--toolchain", default="nightly")
    ap.add_argument("--steps", default=",".join(STEPS), help="comma-separated subset, run in this order: " + ",".join(STEPS))
    ap.add_argument("--touch", metavar="FILE", help="source file to edit for the step 'inc', relative to the project")
    a = ap.parse_args(argv[:cut])
    a.steps = a.steps.split(",")
    unknown = set(a.steps) - set(STEPS)
    if unknown:
        ap.error(f"unknown steps: {', '.join(sorted(unknown))}")
    a.project = corpus.entry(a.name)
    if a.project:
        if a.url:
            ap.error(f"{a.name} is in {corpus.MANIFEST}, which fixes its address and commit")
        a.url, a.commit = a.project["url"], a.project["commit"]
    elif not a.commit:
        ap.error(f"{a.name} is not in {corpus.MANIFEST}, so its address and commit are needed")
    return a, argv[cut + 1:]


def main():
    a, package_args = parse()
    out = os.path.join(a.workdir, "out", a.name)
    src = os.path.join(a.workdir, "src", a.name)
    target = os.path.join(a.workdir, "target", a.name)
    env = dict(os.environ, CARGO_INCREMENTAL="0", CARGO_TERM_COLOR="never")
    for key in ("CARGO_BUILD_JOBS", "RUSTFLAGS", "CARGO_TARGET_DIR"):
        env.pop(key, None)
    cargo = ["cargo", "+" + a.toolchain]
    if not os.path.isdir(src):
        subprocess.run(["git", "clone", "-q", a.url, src], check=True)
        subprocess.run(["git", "-C", src, "checkout", "-q", a.commit], check=True)
    wrong = corpus.differences(a.project, src) if a.project else []
    if wrong:
        sys.exit("\n".join(["not measured, because the checkout is not the one in the manifest", *wrong]))
    os.makedirs(out)
    os.makedirs(target)
    # Where cargo is wrapped by a remote build helper, keep this throwaway clone on this host. A build that runs
    # somewhere else cannot be measured here.
    helper_config = os.path.join(src, ".rch", "config.toml")
    os.makedirs(os.path.dirname(helper_config), exist_ok=True)
    with open(helper_config, "a+") as f:
        f.seek(0)
        if "force_local" not in f.read():
            f.write("\n[general]\nforce_local = true\n")

    commit = subprocess.run(["git", "-C", src, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
    version = subprocess.run(["rustc", "+" + a.toolchain, "-Vv"], capture_output=True, text=True, env=env, check=True).stdout
    write_new(os.path.join(out, "meta.json"),
              json.dumps({"url": a.url, "commit": commit, "rustc": version, "jobs": a.jobs, "package_args": package_args}))
    subprocess.run(cargo + ["fetch", "-q"], cwd=src, env=env, check=True)

    def step(label, args, extra=None, target_name=None):
        e = dict(env, RUSTC_WRAPPER=os.path.join(HERE, "rustc_meter.py"))
        e["CARGO_TARGET_DIR"] = os.path.join(target, target_name or label)
        e["FRC_METER_DIR"] = os.path.join(out, label + ".meter")
        os.makedirs(e["FRC_METER_DIR"])
        e.update(extra or {})
        log_path = os.path.join(out, label + ".log")
        load_before, r0, t0 = os.getloadavg(), resource.getrusage(resource.RUSAGE_CHILDREN), time.time()
        with open(log_path, "x") as log:
            code = subprocess.run(cargo + args + ["-j", a.jobs, "--locked"] + package_args, cwd=src, env=e, stdout=log, stderr=log).returncode
        t1, r1 = time.time(), resource.getrusage(resource.RUSAGE_CHILDREN)
        with open(log_path) as log:
            jobserver_ok = "failed to connect to jobserver" not in log.read()
        rec = {"label": label, "exit": code, "jobserver_ok": jobserver_ok, "wall": t1 - t0, "user": r1.ru_utime - r0.ru_utime,
               "sys": r1.ru_stime - r0.ru_stime, "load_before": load_before, "load_after": os.getloadavg()}
        write_new(os.path.join(out, label + ".json"), json.dumps(rec))
        timings = os.path.join(e["CARGO_TARGET_DIR"], "cargo-timings", "cargo-timing.html")
        if os.path.exists(timings):
            shutil.copy(timings, os.path.join(out, label + ".timings.html"))
        print(json.dumps(rec), flush=True)
        if code or not jobserver_ok:
            sys.exit(f"step {label} is not usable, see {log_path}")

    if "check" in a.steps:
        step("check", ["check", "--release", "--timings"])
    if "release" in a.steps:
        step("release", ["build", "--release", "--timings"])
    if "dev" in a.steps:
        step("dev", ["build", "--timings"])
    if "inc" in a.steps and a.touch:
        # A comment and an unused function. Enough to see the fixed cost of a rebuild, and not a stand-in for real edits.
        inc = {"CARGO_INCREMENTAL": "1"}
        edited = os.path.join(src, a.touch)
        step("inc-seed", ["build"], inc, "inc")
        append(edited, "\n// frc baseline edit\n")
        step("inc-comment", ["build"], inc, "inc")
        append(edited, "\n#[allow(dead_code)]\nfn frc_baseline_edit(x: u32) -> u32 { x.wrapping_mul(3) }\n")
        step("inc-function", ["build"], inc, "inc")
    if "mono" in a.steps:
        dumps = os.path.join(out, "mono")
        os.makedirs(dumps)
        step("mono", ["build", "--release"], {"FRC_MONO_DIR": dumps})


if __name__ == "__main__":
    main()
