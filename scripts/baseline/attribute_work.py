#!/usr/bin/env python3
"""Where the work of a cargo build goes, and how long its chain of crates is (spike K1, plan section 26.3).

usage: attribute_work.py <new folder> <checkout> <check|dev|release>
       attribute_work.py --report <folder>

There are two builds. The first is an ordinary one. It shows how long cargo takes, and how long each build script runs.

The second has this script as RUSTC_WRAPPER, and every rustc process writes a self-profile, from which the wrapper takes the time
per activity. The clock of the profile goes on while a thread waits for a core. So this build runs few processes at a time, and
each does the same work as before with one thread. The report takes the shares within a process from the profile, and the CPU
time of the process from the operating system. It says how far both clocks are apart.

The report gives the share of each class of work, and the longest chains through the graph of crates:

  names          a dependent waits until all names of a crate are known: parsing, macro expansion, imports. Procedural
                 macros and build scripts cost nothing here.
  signatures     the same, with signatures and impls: everything that a dependent has to know about a crate
  outlines       the same, with all other work of rustc that is not about bodies: checks of items, and metadata
  with tools     the same as outlines, but rustc first compiles the procedural macros and build scripts, and they run
  cargo          a dependent waits until its dependency is checked, as it does today
  foreign floor  only the time that build scripts run

A chain counts one core per crate, so it is an upper bound. On a busy host the result is indicative.
"""
import argparse
import collections
import dataclasses
import functools
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compare_builds import LANES, Refused, busy_ticks, clean_environment, share_of_others  # noqa: E402
from rustc_meter import codegen, flag  # noqa: E402

# The first class whose pattern matches the whole name of an activity gets it.
CLASSES = [(name, re.compile(pattern)) for name, pattern in (
    # One thread is inside of these while others do the work: see rustc_codegen_ssa/src/back/write.rs, rustc_interface/src/passes.rs.
    ("waiting", r"LLVM_passes|LLVM_thinlto|codegen_crate|finish_ongoing_codegen|join_worker_thread"),
    ("profiler", r"self_profile_\w+"),
    ("macros", r"expand_proc_macro|derive_macro_expansion|metadata_load_macro"),
    ("link", r"run_linker|link|link_\w+"),
    ("incremental", r"\w*incr_\w+|encode_query_results\w*|\w*dep_graph\w*|\w*incremental\w*"),
    ("metadata", r"metadata_\w+|(generate|write)_crate_metadata\w*|crate_(host_)?hash|write_dep_info"),
    ("back end", r"LLVM_\w+|codegen_(module|unit|thin)\w*|compile_first_CGU_batch|cgu_\w+|fn_abi_\w+|symbol_name|\w*_lto|lto_\w+"
                 r"|write_allocator_module|target_machine_\w+|compute_debuginfo_\w+|\w*distinct\w*|size_estimate|find_cgu_reuse"),
    ("instances", r"items_of_instance|monomorphization_\w+|\w*mono_item\w*|resolve_instance_raw|codegen_select_candidate|layout_\w+|mir_shims"
                  r"|try_normalize_\w+|erase_and_\w+|vtable_\w+|\w*vtable_entries|upstream_\w+|exported_\w+|reachable_\w+|is_reachable_\w+"
                  r"|needs_drop_raw|is_\w+_raw|eval_\w+|\w*valtree\w*|instantiate_and_\w+|codegen_fn_attrs|coerce_unsized_info|is_codegened_item"),
    ("generic MIR passes", r"mir_pass_\w+|optimized_mir|mir_inliner_callees|mir_callgraph_\w+|cross_crate_inlinable|deduced_param_attrs"
                           r"|promoted_mir|is_mir_available"),
    ("bodies", r"typeck_root|type_check_crate|mir_\w+|borrowck_\w+|MIR_checking|thir_\w+|check_(match|liveness|unsafety|tail_calls|transmutes)"
               r"|region_scope_tree|type_op_\w+|evaluate_\w+|method_autoderef_steps|closure_\w+|upvars_mentioned|dropck_\w+|implied_outlives_\w+"
               r"|nested_bodies_within|used_trait_imports|opaque_types_\w+|type_of_opaque\w*|has_ffi_\w+|trivial_const|live_\w+|adt_dtorck_\w+"
               r"|(late_|module_|crate_)?lints?(_\w+)?|check_mod_deathness|misc_checking_3|param_env\w*|lit_to_const"),
    ("item checks", r"check_\w+|compare_impl_item|\w*coheren\w+|orphan_\w+|\w*overlap_check|late_resolve_crate|resolve_(check_unused|report_errors)"
                    r"|\w*lint_checks|lower_to_hir|hir_\w+|\w*privacy\w*|\w*visibilit\w+|drop_ast|AST_validation|misc_checking_1|enforce_\w+"
                    r"|\w*feature_checking|dyn_compat\w+|debugger_visualizers"),
    ("names", r"parse_crate|\w*expand_crate|resolver\w*|resolve_(?!bound_vars)\w*|finalize_\w+|index_ast|module_children|crate\w*|setup_global_ctxt"
              r"|attrs_for_def|\w*lang_items"),
    ("signatures", r"\w*resol\w+|type_of|generics_of|\w*clauses\w*|\w*fn_sig|adt_\w+"
                   r"|associated_\w+|\w*impls?\w*|\w*trait\w*|\w*outlives\w*|\w*variances\w*|\w*specializ\w+|def_\w+|visibility"
                   r"|\w*bounds\w*|defaultness|\w*lookup_\w+|\w*bound_vars\w*|\w*stability\w*|\w*constness"),
)]
# The stages of a crate, and the classes in each. Activities without a class count as signatures, so that the chains come out
# too long and not too short. What is in no stage here belongs to the code.
STAGES = {"names": ("names", "macros"), "signatures": ("signatures", "other"), "outline": ("item checks", "metadata"), "check": ("bodies", "generic MIR passes"), "code": ()}


def class_of(activity):
    return next((name for name, pattern in CLASSES if pattern.fullmatch(activity)), "other")


def activities(record):
    """CPU seconds per activity, without waiting."""
    work = {activity: t for activity, t in record["work"].items() if class_of(activity) != "waiting"}
    scale = record["cpu"] / (sum(work.values()) or 1)
    return {activity: t * scale for activity, t in work.items()}


def by_class(times):
    found = collections.Counter()
    for activity, t in times.items():
        found[class_of(activity)] += t
    return found


def stage_of(name, checked):
    """The stage that a class belongs to. If rustc only checks a crate, it makes no code."""
    return next((stage for stage, names in STAGES.items() if name in names), "check" if checked else "code")


def self_times(profile):
    """Nanoseconds per activity in a self-profile of rustc, without what it called and without waiting for another thread.

    Format 9 and the rule for nested events are those of https://github.com/rust-lang/measureme at d3d4cac (MIT or Apache-2.0):
    `split_streams`, `RawEvent`, `StringTable` and `perform_analysis`.
    """
    if profile[:8] != b"MMPD" + (9).to_bytes(4, "little"):
        raise ValueError("no self-profile in format 9")
    pages, at = ([], [], []), 8
    while at < len(profile):
        kind, size = struct.unpack_from("<BI", profile, at)
        pages[kind].append(profile[at + 5:at + 5 + size])
        at += 5 + size
    events, strings, index = map(b"".join, pages)
    addresses = dict(struct.iter_unpack("<QQ", index[8:]))

    @functools.cache
    def text(at):
        parts = []
        while strings[at] != 0xFF:
            if strings[at] == 0xFE:
                parts.append(name(int.from_bytes(strings[at + 1:at + 9], "little")))
                at += 9
            else:
                end = re.compile(rb"[\xfe\xff]").search(strings, at).start()
                parts.append(strings[at:end].decode(errors="replace"))
                at = end
        return "".join(parts)

    def name(number):
        at = addresses.get(number) if number <= 100_000_001 else number - 100_000_003
        return "<unknown>" if at is None else text(at)

    # An event is written when it ends. Backwards, each one comes before those that it contains.
    times, stacks, waits = collections.Counter(), collections.defaultdict(list), {}
    for at in range(len(events) - 32, 7, -32):
        kind, activity, thread, low_start, low_end, high = struct.unpack_from("<QQIIII", events, at)
        start, end = low_start | high >> 16 << 32, low_end | (high & 0xFFFF) << 32
        if end >= 2**48 - 2:
            continue  # a moment or a count
        stack = stacks[thread]
        while stack and not (stack[-1][0] <= start and end <= stack[-1][1]):
            stack.pop()
        if stack:
            times[stack[-1][2]] -= end - start
        if kind not in waits:
            waits[kind] = name(kind) == "QueryBlocked"
        if not waits[kind]:
            times[activity] += end - start
        stack.append((start, end, activity))
    found = collections.Counter()
    for activity, t in times.items():
        found[name(activity).split("\x1e")[0]] += t
    return found


def without_threads(args):
    """The arguments without `-Zthreads`, which a project may set for itself and which rustc refuses beside `--jobs-frontend`."""
    kept = []
    for arg in args:
        if kept and kept[-1] == "-Z" and arg.startswith("threads="):
            kept.pop()
        elif not arg.startswith("-Zthreads="):
            kept.append(arg)
    return kept


def compile_one(rustc, args, folder):
    """The wrapper: compiles as asked, and leaves one record."""
    if flag(args, "--crate-name") in (None, "___"):  # a question from cargo, not a compilation
        os.execvp(rustc, [rustc] + args)
    with tempfile.TemporaryDirectory(dir=folder) as profiles:
        start = time.time()
        # cargo passes its jobserver as open descriptors, see rustc_meter.py.
        child = subprocess.Popen([rustc, *without_threads(args), "-Zunstable-options", "--jobs-frontend=1", "--jobs-backend=1", "-Zself-profile=" + profiles,
                                  "-Zself-profile-events=default"], close_fds=False)
        _, status, usage = os.wait4(child.pid, 0)
        seconds, code = time.time() - start, os.waitstatus_to_exitcode(status)
        if code:
            sys.exit(code if code > 0 else 128 - code)
        work = collections.Counter()
        for name in os.listdir(profiles):
            with open(os.path.join(profiles, name), "rb") as f:
                work.update({activity: max(0, t) for activity, t in self_times(f.read()).items()})
    values = [(a, args[i + 1]) for i, a in enumerate(args[:-1])]
    record = {
        "package": os.environ.get("CARGO_PKG_NAME"), "version": os.environ.get("CARGO_PKG_VERSION"), "crate": flag(args, "--crate-name"),
        "types": sorted({t for a, v in values if a == "--crate-type" for t in v.split(",")}) or ["bin"],
        "features": sorted(m[1] for a, v in values if a == "--cfg" and (m := re.fullmatch(r'feature="(.*)"', v))),
        "opt": codegen(args, "opt-level") or "0", "checked": "link" not in (flag(args, "--emit") or "link").split(","), "target": flag(args, "--target"),
        "start": start, "seconds": seconds, "cpu": usage.ru_utime + usage.ru_stime, "work": work}
    with open(os.path.join(folder, f"{record['crate']}-{os.getpid()}.json"), "x") as f:
        json.dump(record, f)


@dataclasses.dataclass
class Unit:
    """A node of cargo's graph, with the CPU seconds of each stage."""
    name: str
    kind: str  # lib, bin, tool (a procedural macro or a build script) or run (of a build script)
    needs: list
    names: float = 0.0
    signatures: float = 0.0
    outline: float = 0.0
    check: float = 0.0
    code: float = 0.0  # linking included
    run: float = 0.0  # a build script
    times: dict = dataclasses.field(default_factory=dict)  # per activity


def in_order(units):
    """Every unit after those that it needs."""
    order, state = [], {}
    for root in range(len(units)):
        stack = [(root, False)]
        while stack:
            i, done = stack.pop()
            if done:
                state[i] = "done"
                order.append(i)
            elif i not in state:
                state[i] = "open"
                stack.append((i, True))
                for d in units[i].needs:
                    if state.get(d) == "open":
                        raise ValueError(f"{units[d].name} needs itself")
                    stack.append((d, False))
    return order


def longest(units, until="outline", tools=True):
    """The longest chain until the last crate has passed a stage: its length in seconds, and its units.

    Dependents start when a library has passed that stage. They wait for a tool until it can run, and that needs the code of
    everything below it. Without a stage, only the build scripts count.
    """
    stages = list(STAGES)
    first = stages[:stages.index(until) + 1] if until else []
    nothing = (0.0, ())  # seconds, and the units of the chain as a linked list
    known, ready = {}, {}

    def last(found):
        return max(found, key=lambda chain: chain[0], default=nothing)

    def then(chain, i, cost):
        seconds, path = chain
        return (seconds + cost, path if not cost or path and path[0] == i else (i, path))

    for i in in_order(units):
        u = units[i]
        if u.kind in ("tool", "run") and not tools:
            known[i] = ready[i] = nothing
            continue
        start = last(known[d] for d in u.needs)
        if u.kind == "run":
            known[i] = ready[i] = then(start, i, u.run)
            continue
        known[i] = then(start, i, sum(getattr(u, stage) for stage in first))
        everything = sum(getattr(u, stage) for stage in stages) if until else 0.0
        ready[i] = last([then(start, i, everything), *(ready[d] for d in u.needs)])
        if u.kind == "tool":
            known[i] = ready[i]
    seconds, path = last(known.values())
    chain = []
    while path:
        chain.append(path[0])
        path = path[1]
    return seconds, chain[::-1]


def package(pkg_id):
    """Name and version from `registry+https://...#name@1.0.0`, or from `path+file:///folder/name#1.0.0` if both names are equal."""
    place, _, rest = pkg_id.partition("#")
    return tuple(rest.rsplit("@", 1)) if "@" in rest else (place.rsplit("/", 1)[-1], rest)


def load(folder):
    """The units with their costs, the records, how long cargo took, and the names of units without a record."""
    with open(os.path.join(folder, "units.json")) as f:
        graph = json.load(f)["units"]
    with open(os.path.join(folder, "ordinary", "cargo-timings", "cargo-timing.html")) as f:
        timing = json.loads(re.search(r"const UNIT_DATA = (\[.*?\n\]);", f.read(), re.S)[1])
    wall = max(row["start"] + row["duration"] for row in timing)
    runs = collections.defaultdict(list)
    for row in timing:
        if row["mode"] == "run-custom-build":
            runs[row["name"], row["version"], tuple(sorted(row["features"]))].append(row["duration"])
    records, by_key = [], collections.defaultdict(list)
    for entry in sorted(os.listdir(os.path.join(folder, "records"))):
        with open(os.path.join(folder, "records", entry)) as f:
            records.append(json.load(f))
        r = records[-1]
        by_key[r["package"], r["version"], r["crate"], tuple(r["types"]), tuple(r["features"]), r["opt"], r["checked"]].append(r)
    units, missing = [], []
    for g in graph:
        name, version = package(g["pkg_id"])
        target, features = g["target"], tuple(sorted(g["features"]))
        script = "custom-build" in target["kind"]
        if g["mode"] == "run-custom-build":
            u, found = Unit(name + " (build script runs)", "run", []), runs[name, version, features]
            u.run = max(found, default=0.0)
        else:
            kind = "tool" if script or "proc-macro" in target["kind"] else "bin" if "bin" in target["kind"] else "lib"
            u = Unit(name + " (build script)" * script, kind, [])
            found = by_key[name, version, target["name"].replace("-", "_"), tuple(sorted(target["crate_types"])), features,
                           g["profile"]["opt_level"], g["mode"] == "check"]
            if found:
                r = found.pop() if len(found) > 1 else found[0]
                u.times = activities(r)
                for part, t in by_class(u.times).items():
                    if part != "profiler":
                        stage = stage_of(part, r["checked"])
                        setattr(u, stage, getattr(u, stage) + t)
        u.needs = [d["index"] for d in g["dependencies"]]
        units.append(u)
        if not found:
            missing.append(u.name)
    return units, records, wall, missing


def report(folder):
    units, records, wall, missing = load(folder)
    times = collections.Counter()
    for r in records:
        times.update(activities(r))
    cpu = sum(times.values())
    clock = sum(t for r in records for activity, t in r["work"].items() if class_of(activity) != "waiting") / 1e9
    print(f"{len(units)} units, {len(records)} compilations. cargo took {wall:.1f} s, rustc used {cpu:.1f} s of CPU time.")
    print(f"The clock of the profiles counted {clock:.1f} s without waiting, {clock / cpu:.0%} of the CPU time.")
    if missing:
        print("No record for:", ", ".join(missing))
    for name, t in by_class(times).most_common():
        print(f"  {name:20}{t / cpu:7.2%}")
    print("  largest without a class:", ", ".join([f"{a} {t / cpu:.3%}" for a, t in times.most_common() if class_of(a) == "other"][:5]))
    for title, until, tools in (("names", "names", False), ("signatures", "signatures", False), ("outlines", "outline", False), ("with tools", "outline", True), ("cargo", "check", True),
                                ("foreign floor", None, True)):
        seconds, chain = longest(units, until, tools)
        print(f"{title:14}{seconds:8.2f} s, {seconds / wall:6.1%} of cargo's time, {len(chain)} units: {' > '.join(units[i].name for i in chain[-14:])}")
        if title == "outlines":
            parts = collections.Counter()
            for i in chain:
                parts.update({a: t for a, t in units[i].times.items() if stage_of(class_of(a), False) in ("names", "signatures", "outline")})
            print("  most of it:", ", ".join(f"{a} {t:.2f}" for a, t in parts.most_common(12)))


def main():
    if os.environ.get("FRC_RECORDS"):
        return compile_one(sys.argv[1], sys.argv[2:], os.environ["FRC_RECORDS"])
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("folder")
    ap.add_argument("checkout", nargs="?")
    ap.add_argument("lane", nargs="?", choices=LANES)
    ap.add_argument("--report", action="store_true")
    ap.add_argument("--toolchain", default="nightly")
    ap.add_argument("--profile-jobs", type=int, default=4, metavar="N")
    ap.add_argument("--keep-free", type=int, default=100, metavar="GB")
    a = ap.parse_args()
    if a.report:
        return report(a.folder)
    if not a.lane:
        ap.error("give a folder, a checkout and a lane")
    folder, checkout = os.path.abspath(a.folder), os.path.realpath(a.checkout)
    os.makedirs(os.path.join(folder, "records"))
    try:
        env, _ = clean_environment(folder, checkout, a.toolchain, a.keep_free)
    except Refused as why:
        print(f"did not run: {why}")
        sys.exit(3)
    cargo = ["cargo", "+" + a.toolchain, *LANES[a.lane], "--locked"]
    with open(os.path.join(folder, "units.json"), "x") as f:
        subprocess.run([*cargo, "-Zunstable-options", "--unit-graph"], cwd=checkout, env=env, stdout=f, check=True)
    wrapper = {"RUSTC_WRAPPER": os.path.abspath(__file__), "FRC_RECORDS": os.path.join(folder, "records")}
    for build, options, more in (("ordinary", ["--timings"], {}), ("profiled", [f"--jobs={a.profile_jobs}"], wrapper)):
        ticks, start, used = busy_ticks(), time.monotonic(), sum(os.times()[2:4])
        with open(os.path.join(folder, build + ".log"), "x") as log:
            code = subprocess.run([*cargo, *options], cwd=checkout, env=env | more | {"CARGO_TARGET_DIR": os.path.join(folder, build)}, stdout=log,
                                  stderr=log).returncode
        if code:
            print(f"cargo failed with exit code {code}, see {folder}/{build}.log")
            sys.exit(1)
        others = share_of_others(ticks, busy_ticks(), sum(os.times()[2:4]) - used, time.monotonic() - start)
        print(f"During the {build} build other processes used {others:.0%} of the cores.", flush=True)
    report(folder)


if __name__ == "__main__":
    main()
