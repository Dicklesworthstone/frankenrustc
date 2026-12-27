#!/usr/bin/env python3
"""RUSTC_WRAPPER that records the cost of every rustc process cargo starts. Used by measure_cargo.py.

cargo calls it as: rustc_meter.py <rustc> <args...>
It writes one JSON file per compilation into $FRC_METER_DIR and never overwrites one. If $FRC_MONO_DIR is set, it also
stores rustc's list of generated functions there, compressed.

close_fds=False matters. cargo passes its jobserver to rustc as open descriptors. Python closes them by default, and
then every rustc process believes it may use the whole machine, which makes all timings worthless.
"""
import gzip
import json
import os
import subprocess
import sys
import time


def flag(args, name):
    """Value of `name X` or `name=X`, else None."""
    for i, arg in enumerate(args):
        if arg == name and i + 1 < len(args):
            return args[i + 1]
        if arg.startswith(name + "="):
            return arg[len(name) + 1:]
    return None


def codegen(args, key):
    """Value of `-C key=X` or `-Ckey=X`. The last one counts, as in rustc."""
    value = None
    for i, arg in enumerate(args):
        if arg == "-C" and i + 1 < len(args) and args[i + 1].startswith(key + "="):
            value = args[i + 1][len(key) + 1:]
        elif arg.startswith("-C" + key + "="):
            value = arg[len(key) + 3:]
    return value


def main():
    rustc, args = sys.argv[1], sys.argv[2:]
    crate = flag(args, "--crate-name")
    meter_dir = os.environ.get("FRC_METER_DIR")
    if not crate or crate == "___" or not meter_dir:  # a question from cargo, not a compilation
        os.execvp(rustc, [rustc] + args)

    tag = f"{crate}-{codegen(args, 'extra-filename') or ''}-{os.getpid()}"
    mono_dir = os.environ.get("FRC_MONO_DIR")
    start = time.time()
    if mono_dir:
        child = subprocess.Popen([rustc] + args + ["-Zprint-mono-items=yes"], stdout=subprocess.PIPE, close_fds=False)
        with gzip.open(os.path.join(mono_dir, tag + ".gz"), "xb", compresslevel=1) as dump:
            for line in child.stdout:
                (dump if line.startswith(b"MONO_ITEM") else sys.stdout.buffer).write(line)
        sys.stdout.buffer.flush()
    else:
        child = subprocess.Popen([rustc] + args, close_fds=False)
    _, status, usage = os.wait4(child.pid, 0)
    record = {
        "crate": crate,
        "types": [args[i + 1] for i, arg in enumerate(args[:-1]) if arg == "--crate-type"],
        "opt": codegen(args, "opt-level") or "0",
        "emit": flag(args, "--emit"),
        "start": start,
        "end": time.time(),
        "user": usage.ru_utime,
        "sys": usage.ru_stime,
        "maxrss": usage.ru_maxrss,  # KiB on Linux, bytes on macOS
    }
    with open(os.path.join(meter_dir, tag + ".json"), "x") as f:
        json.dump(record, f)
    sys.exit(os.waitstatus_to_exitcode(status))


if __name__ == "__main__":
    main()
