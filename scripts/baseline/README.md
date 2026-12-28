# Measurements of cargo and rustc

`compare_builds.py` is the benchmark harness of plan §23.1. The other scripts record what `cargo` with a nightly `rustc` does on a real project. The counts in §0.7 of the [plan](../../COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md) come from these scripts.

| Script | Records |
|---|---|
| `compare_builds.py` | How many times faster one compiler is than another for the same cold build, with an interval. It refuses to measure, or declares its result void, when a rule of plan §23.1 is broken. |
| `corpus.py` | Whether the projects in [`registries/corpora.toml`](../../registries/corpora.toml) are checked out as fixed there. It also clones them. |
| `measure_cargo.py` | Wall time, CPU time and load average for `check`, `release`, `dev` and incremental builds, and the cost of each `rustc` process |
| `attribute_work.py` | Which share of `rustc`'s work is outlines, bodies, back end and so on, and how long the longest chain of crates is (spike K1). Also the `RUSTC_WRAPPER` that collects the self-profiles for it. |
| `count_instances.py` | How many function copies a release build generates, and how many repeat an earlier one |
| `count_shared_code.py` | How much of the generated code repeats for the same types, for other types, or up to names (spike K2) |
| `count_declaring_bodies.py` | How many function bodies might add an impl, an exported macro or a linker symbol to their crate, and how many do (spike K2). Also the `RUSTC_WRAPPER` that collects the sources for it. |
| `compare_generators.py` | The CPU time for the machine code of one program: LLVM `-O0`, Cranelift and Reflex on the same functions, and the size of what they made (spike K5) |
| `compare_goals.py` | Whether a fast table for trait goals agrees with `rustc` on the goals that Igor recorded, and what they cost (spike K6) |
| `compare_names.py` | What Scalpel and `rustc` spend on the files of the same crates in the same processes, up to the items (spike K9) |
| `count_source.py` | Packages, lines and bytes of Rust source in the build graph |
| `rustc_meter.py` | The `RUSTC_WRAPPER` behind `measure_cargo.py` |

```bash
W=<a scratch directory with a few GB free>
./measure_cargo.py "$W" ripgrep --steps mono
./count_instances.py "$W/out/ripgrep"
./count_source.py "$W/src/ripgrep"
```

## A comparison

```bash
./compare_builds.py <new folder> <checkout> release                          # cargo as shipped against the fastest cargo we know
./compare_builds.py --control --arms default default <new folder> <checkout> release   # must give 1
```

The checkout must lie outside of your home folder if `~/.cargo/config.toml` changes profiles, flags or the number of jobs. `cargo` reads that file for every project below it, and the harness then refuses to run. It writes each run to `runs.jsonl` as it ends and the verdict to `result.json`. Exit code 0 is a result, 1 is void, and 3 means that it did not run.

The host must be quiet from the start to the end: other processes use under 5% of all cores. `--wait 60` gives it an hour to become quiet. On a host that stays busy, `--busy-host` compares the CPU time of the builds instead of how long they take. That may guide work, and it supports no claim.

## What the other scripts are not

- **They are not for speed claims.** `measure_cargo.py` runs each step once, with no comparison, no control and no check of the host. **No speed claim may rest on a timing from it.**
- The edits of the step `inc` are a comment and an unused function. `BAS.07` collects real edits.
- `count_instances.py` compares functions by printed name. Different functions can print alike.
