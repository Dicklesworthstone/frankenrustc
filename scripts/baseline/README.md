# Baseline harness

Records what `cargo` with a nightly `rustc` does on a real project. The counts in §0.7 of the [plan](../../COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md) come from these scripts.

| Script | Records |
|---|---|
| `corpus.py` | Whether the projects in [`registries/corpora.toml`](../../registries/corpora.toml) are checked out as fixed there. It also clones them. |
| `measure_cargo.py` | Wall time, CPU time and load average for `check`, `release`, `dev` and incremental builds, and the cost of each `rustc` process |
| `count_instances.py` | How many function copies a release build generates, and how many repeat an earlier one |
| `count_source.py` | Packages, lines and bytes of Rust source in the build graph |
| `rustc_meter.py` | The `RUSTC_WRAPPER` behind `measure_cargo.py` |

```bash
W=<a scratch directory with a few GB free>
./measure_cargo.py "$W" ripgrep --steps mono
./count_instances.py "$W/out/ripgrep"
./count_source.py "$W/src/ripgrep"
```

## What these scripts are not

- **They are not the benchmark harness.** They run each step once, with no comparison, no A/A control and no quiet-host check. `BAS.02` builds the harness that follows the rules of plan §23.1. **No speed claim may rest on a timing from here.**
- The edits of the step `inc` are a comment and an unused function. `BAS.07` collects real edits.
- `count_instances.py` compares functions by printed name. Different functions can print alike.
