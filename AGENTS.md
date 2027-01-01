# AGENTS.md — frankenrustc

> Guidelines for AI coding agents working in this Rust codebase.

## Standing Policy: DSR Only — Never GitHub Actions

GitHub Actions must NEVER be used for ANY purpose in this project, including CI, tests, builds, releases, publishing, scheduled jobs and automation. This covers GitHub-hosted runners and self-hosted runners registered with Actions. Use [dsr (Doodlestein Self-Releaser)](https://github.com/Dicklesworthstone/doodlestein_self_releaser) directly instead. If dsr cannot run a required workload, report the exact blocker. Do not switch to Actions.

---

## RULE 0 — THE FUNDAMENTAL OVERRIDE PREROGATIVE

If the owner tells you to do something, even if it goes against what follows below, YOU MUST LISTEN. THE OWNER IS IN CHARGE, NOT YOU.

---

## RULE 0.5 — SUITE-WIDE RULES LIVE IN /data/projects/AGENTS.md

The suite-wide rules in **`/data/projects/AGENTS.md`** bind you here too. Read it. On a machine where the suite lives elsewhere, it is the `AGENTS.md` in the directory that contains this repository. These sections are load-bearing and are not duplicated here, so they cannot drift:

- **Named Reward-Hacking Patterns (ALL FORBIDDEN)**
- **Work-Graph Discipline**
- **Process Control: signal only what you started**
- **Agent Mail process protection** and **coding-agent-search data is sacred**

Three of them decide most often whether a result here is real. A speedup over our own earlier code is **maintenance, not a win**: a win needs `cargo` with the newest nightly running live in the same invocation. **Never weaken a gate to land a change.** And **reporting a loss is a success**: one line, revert, next idea.

---

## RULE 1 — NO FILE DELETION

**YOU ARE NEVER ALLOWED TO DELETE A FILE OR FOLDER WITHOUT EXPRESS PERMISSION,** including files you created yourself. Always ask, and receive clear written permission first.

## Irreversible Git and Filesystem Actions

1. `git reset --hard`, `git clean -fd`, `rm -rf` and any command that can delete or overwrite code or data are forbidden unless the owner gives the exact command and says in the same message that they want the irreversible result.
2. If you are not certain what a command will delete or overwrite, stop and ask.
3. Prefer safe tools: `git status`, `git diff`, copying to a backup.
4. After approval, restate the command, list what it affects, and wait for confirmation. Record the approval, the command and the time.

---

## Branch Policy

- Work only in the single shared checkout on `main`.
- **Never create or use a linked Git worktree.** For isolated checks, export a snapshot of the commit.
- Do not create other branches or pull requests. When publishing, mirror the exact `main` commit to remote `master` without checking it out.

---

## asupersync First

**Owner's rule, 2026-12-27: "we ALWAYS need to use asupersync when there are options and that is a logical choice."**

- [asupersync](https://github.com/Dicklesworthstone/asupersync) is the default for sessions, regions, cancellation, deadlines, budgets, child processes, I/O, timers, channels, services and remote work.
- Functions that perform I/O, block, start work or consume a budget take a `Cx`. No detached task, thread or process: a region owns all work.
- **Compile tasks** run on a compute lane built on `Cx::scoped_cpu`. We design it as an addition to asupersync and offer it upstream (`UCR-01`, plan §25.7). Do not build a private runtime beside asupersync.
- The **lab runtime** is the main tool for testing schedules. `loom` is only for the compute lane's few atomic operations.
- An exception needs a recorded reason **and a measurement**. "It seemed simpler" is not a reason.
- **Nothing from the Tokio ecosystem, anywhere, ever.** The same goes for `rayon` in shipped code.

Read the `asupersync-mega-skill` before you design anything concurrent.

---

## Current Status and Priority

**There is no compiler yet.** What exists is Igor, the bridge to `rustc` (`crates/frc-igor`), the format of its exports (`crates/frc-export`), machine-code encoders (`crates/frc-isa`), a first generator that turns exports into object files (`crates/frc-reflex`), the compute lane (`crates/frc-spark`), a first linker for x86-64 Linux (`crates/frc-suture`, command `frc-ld`), the form of function bodies between checking and machine code (`crates/frc-sinew`), which can be made from exports and carried out by an interpreter, also for whole programs, and from which a second generator in `crates/frc-reflex` makes x86-64 code if asked (`FRC_IGOR_CODEGEN=sinew`), a tool that makes whole programs for x86-64 Linux from Igor's exports with that generator and that linker (`crates/frc-workbench`), a library that asks Cargo what a build consists of, keeps the answer until something changes it, and makes the command line of each `rustc`, build script and test from it (`crates/frc-cargo`), the command `frc` (`crates/frc-cli`) with `frc build`, `frc run` and `frc test` for dev builds on x86-64 Linux and `frc check`, where `rustc`'s front end in Igor still checks every crate, the results of downloaded packages are kept in `~/.cache/frc` for all projects, and everything else goes to Cargo, and four registries (`registries/`). The lexer, parser, macro expansion and names in modules (`crates/frc-scalpel`), the type checker (`crates/frc-cortex`) and the borrow checker (`crates/frc-custody`) are prototypes for the spikes and run inside Igor. Other commands, crates, registries and checks named below describe what the project **will** contain. Each belongs to a task in the plan. Until that task lands, say that the thing does not exist. Never report a check as passed when it did not run.

**Gate G0, Numbers, comes first.** The plan rests on assumptions about how `rustc` spends its time and how independent Rust function bodies are. Ten spikes (plan §26.3) test them before the compiler is built. Take ready G0 work first: `br ready --json`, filtered by the label `G0`. If you take a later gate's task, say why on that task.

---

## Project Mission

`frankenrustc` is a **new Rust compiler in memory-safe Rust**. One process compiles the whole crate graph on every core, from source to a finished executable, and does not repeat work it has done before. The command is `frc`.

**Target:** build complex Rust projects 50 to 100 times faster than `cargo` with the latest nightly `rustc`, accept exactly the programs `rustc` accepts, and produce optimized code. This is a target. No speed has been measured yet.

**The single source of truth is [`COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md`](COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md).** Before you write anything, read Part I, your task's row, and the section it names.

The ideas you need every day:

- **T ≤ W/(p·η) + C.** Wall time falls only with less work (W), a shorter critical chain (C) or busier cores (η). Say which one your change improves.
- **Only the outline follows the crate graph:** names, macros and signatures. Function bodies are independent tasks and never block another crate.
- **Results are reused by the facts they observed,** including facts about things that were absent.
- **rustc is always there.** Igor, the bridge to the pinned `rustc`, supplies any stage we have not qualified and checks the ones we have. A program that is outside frc's reach builds more slowly. It never builds wrongly.

---

## Engineering Doctrine (READ THIS BEFORE WRITING CODE)

These rules come from plan §2.1.

1. **rustc is the definition (C1).** frc never exits 0 for a program the pinned `rustc` rejects. This includes programs rejected only by a denied lint. A registered divergence may reject more, never less.
   - **The same verdict is not the same meaning.** Two front ends can both accept a program and pick different methods or drop orders. Nothing built from an unqualified front end is shipped, or run as a macro or build script (`FRC-INV-26`).
2. **Memory safety is structural (C2).** `unsafe_code = "forbid"` for the workspace. `unsafe` lives only in the boundary crates of plan §25.2. Every site has a `// SAFETY:` note, and every such crate a row in `registries/unsafe.toml`.
3. **Exit 0 means checked (C3).** Every body in the graph has a verdict, reachable or not. Never return early and report errors later.
4. **Determinism (C4).** Output bytes and diagnostics do not depend on thread count, schedule, address layout or hash seed. In-memory handles are never written, hashed or used for ordering.
5. **No silent slow path (C5).** Every use of `rustc`, the system linker or a full relayout is reported with its cause and cost.
6. **Honest numbers (C6).** See "Performance claims".
7. **Fast paths may accept or defer. They never reject (DEC-15).** A rejection always comes from the full algorithm.
8. **Decisions that `rustc` makes, we port.** Coercion order, method lookup, fallback, layout: change the data structures and keep the decisions. This is the last place for cleverness.
9. **No ceremony (C9).** A registry, check or document exists only if a tool or a gate reads it. Do not create status documents, audits or reports that nothing consumes.
10. **Closed dependency universe (C10).** `core`, `alloc`, `std`, suite crates and registered ports. Any other crate needs an admission row with a reason and an exit plan.

### Hot-path rules

- No `HashMap` on a per-token or per-instruction path. Use dense vectors indexed by handle.
- No allocation per node outside an arena. No formatting on a path that may still succeed.
- No serial step over about 10 ms without a written justification.
- One lever per change, with a note on why behaviour is unchanged and a profile that shows the cost it addresses.

---

## Provenance (plan §25.4)

Reading `rustc` is allowed and expected. It is available under MIT or Apache-2.0. ftlc is MIT.

- Ported code keeps the upstream notice and names the upstream path and commit in its header.
- Never copy code from a project whose licence you have not checked.
- **No code under this repository's licence may end up inside users' programs** until the owner answers `OQ-12`. Start code, stack probes and memory routines come from upstream `compiler_builtins`, `std` or the platform.

---

## Code Editing Discipline

- **No script-based changes.** Never run a script that mass-edits code. Make changes by hand, or with parallel subagents for many simple ones.
- **No file proliferation.** Revise files in place. Never create `solver_v2.rs` or `lexer_improved.rs`.
- **The plan is one file and is edited in place.** Identifiers (`DEC-`, `FRC-INV-`, `OQ-`, `R-`, `UCR-`, task IDs) are never renumbered. A changed decision records what was rejected and why.
- **No backwards compatibility.** There are no users yet. Do it the right way with no shims. On-disk formats are versioned from the first byte.
- **Open questions are not yours to settle silently.** Use the default in plan §28 and record that you did. Questions marked *owner* belong to the owner.
- No `todo!()`, `unimplemented!()` or placeholder crates in committed code.

---

## Toolchain and Builds

- Rust 2024 edition, one dated nightly in `rust-toolchain.toml`. That exact `rustc` is also the oracle and the fallback, so moving the pin is its own task (`GOV.05`).
- Cargo only. Cargo builds go through `rch` automatically. Do not call cargo by absolute path to get around it.
- **Igor is a workspace of its own.** It is built inside `crates/frc-igor` on the local machine, because it links the installed compiler. Test it and the format there with `cargo test --release -p frc-igor -p frc-export`. To compare a whole project with plain `rustc`, set `FRC_CORPUS` to its folder and add `-- --include-ignored --nocapture`.
- A refused or lost remote build **did not run**. It is neither a pass nor a failure of the code.
- Large scratch output goes to `${BIG_SCRATCH:-${TMPDIR:-/tmp}}`, never into the repository. Never write a machine-specific path into committed files.

### Checks after substantive changes

```bash
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
python3 scripts/registry_check.py   # unsafe crates, dependencies and the pin
ubs <changed-files>          # before every commit; exit 0 = safe
```

`python3 scripts/check.py` runs all of this except `ubs` on an exported commit, or with `--index` on what you have staged, so nobody's unfinished work counts. It exits with 0 only if every lane passed, and with 2 if one did not run. `--into` names the place for the export: rch builds only below its own root.

**Three outcomes, not two:** passed, failed, **did not run**. Only the first is green. A lane that was skipped, timed out or ran zero tests did not run. Read exit codes. Do not grep output for good news.

---

## Testing Policy (plan §22)

Two errors matter most: **accepting a program `rustc` rejects**, and **miscompiling**. A stronger rung never excuses a weaker one.

| Rung | What it is |
|---|---|
| V0 | Lints, ledgers, dependency edges |
| V1 | Unit and property tests |
| V2 | Each stage compared with `rustc`'s export of that stage |
| V3 | Schedules and crashes: asupersync's lab, `loom` for the compute lane's atomics |
| V4 | The `rustc` `tests/ui` suite, with full denominators |
| V5 | Real projects: build them and run their own tests |
| V6 | Generated and mutated programs, back-end fuzzing |
| V7 | Proofs and exhaustive small-width checks |
| V8 | frc builds frc |

- **An oracle counts only if it catches its seeded defect.**
- Every task has at least one test that a plausible wrong implementation would fail.
- Code and its tests ship together, in the same task.
- If a task's test needs something that only a later task builds, say so on the task and ask the owner of the graph to move the test. Never close the task without it.
- A flaky test is a defect. Fix it. Never retry it into passing.

### Performance claims (plan §23)

- `cargo` with the newest nightly runs live, on the same host, interleaved with frc. Report against both its default and its best tuned configuration.
- At least six ABBA blocks, an A/A control within 2%, observed thread counts, and binaries that report their own digest.
- Every project in the corpus is reported, including losses and fallbacks.
- Development hosts are usually busy. A timing from a busy host is indicative and supports no claim. Never stop another process to make room.

---

## Command-Line Contract

frc is built for agents as much as for people: one JSON envelope, stable exit codes (plan §20.5), errors that say what to do next, explicit counts and truncation markers, deterministic output. Robot output never contains decoration.

---

## Beads (br) and bv

Tasks live in `.beads/`, tracked in git. `br` never runs git.

```bash
br ready --json                              # unblocked work
br show <id>
br update <id> --status in_progress
br close <id> --reason "evidence: ..."       # only with cited evidence
br dep cycles                                # must stay empty
br sync --flush-only                         # then: git add .beads/
bv --robot-triage                            # never run bare `bv`; it blocks
```

- Titles carry the plan's task ID and gate, for example `CUS.01 G1 · ...`. The bead ID contains it too: `frc-cus-01-...`.
- Labels: gate (`G1`), subsystem (`custody`), task (`CUS-01`), size (`size-L`), and `gate`, `spike` or `piece`. `br ready --label G0` lists the ready work of a gate.
- Large tasks have child beads, their pieces (`CTX.06/2`). Work on the pieces. The parent holds the design text and is closed last. A piece waits for its parent's blockers and for its own.
- **One agent owns the graph's structure at a time.** Others change only status, assignee and comments on tasks they have claimed.
- A task closes on evidence, not on belief. Do not close someone else's task.

---

## Agent Mail

- Start with `macro_start_session(human_key=<absolute path of this checkout>, program, model)`.
- Reserve files before editing: `file_reservation_paths(..., reason="<bead id>")`. Release them when done.
- Use the bead ID as `thread_id`. Read your inbox between steps and answer what is asked.
- Never restart, stop, repair or kill the mail service. If it does not respond, retry once and carry on without it.

---

## Other Tools

- **`rg`** for text, **`ast-grep`** when structure matters.
- **`cass`** searches earlier agent sessions. Always `--robot` or `--json`, never bare. Never touch its data.
- **`ubs <files>`** before each commit. On files it does not support, such as Markdown, it exits 3 and says that nothing was checked. That means *did not run*, not *passed*.
- For web requests, identify yourself honestly. Never imitate another product's client to get past a block.

---

## Unexpected Changes in the Working Tree

If `git status` shows edits you did not make, other agents working here made them. This is normal. **Never** stash, revert or overwrite them, and do not stop to ask about them. Treat them as if you had made them yourself.

---

## Session Completion

1. File beads for the remaining work.
2. Run the checks if code changed. Say plainly which ones did not run.
3. Update bead status, with evidence for anything closed.
4. `br sync --flush-only`, then stage `.beads/` together with the code.
5. Commit to `main` and push. Work is not complete until the push succeeds.
6. Hand off: what changed, which checks ran and their results, open risks, next steps.
