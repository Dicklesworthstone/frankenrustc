# Changelog

All notable changes to frankenrustc are recorded here, newest first. The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Versions will follow [Semantic Versioning](https://semver.org/) once there is something to release.

Speed claims appear here only when they were measured against `cargo` with the then-current nightly `rustc`, in the same run on the same machine.

## [Unreleased]

There is no compiler yet.

### Added

- **Igor**, the bridge to the pinned `rustc` (`crates/frc-igor`). `RUSTC=frc-igor cargo build` works as before and leaves one export per crate: every body as checked and as compiled, types, layouts, constant memory, and each function instance with its symbol, calling convention and resolved callees. For all crates of ripgrep, fd, hyperfine, eza and just (439 compilations), bodies, instances, symbols and panic locations agree with what plain `rustc` says. Exports of linked programs also name the allocator functions that `rustc` adds to them. The export adds 4.5% to 5.0% to the instructions `rustc` executes.
- Reflex as the code generator of an ordinary Cargo build on x86-64 Linux: `FRC_IGOR_CODEGEN=1 RUSTC=frc-igor cargo build`. `rustc` checks and links as usual, and Reflex generates the code of crates without optimization. Panics unwind or abort, as the profile says. Debug information has files, lines and inlined functions, so backtraces, breakpoints and single steps work. It has no variables and types yet, and Igor says so. Single functions that Reflex has no code for go to LLVM and into a second object file, mostly those with inline assembly. Shared libraries go to LLVM as a whole. `FRC_IGOR_TIME=1` prints what went where, and why. Built like this with debug information, as Cargo's dev profile asks for it, the tests of just (2,594), ripgrep (1,389) and eza (715) all pass, as they do with LLVM. So do those of hyperfine (102), tried without debug information. That includes build scripts, procedural macros and test harnesses. nushell consists of 700 crates with 719,000 functions, and 212 of these functions come from LLVM. A shell built like this gave the same answers to 16 commands as one from LLVM. For AArch64 Linux there are only small test programs so far. Eight of them, which panic, clean up, print backtraces and call between the object files of Reflex and LLVM, do the same under `qemu` as with LLVM.
- Machine-code encoders for x86-64 and AArch64 (`crates/frc-isa`), generated from one table per target. Tests encode every row with all registers and at the limits of every immediate, and the `llvm-objdump` of the pinned toolchain has to read the same instruction back.
- The export format, its reader, its checks and a program that prints it (`crates/frc-export`).
- The [comprehensive plan](./COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md): goals, architecture, verification, performance rules, gates, risks and open questions.
- The task graph in `.beads/`, derived from the plan.
- [Rules for contributors and agents](./AGENTS.md), including the rule to use asupersync wherever it is a logical choice.
- [Scripts](./scripts/baseline/) that record what `cargo` and `rustc` do today, and the first counts taken with them (plan §0.7). There is no valid timing yet.
- The answer to spike K2 (plan §26.3), counted on seven projects. Under 2% of function bodies might declare something visible outside. In six of them, 15% to 26% of the code generated in release builds repeats exactly, and 2% in the seventh. 7% to 20% of the rest equals other code. 30% to 41% of what the front end checks is in bodies that equal an earlier one up to names.
- The first answer to spike K1 (plan §26.3), from a busy host. Cargo waits for a chain of crates. If dependents waited for signatures and impls, that chain would be 7 to 18 times shorter, and 15 to 36 times if they waited for names. `rustc`'s split misses the threshold of the plan, so the design now computes signatures on demand and closes names module by module.
- The answer to spike K6 (plan §26.3), from a busy host. Igor's new phase `goals` records each root goal of `rustc`'s type checking, asks a prototype of the fast table the same question, and compares. On nushell with all libraries the table answers 95.9% of the trait goals, and none of 611,770 distinct answers differs from `rustc`'s. The threshold is still missed, because the goals that cost most are others. Plan §11.13 has a new design for them, and `CTX.03` a budget of 35 µs per body.
- `scripts/baseline/compare_goals.py` reads these records. It exits with 1 if an answer differs.
- The answer to spike K5 for x86-64 (plan §26.3), from a busy host. `frc-reflex`, a first code generator, needs 53 µs of CPU time per function for ripgrep and its libraries. LLVM `-O0` needs 10.8 times as long and Cranelift 8.1 times. A `rg` built from its code passes all 386 integration tests. The code is a fifth larger than LLVM's and 1 to 3 times slower. Debug information is missing.
- A [benchmark harness](./scripts/baseline/compare_builds.py) for cold builds: interleaved runs, an interval for the ratio, each arm compared with itself, and refusal when a store is not empty or both arms are the same compiler.
- Registries of the crates that may contain `unsafe` and of outside dependencies, and [a check](./scripts/registry_check.py) that compares them with the workspace. It also refuses Tokio anywhere in the graph, and nightlies that differ from the pin.
- [Seven projects](./registries/corpora.toml) that frc is measured on, fixed by commit and lock file. A project cannot leave the list without a recorded reason.
- `rust-toolchain.toml`, pinned to `nightly-2026-12-26`.
- README, licence and ignore rules.
