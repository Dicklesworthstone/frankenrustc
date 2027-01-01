# frankenrustc

<div align="center">

[![License: MIT + Rider](https://img.shields.io/badge/License-MIT_+_OpenAI/Anthropic_Rider-blue.svg)](./LICENSE)
[![Rust Edition](https://img.shields.io/badge/Rust-2024_Edition-orange.svg)](https://doc.rust-lang.org/edition-guide/rust-2024/)
[![status: design](https://img.shields.io/badge/status-design_stage-yellow.svg)](#status)

**A new Rust compiler in memory-safe Rust. One process compiles your whole crate graph on every core, straight from source to a finished executable, and never does the same work twice.**

</div>

> **Status: there is no compiler here yet.** This repository holds the [plan](./COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md), the task graph, the [rules for contributors](./AGENTS.md) and the first working parts. `rustc` still has to read and check every program. From what it found out, our own parts then make small programs, with all of the standard library, on x86-64 Linux. Every speed below is a target. None has been measured.

## The goal

| | Target against `cargo` with the latest nightly `rustc` |
|---|---|
| Build a large, mostly-Rust project from nothing, optimized | **50 to 100 times faster** |
| Change one function and get a runnable program | under 100 ms, even on a 300-crate workspace |
| Speed of the programs it builds | within 10% of LLVM `-O3` on average |
| Programs accepted | exactly those `rustc` accepts |
| Output | byte-identical on 1 core or 64 |

The command is `frc`. It is meant to drop into an ordinary Cargo project:

```console
$ cd my-project
$ frc build --release        # reads Cargo.toml and Cargo.lock, writes target/release/
$ frc test -p parser         # rechecks only what your edit touched
$ frc why --slowest          # what took the time, and why
```

*This is the planned interface. Today there are `frc build`, `frc run` and `frc test` for dev builds on x86-64 Linux, and `frc check`. In all of them `rustc` still reads and checks every crate. Everything else goes to Cargo, also `--release`, and the output says so.*

## Why Rust builds are slow

It isn't the borrow checker. Most of the cost comes from how the work is organized.

1. **One process per crate.** A crate waits for its dependencies' whole front end, so a 64-core machine spends much of a build with a few busy cores.
2. **The same code is compiled again and again.** Each crate that uses `Vec<u8>` or `HashMap<String, _>` makes and optimizes its own copies.
3. **LLVM removes the same layers of abstraction every time.** An iterator chain arrives as dozens of tiny functions, once per instance.
4. **The output is put together twice:** into object files and archives, then by a linker that reads them all back.
5. **Procedural macros must be built before their users can even be expanded.**

For one example of the second point, take a release build of ripgrep with the nightly from 2026-12-25, leaving out build scripts and macros. `rustc` placed 32,811 copies of functions in the units it hands to LLVM, under only 20,561 different names. The finished program contains 7,231 function symbols.

Being 50 times faster takes **both** far less work and far better use of the cores. Neither is enough alone, and the design attacks both.

### Where it won't be 50 times faster

- **Projects that compile a lot of C.** If a build script spends a minute compiling SQLite or OpenSSL, no Rust compiler can remove that minute. frc can only avoid repeating it on the next build.
- **Tiny programs,** where starting a process is most of the time.
- **Anything that still needs `rustc`'s front end** (see the rungs below).

These cases will be measured and published with the rest.

The main target may also turn out to be too high. Two other AI models reviewed this design independently, and both doubt it for builds from nothing. One expects 15 to 30 times for a mostly-Rust project against a well-tuned nightly. The other would not promise 50 times for complex projects. Both find 50 times realistic for small edits. Those are estimates too. The first gate exists to settle the question before the compiler is built.

Our own measurements have already lowered what the plan requires. On 28 December 2026 the prototype of the borrow checker turned out 5.7 to 6.6 times cheaper than `rustc`'s, and not 7 times. The plan had said in advance what follows from that: a build from nothing now has to be 45 times faster when optimized (it was 50), 40 times for a dev build (50) and 30 times for `cargo check` (40). The 50 to 100 times above stay the goal. Close to half of the work in a `cargo check` has not been measured yet, so these numbers can fall again.

## Why it could work

In December 2026 Rysana released [FTLC](https://github.com/rysana-os/ftlc), a C and C++ compiler that drops the traditional pipeline. Daniel Lemire [measured it](https://lemire.me/blog/2026/12/26/a-c-compiler-that-is-40-times-faster-than-gcc/) at about 40 times faster than GCC on one core, with generated code about 8% slower. He also found projects whose tests no longer passed, and wrote that he would not ship software compiled with it today.

frankenrustc takes the first lesson and is organized around the second.

Rust also has an advantage that C++ lacks. Signatures are explicit and items can come in any order, so once names and signatures are known, **almost every function body can be checked and compiled independently of every other one.** Only that thin outline has to follow the crate graph. The rest is one big pool of parallel work.

## How it works

```
 Cargo.toml, Cargo.lock, *.rs
            │
            ▼
 ┌──────────────  one session, one task pool, every core  ───────────────┐
 │                                                                       │
 │  OUTLINE  follows the crate graph     BODIES  one task each, any order│
 │  names · macros · signatures   ─────► types · borrows · machine code  │
 │        ▲                                          │                   │
 │        │ pinned rustc: fallback and referee       ▼                   │
 │        └───────────────────────────    executable, written directly   │
 └───────────────────────────────────────────────────────────────────────┘
        ▲  reuse everything whose observed facts are unchanged  ▼
                     content-addressed store on disk
```

- **Generic code is optimized once,** before it is instantiated. Instances that would produce the same machine code are compiled once.
- **Results are remembered by what they observed.** Each task records the facts it read, including things it looked for and did not find. If they are unchanged, the result is reused across crates, branches and checkouts.
- **No LLVM, assembler, object files or external linker** on the main path. A one-pass generator serves dev builds and an optimizer serves release builds, on x86-64 and AArch64.
- **Edits patch the executable in place** in dev builds.

## Always correct, progressively faster

A fast compiler that is sometimes wrong is worth nothing, so `rustc` stays in the picture for good. frc handles each crate at the highest rung it has earned:

| Rung | Front end | Back end | When |
|---|---|---|---|
| **R0** | `rustc` | LLVM | The target or flags are outside frc's scope. Until gate G3, also every `--release` build. R0 applies to the whole build. |
| **R1** | `rustc` | frc | The crate uses a feature that frc's front end lacks |
| **R2** | `rustc`, with frc's beside it for comparison | frc | The features work but are still on probation |
| **R3** | frc | frc | Every feature the crate uses has passed qualification |

The rung changes how fast a build is, never whether it is right. Every fallback is shown in the build summary with its cost. Qualification uses the `rustc` test suite, real projects with their own tests, and generated programs that must be rejected.

## Status

| Gate | What you get | State |
|---|---|---|
| **G0 Numbers** | Baselines, and seven experiments that could prove the idea wrong cheaply | started: Igor and the encoders work, the experiments are running |
| **G1 Complete** | Any Cargo project builds with `frc`. Dev builds use `rustc`'s front end and our back end. Release builds still come from `rustc`. | not started |
| **G2 Own front end** | frc checks real crates itself, with `rustc` as referee | not started |
| **G3 Trusted** | The common language is qualified, dev builds and edits meet their targets, and release builds use our optimizer | not started |
| **G4 Optimized** | Release builds meet their targets. Version 1.0. | not started |
| **G5 Fleet** | Results shared between machines | not started |

The first experiments come first for a reason. If the chain of crate outlines is too long, or function bodies are less independent than we think, the plan changes before the compiler is built.

## Built on asupersync

Everything concurrent in frc runs on [asupersync](https://github.com/Dicklesworthstone/asupersync), the structured-concurrency runtime of the FrankenSuite. A build is a region that owns all its work. When it ends or you cancel it, nothing is left running: no build script, no macro host, no half-written file. Its deterministic lab runtime replays schedules to find ordering bugs. There is no Tokio.

## Questions

**Is this a fork of `rustc`?** No. It is a new compiler. It will reuse or port the parts of `rustc` whose exact decisions define which programs compile, such as the trait solver, with their licences and origins recorded.

**Will it replace `rustc`?** No. `rustc` defines what Rust means, and frc measures itself against it.

**Why not just add a faster back end to `rustc`?** Because reading and checking the code is a large part of the cost, and crates would still wait for each other. If checking takes a quarter of a build, a back end that costs nothing makes that build at most 4 times faster.

**Does it support all of Rust?** That is the requirement from the first usable version, because anything frc cannot handle itself goes to `rustc`.

**Can I use it now?** No. Watch the repository, or read the [plan](./COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md) and tell us where it is wrong.

## Repository

| Path | Contents |
|---|---|
| [`COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md`](./COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md) | The whole design: goals, architecture, verification, gates, risks and what would make us stop |
| [`AGENTS.md`](./AGENTS.md) | Rules for people and AI agents working here |
| [`CHANGELOG.md`](./CHANGELOG.md) | What changed |
| [`crates/frc-igor/`](./crates/frc-igor/) | Igor takes `rustc`'s place in a Cargo build and writes down what `rustc` decided about each crate: checked and final bodies, layouts, every function instance and what it calls |
| [`crates/frc-export/`](./crates/frc-export/) | The format of those files: its specification, a reader that has no dependencies, a checker that refuses files that make no sense and says where, and a program that prints them |
| [`crates/frc-isa/`](./crates/frc-isa/) | Machine-code encoders for x86-64 and AArch64, generated from one table each |
| [`crates/frc-reflex/`](./crates/frc-reflex/) | A first code generator for dev builds. It turns Igor's exports into object files for Linux on x86-64 and, so far tested only with small programs, AArch64. With `FRC_IGOR_CODEGEN=1`, Igor uses it inside an ordinary `cargo build`, so far without variables and types in the debug information. Functions that it cannot do go to LLVM. A second generator for x86-64, which starts from Sinew and keeps values in registers, takes its place with `FRC_IGOR_CODEGEN=sinew`. It has code for every function that the programs and tests of ripgrep, fd, hyperfine, eza, just and nushell need in a dev build, and is to replace the first one |
| [`crates/frc-scalpel/`](./crates/frc-scalpel/) | The lexer, a parser for whole files, a pass that finds the items of a file and steps over their bodies, the expansion of whole crates, the meaning of names and lifetimes in modules, imports, signatures and bodies, and which traits each method call can see. It writes the `impl`s of the standard derives. The functions of macro crates are still called by `rustc`. Its results are compared with those of `rustc`. `frc-cortex` reads the items and bodies of a crate off its trees |
| [`crates/frc-cortex/`](./crates/frc-cortex/) | Prototypes of the type checker for function bodies, with a trait solver, and of the checks of items: signatures, well-formed types, `impl`s and lifetimes. Both start from Scalpel's trees. About one in 200 bodies still comes from `rustc`'s tree, and so do the values of constants |
| [`crates/frc-custody/`](./crates/frc-custody/) | Prototypes of the borrow checker and of the two steps before it, which check that patterns fit every value and turn a type-checked function into blocks and actions. Igor gives them the functions, and says what types demand from lifetimes |
| [`crates/frc-sinew/`](./crates/frc-sinew/) | The form that a function's body gets between checking and machine code: its instructions, a verifier and a text form, an importer that makes it from Igor's exports, and an interpreter that carries out single functions and, on x86-64 Linux, whole programs. Reflex's second generator makes code from it |
| [`crates/frc-spark/`](./crates/frc-spark/) | The compute lane: compile tasks on every core, inside one CPU scope of asupersync |
| [`crates/frc-suture/`](./crates/frc-suture/) | Lays out, writes, signs and patches executables, reads ELF objects and archives, and links them. Its command `frc-ld` stands in for `ld` in an ordinary `cargo build` on x86-64 Linux, and hands over to the system's linker what it cannot do. It is not faster than `lld` yet |
| [`crates/frc-cargo/`](./crates/frc-cargo/) | Asks Cargo once which crates a build has, keeps the answer until something changes it, and makes the command line of each `rustc` and build script from it, as Cargo would |
| [`crates/frc-cli/`](./crates/frc-cli/) | The command `frc`. `frc build` makes a dev build of a Cargo project on x86-64 Linux: `rustc`'s front end checks each crate, Reflex makes the machine code and Suture links. It builds again only what changed, puts the results where Cargo puts them, and says at the end who did what. `frc run` and `frc test` then start the program or the tests as Cargo does. A package that Cargo has downloaded is compiled once for all projects of a user, and the result stays in `~/.cache/frc`. What it cannot do yet goes to Cargo, with the reason |
| [`crates/frc-workbench/`](./crates/frc-workbench/) | A tool for trying the parts together, not for users. From Igor's exports it makes a program for x86-64 Linux in one process, without `rustc`'s back end and without another linker: it finds what the program needs, generates the code and links it |
| [`scripts/baseline/`](./scripts/baseline/) | Scripts that record what `cargo` and `rustc` do today |
| [`scripts/check.py`](./scripts/check.py) | Runs every check on an exported commit and says for each whether it passed, failed or did not run |
| [`registries/`](./registries/) | The projects frc is measured on, the crates that may contain `unsafe`, outside dependencies with their reasons, and the files that follow code of other projects. [`scripts/registry_check.py`](./scripts/registry_check.py) compares them with the workspace |
| `.beads/` | The task graph, for [beads_rust](https://github.com/Dicklesworthstone/beads_rust) |

## About Contributions

Please don't take this the wrong way, but I do not accept outside contributions for any of my projects. I simply don't have the mental bandwidth to review anything, and it's my name on the thing, so I'm responsible for any problems it causes; thus, the risk-reward is highly asymmetric from my perspective. I'd also have to worry about other "stakeholders," which seems unwise for tools I mostly make for myself for free. Feel free to submit issues, and even PRs if you want to illustrate a proposed fix, but know I won't merge them directly. Instead, I'll have Claude or Codex review submissions via `gh` and independently decide whether and how to address them. Bug reports in particular are welcome. Sorry if this offends, but I want to avoid wasted time and hurt feelings. I understand this isn't in sync with the prevailing open-source ethos that seeks community contributions, but it's the only way I can move at this velocity and keep my sanity.

## License

[MIT with an OpenAI/Anthropic rider](./LICENSE), the same as FrankenOS. Parts that were ported from other projects, or that follow their code closely, keep the licence and the notice of those projects. [`NOTICE`](./NOTICE) lists them file by file. Today that is mostly `rustc` itself, which is available under MIT or Apache-2.0.
