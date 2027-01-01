# COMPREHENSIVE PLAN FOR FRANKENRUSTC

*A new Rust compiler in memory-safe Rust. One process compiles the whole crate graph on every core, straight from source to a finished executable, and never does the same work twice. The command is `frc`. The goal is to build complex Rust projects 50 to 100 times faster than `cargo` with the latest nightly `rustc`, while accepting exactly the programs `rustc` accepts and producing optimized code.*

---

## How to read this document

**Tense.** Present tense describes the *design*. No compiler code exists in this repository yet. Statements about things that exist elsewhere carry an evidence tag.

**Evidence tags.** Same vocabulary as FrankenOS:

| Tag | Meaning |
|---|---|
| `[OBSERVED]` | Read in source, or seen on a machine, during the study of 2026-12-26 (§3, Appendix E). |
| `[REPORTED]` | Stated by someone else's document or benchmark. Not reproduced here. |
| `[TARGET]` | A commitment tied to a gate (§26) and a benchmark lane (§23). Not a measurement. |
| `[HYPOTHESIS]` | A bet that may be wrong. Paired with a kill criterion (§27). |
| `[MODEL]` | Arithmetic from stated assumptions. It shows a target is consistent, not that it is met. |
| `[OPEN]` | Unresolved. Listed in §28 with the default that applies until decided. |

**Identifiers.** Decisions `DEC-nn` (§5.6). Invariants `FRC-INV-nn` (Appendix B). Tasks `XXX.nn` (§26.4). Risks `R-nn` (§27). Open questions `OQ-nn` (§28). Language feature classes `F-nn` (Appendix A). Later revisions add numbers and never renumber.

**Reading paths.** With twenty minutes: §0, §5, §26.2, §27. To implement a task: its row in §26.4, then the section it names, then the decisions and invariants that section cites. To review one subsystem: Part I, that subsystem's section, §22 and Appendix B.

**Contents.**

- **Part I, Foundations:** §0 Thesis · §1 Users and product shape · §2 Constraints and non-goals · §3 What we stand on · §4 Prior art · §5 Architecture and decisions
- **Part II, The engine:** §6 Spark (session and scheduler) · §7 Memory, interning, identity · §8 Morgue (memo store and incrementality)
- **Part III, Front end:** §9 Scalpel (source to resolved items) · §10 Marionette (procedural macros and build scripts) · §11 Cortex (types and traits) · §12 Custody (borrow checking) · §13 Constant evaluation · §14 Igor (the rustc bridge)
- **Part IV, Back end:** §15 Sinew (IR and monomorphization) · §16 Reflex (dev code generator) · §17 Brawn (optimizer) · §18 Suture (direct-to-executable linking) · §19 Runtime, unwinding, debug information
- **Part V, Product:** §20 `frc`, Cargo compatibility, diagnostics · §21 Agent interface and observability
- **Part VI, Engineering:** §22 Inquest (verification) · §23 Performance · §24 Advanced techniques, selected and rejected · §25 Workspace, dependencies, provenance · §26 Gates and task graph · §27 Risks and kill criteria · §28 Open questions · §29 Review process
- **Appendices:** A Language feature classes · B Invariant registry · C Morgue object header · D Glossary · E Sources · F Size estimates

---

# Part I — Foundations

## 0. The Thesis

### 0.1 The problem

Coding agents now write Rust faster than `rustc` compiles it. A swarm of twenty agents on one workstation spends most of its wall-clock time waiting for `cargo`. The owner's fleet runs an entire remote-compilation system, with a queue, just to survive this `[OBSERVED: rch, RABS]`.

`rustc` is slow for structural reasons, and none of them is Rust's safety.

1. **The unit of work is a crate, and each crate is a process.** Cargo runs one `rustc` per crate. A dependent can start once its dependency's metadata is written, so the build has a critical path through every crate's *whole* front end. A 64-core machine spends much of a build with a handful of busy cores.
2. **Inside a crate, the front end scales poorly.** The parallel front end has been on by default on nightly since `nightly-2026-11-14`, with two threads. At eight threads the Rust project reports 44% less wall time for `check` and 28% less for `opt`, averaged over single leaf crates `[REPORTED: Rust blog, 2026-11-16]`. Lexing, macro expansion and HIR lowering remain serial `[REPORTED: rustc-dev-guide]`. This is the incumbent we measure against, and it is improving.
3. **The same work is done again and again.** Every crate that uses `Vec<u8>` or `HashMap<String, _>` instantiates and optimizes its own copies. A release build of ripgrep generated code for 32,811 function copies, of which 20,561 were distinct, and the finished executable holds 7,231 function symbols `[OBSERVED, §0.7]`. Metadata is encoded and decoded at each crate boundary. Every process sets up from nothing.
4. **LLVM is asked to undo Rust's abstraction, one instance at a time.** An iterator chain arrives as dozens of tiny functions. LLVM inlines and simplifies the same standard-library layers for each instance.
5. **The output is assembled twice.** Code goes to object files, into archives, then through a general-purpose linker that parses it all back.
6. **Procedural macros sit on the critical path.** `syn`, `quote` and a derive crate must be built and linked before most of a typical graph can even be expanded.

### 0.2 Why now: the ftlc result

On 2026-12-25 Rysana released FTLC, a C and C++ compiler that removes the pipeline: headers are read once, and there are no object files, no assembler and no linker. Daniel Lemire measured it independently `[REPORTED]`. Compiling 13 libraries at `-O3` on **one core** took 169 s with GCC 16.2 and 4.1 s with FTLC, or 41 times less. FTLC compiling itself, about 225,000 lines, took 483 s with GCC, 11.7 s with FTLC on one core and 2.3 s on all cores. The generated code averaged 8% slower across those libraries.

He also found what such a project gets wrong first. Only 386 of 462 `ada` tests and 15 of 27 CRoaring tests passed, and he wrote: "I would not ship software compiled with FTLC today."

Both halves matter here. The speed is real, and it comes from design more than from cores. The correctness gap is what happens when a compiler replaces its reference all at once. This plan takes the first and is organized to avoid the second (§0.4, bet B6).

### 0.3 What makes Rust different, in our favour

FTLC parses and checks C++ on one thread, because C++ has to be read in order `[OBSERVED]`. Rust does not:

- **Items are order-independent.** A module's declarations can be collected in any order.
- **Signatures are explicit.** Once every signature in reach is known, each function body can be type-checked, borrow-checked, lowered and compiled independently of every other body. The exceptions are few and enumerable (§11.6).
- **Generics are checked once,** before instantiation. C++ templates are re-checked per instantiation.
- **Coherence and the orphan rule bound what a crate can see.** The impls visible to a crate are those of its dependency closure, fixed when those crates' declarations are complete. Bodies are not needed.
- **`&mut T` is exclusive.** The optimizer gets alias facts for parameters that a C compiler has to prove (§17.8).

So the only work that must follow the crate graph is the *outline*: names, macros and signatures. Everything else, and that is most of the work, is one large pool of independent tasks. That is what makes 64 cores useful.

### 0.4 The eight bets

| # | Bet | Statement | Why it is feasible | Kill criterion (§27) |
|---|---|---|---|---|
| **B1** | **One process, one graph, every core** | The whole crate graph is one parallel program. Tasks are functions and items, never crates. Dependents wait for outlines, never for bodies. | Rust's explicit signatures (§0.3). ftlc shows closed-world compilation works at scale `[OBSERVED]`. | R-01: our own measured outline chain exceeds 1/100 of `cargo` wall time on corpus L after two redesigns. A 50× build has 1/50 in total, so the chain may take at most half of it. |
| **B2** | **Never do the same work twice** | Every expensive result is stored in the Morgue under the facts it actually observed: expansions, body verdicts, optimized functions. Reuse crosses crates, projects, branches and machines. | ftlc's function memo and pre-lexed library image `[OBSERVED]`; constructive traces from build-system theory. | R-02: a stale hit survives verify mode after the observation model is complete. |
| **B3** | **Straight to machine code** | One IR, two code generators, no LLVM, no assembler, no object files, no external linker on the main path. | TPDE reports 8 to 24 times LLVM `-O0` compile speed at similar run time `[REPORTED]`. ftlc optimizes at `-O3` quality in a fraction of GCC's time `[REPORTED]`. | R-03: Reflex is under 8× LLVM `-O0` throughput, or Brawn's output is over 1.25× LLVM `-O3` run time after its second campaign. |
| **B4** | **Optimize generics once** | Generic bodies are inlined and simplified *before* monomorphization, and instances whose bodies are then equal are compiled once. | Most instance work is repeated standard-library layers. Beyond exact repeats, 7 to 20% of the generated code equals other code of the same program `[OBSERVED]` (§15.4, K2). | R-04: the passes on generic bodies make instantiated bodies less than 30% smaller. |
| **B5** | **The executable is a living artifact** | The output file has a stable layout with slack and a relocation index. An edit patches changed functions in place. | Direct layout means we own every byte (§18.4). | R-05: patch rate under 90% on the edit corpus. Fall back to a full relayout, which must itself stay under 100 ms. |
| **B6** | **Always correct, progressively faster** | `rustc` is the definition of Rust. A bridge into the pinned `rustc`, called Igor, can supply any front-end stage from the first day and check every stage for good. A language feature moves to frc's own checker only after qualification. | `rustc_driver` and `rustc_public` exist `[OBSERVED]`. rust-analyzer already shares rustc's trait solver as a library `[REPORTED]`. | None. This is a constraint (C1). |
| **B7** | **The compiler is deterministic** | Same inputs give the same bytes at any thread count and under any schedule. The scheduler runs inside a deterministic laboratory that explores interleavings. | asupersync's lab runtime and schedule exploration `[OBSERVED]`. | None. This is a constraint (C4). |
| **B8** | **Memory-safe compiler** | Ordinary crates forbid `unsafe`. The few boundary crates (mapped files, executable pages, SIMD kernels, arenas) are ledgered. | The suite does this already `[OBSERVED]`. | None. This is a constraint (C2). |

### 0.5 The speed equation

Wall time on *p* cores obeys Brent's bound:

```
T(p)  ≤  W / (p · η)  +  C
```

*W* is total CPU work, *C* is the longest chain of tasks that must run in order, and η is the fraction of core time doing useful work. A speedup over `cargo` therefore comes from exactly three places: **less work** (W), **a shorter chain** (C), **busier cores** (η). Each subsystem below states which one it attacks.

The equation also gives a hard rule. If `cargo` takes 60 s and we want 50×, the budget is 1.2 s in total. **Any serial step longer than about 10 ms needs a justification, and the critical chain gets at most half of the budget.** For small projects that is severe: if `cargo` takes 10 s, frc has 0.2 s in total and about 0.1 s for its chain. That single constraint shapes most of the design.

**A worked budget** `[MODEL]`. Take a large project: 100 MB of source as written, of which 1.0 M lines remain after `cfg`, 1.8 M after macro expansion, 60,000 function bodies, 120,000 reachable instances. These inputs are assumptions. nushell, a real 612-package graph, is already larger as written: 236 MB and 6.7 M lines, much of it generated tables and code for other platforms `[OBSERVED, §0.7]`. It has 233,670 function bodies after expansion, and `rustc` generates 336,813 different functions for a release build and 530,032 for a dev build `[OBSERVED]`. So the largest project in our corpus is about four times the size of this model, and its budget grows with it.

| Work | Assumed unit cost | Core-seconds |
|---|---|---|
| Lex 100 MB | 1 GB/s per core | 0.1 |
| Parse 1.8 M lines | 5 M lines/s | 0.4 |
| Expansion and name resolution | | 1.5 |
| Outlines: signatures, impl index, coherence | | 1.0 |
| Type-check bodies, 1.8 M lines | 0.4 M lines/s | 4.5 |
| Borrow-check | | 1.5 |
| Lower to Sinew | | 1.5 |
| Dev code generation, 120,000 instances | 60 µs each | 7.2 |
| Debug information | | 1.0 |
| Layout, relocation, write, sign | | 0.3 |
| **Dev total** | | **≈ 19** |
| Release instead of dev code generation: 40,000 functions after inlining | 1.2 ms each | 48 |
| **Release total** | | **≈ 60** |

On 64 cores at η = 0.55 with C = 0.2 s, the dev build takes about 0.75 s and the release build about 1.9 s. A graph of this size takes `cargo` tens of seconds for dev and one to several minutes for release. The 50 to 100× target is thus consistent with the arithmetic *if* these unit costs are met, and every one of them is a gate in §23.3.

There is one outside check. ftlc's own build costs about 52 µs of one core per C++ line at `-O3` (11.7 s for 225,000 lines) `[REPORTED]`. The release row works out to about 33 µs per expanded line. That is ambitious, and in range.

**Where 50× will not happen.** Tiny programs, where process start dominates both sides. Graphs whose critical path is a C build script such as a vendored OpenSSL: the C compiler's time is not ours, until the Morgue holds its output (§10.10). These cases are reported and never excluded from the results (§23.1).

### 0.6 What "done" looks like

All `[TARGET]`, with the lanes in §23.2 and gates in §26.2.

1. `frc build --release` on a 300-crate workspace with an empty store finishes at least 45× sooner than `cargo build --release` on the same 64-core machine, if the workspace does not wait for a C compiler (§10.10).
2. A one-line edit in the middle of that graph produces a runnable dev executable at least 50× sooner than `cargo`, and in under 100 ms. On a small project, where `cargo` needs about one second, 50× means about 20 ms.
3. Every program that `rustc` rejects is rejected. Every program that `rustc` accepts builds, at worst at `rustc` speed.
4. Release output runs within 10% of LLVM `-O3`, geometric mean.
5. The same inputs give a byte-identical executable on 1, 36 or 64 cores.
6. `frc why` explains any second of a build: what ran, what it waited for, what was reused and why.

### 0.7 What we measured

Counts and sizes, taken on 2026-12-26 with `rustc 1.103.0-nightly (6f5af70d5 2026-12-25)`. They do not depend on machine load. The scripts that produced them are in `scripts/baseline/`.

| `[OBSERVED]` | ripgrep `496a9db8` | nushell `b72ec21e` |
|---|---|---|
| Packages in the build graph | 39 | 612 |
| Rust source as written, dependencies included | 590,691 lines, 18.7 MB | 6,690,154 lines, 235.8 MB |
| of which in the project's own workspace | 49,866 lines | 389,082 lines |
| Function copies generated by a release build, host tools excluded | 32,811 | not counted |
| of which distinct, by printed name | 20,561 | |
| extra copies in other codegen units of the same crate | 8,122 | |
| extra copies in other crates | 4,128 | |
| Function symbols in the finished executable | 7,231 (2.69 MB of code) | |

**There is no valid timing yet.** We timed both projects and threw the results away. The first harness closed the descriptors through which `cargo` limits its `rustc` processes, and the host was busy with other work throughout. With the fault repaired, one release build of ripgrep took 111 s of wall time and 320 CPU-seconds, at a load average of about 125. The faulty run had taken 27 s and 191 CPU-seconds at a load of about 65. Even CPU time moved by a factor of 1.7. That is why quiet hosts (`BAS.05`) come before any timing, why `BAS.03` is in the first gate, and why this plan contains no measured speed ratio.

**What the counts say.**

1. **Most generated functions do not survive.** 20,561 distinct functions are generated. The executable has 7,231 function symbols, and that includes the runtime part of `std`, which was not generated here. Inlining early and generating code only for what remains avoids most of that work.
2. **37% of all copies repeat a function that already exists.** One table of instances for the whole program removes them. In bytes the saving is smaller, because repeated functions tend to be small: a reviewer found that 13% of the machine code in the release archives, and 23% in the dev archives, repeats earlier code byte for byte `[REPORTED: review, 2026-12-27]`.
3. **Real graphs are large as written.** nushell's 6.7 million lines include generated tables and code for other platforms. Reading and discarding text quickly matters.

### 0.8 Two multipliers

Away from the critical chain, a speedup is the product of two ratios: how much less CPU work we do, and how many more cores we keep busy. Suppose frc keeps 35 cores busy on average, which is η = 0.55 on 64. Then the work has to shrink by this much:

| Cores `cargo` keeps busy on average | for 50× | for 100× |
|---|---|---|
| 5 | 7× | 14× |
| 8 | 11× | 23× |
| 12 | 17× | 34× |

`BAS.03` measures which row applies to which project. The table ignores the chain, which for `check` on small projects is probably the binding limit.

**Where ten times less work can come from** in the back end of a release build, using ripgrep's counts:

| Source | Factor | Basis |
|---|---|---|
| Never generate the same instance twice | 1.2 to 1.35 | 15 to 26% of the generated IR repeats exactly in six projects `[OBSERVED]`, K2. In the seventh, asupersync, most code is in one crate and only 2% repeats. For ripgrep the factor is 1.6 by number of copies `[OBSERVED]` and 1.15 by bytes of machine code `[REPORTED: review]`. |
| Generate code only for functions that survive inlining | up to 2.8 | 20,561 / 7,231 `[OBSERVED]`. An upper bound, because inlined code still has to be optimized once inside its callers. |
| Cheaper work per remaining function: no LLVM, no per-instance clean-up of library layers, no object files | 2 to 3 needed | `[HYPOTHESIS]` for release, lane P8. For dev code K5 measured 10.8 `[OBSERVED, busy host]`. |
| Compile equal bodies once (§15.4) | 1.05 to 1.2 | 7 to 20% of the IR that is left equals other code `[OBSERVED]`, K2. Where we measured it, LLVM's saving in CPU time was a little over half of the share of IR. |

So the back end does not need a code generator ten times faster than LLVM. It needs one about three times faster, doing a quarter to a third of the jobs. In a dev build there is less inlining to exploit, exact repeats are only 8 to 9% of the IR `[OBSERVED]` (K2), and the generator itself must carry more of the factor. That is why Reflex has the harder per-function target (§16.1).

**The front end has no such list, and this is the weakest point of the thesis.** `rustc` already checks each generic function once, so there are no duplicate instances to remove. Suppose `cargo` keeps 7 cores busy, so that 50× needs 10× less work, and take eza, where parsing, names, signatures and checks are 30% of a release build `[OBSERVED, busy host]` (K1). If the rest shrinks by 12×, it still costs 6% of the old total. That leaves 4% for the front end, which must become **about 7 times cheaper** per line. In ripgrep and just the share is 15 to 17%, and the same sum asks for a factor of 5 to 6. If the back end shrinks by only 10×, the front end must do the same. In a `check` build, where everything is front end, it is always the full 10×. The candidates:

| Candidate | What it removes | Evidence |
|---|---|---|
| One process | Start-up, metadata encoding and decoding, and repeated interning, once per crate | `[HYPOTHESIS]`. K1 reads the share from self-profiles. |
| No query system on hot paths (DEC-06) | Hashing, locking and dependency recording per query | `[HYPOTHESIS]`, K1 |
| Verdict only (DEC-14) | Diagnostic data that is built and never printed, blame tracking in borrow checking | `[HYPOTHESIS]`, `CUS.01` |
| Region constraints without types (§12.10) | Most of the 72 to 77% of borrow checking that collects them. Borrow checking is 23 and 27% of a `check` build in two crates, and 15 to 19% in whole projects. | `[OBSERVED, busy host]`: K8 measured a factor of 5.7 to 6.6 for all of borrow checking. |
| Fast answers for common trait goals (§11.13) | 96 to 97% of trait goals, but only 18 to 28% of the time in `rustc`'s solver. With the redesign of §11.13 more than half of that time. | `[OBSERVED, busy host]` for the first part, K6. `[MODEL]` for the second. |
| Compact data, one arena per body | Cache misses and page faults | `[HYPOTHESIS]`, `CTX.10` |
| Check bodies that differ only in names once (§11.8) | At most 30 to 41% of the tokens after expansion, so a factor of at most 1.4 to 1.7 | `[OBSERVED]` upper bound, K2. `CTX.15` measures how much of it is left. |

**Spike K7** (`CTX.10`) attacks the question directly. It checks real bodies from `regex-automata`, `serde_core` and an async crate with a minimal version of our design, with outlines supplied by Igor, and compares the CPU time with `rustc`'s for the same bodies. If K1, K6 and K7 together cannot make the factor plausible, the cold targets come down at G0, before the front end is written. The edit, second-checkout and test lanes rest on reuse and do not depend on this factor.

**What K7 found, and what it does not cover.** On a busy host Cortex needs 9 times less CPU time than `rustc`'s type checker for the bodies of ripgrep with all its libraries: 9.1, 9.4 and 9.2 in three runs `[OBSERVED, busy host]`. One run on asupersync gave 10.7. In ripgrep, just, eza, nushell and asupersync it gives the same types for 717,688 of 717,895 bodies, and none differs. The others have inline assembly, except for 9. So the factor of 7 is met for type checking of bodies, and only there.

This section used to say 8 to 12 times. That was too good, for a reason that matters more than the number: **the prototype did not check enough.** K7 had asked whether correct programs get the right types. Nobody had asked what happens to a wrong one. On 29 December 2026 it turned out that Cortex accepted any cast, among other things, and let 1,951 of the 9,024 wrong bodies in `rustc`'s `tests/ui` through. A check that does not exist costs no time. With the missing checks Cortex needs 15% more time, and that is the whole difference between 10.6 and 9.2. The lesson holds for every spike that measures a checker: count what it refuses before believing what it costs (§26.3 has the test for that, errors planted into real programs).

`rustc` still does more in that time. It finds what closures capture, and so whether a closure is `Send` or `Copy`, and it runs lints. Nobody has measured how much that is, so the true factor is still lower by an unknown amount. A busy host flatters the factor as well, because load slows `rustc` more than Cortex. In three early runs on ripgrep `rustc` needed 116, 142 and 275 µs per body, and the factors were 10.5, 12.0 and 15.9 `[OBSERVED, busy host]`. So a quiet host may show less. Type checking of bodies is 17, 20 and 28% of the CPU time of a `check` build of ripgrep, nushell and asupersync (K1). If it cost nothing, these builds would need 1.2, 1.2 and 1.4 times less. With a factor of 9 there, the rest of the front end must become 6.4 to 6.7 times cheaper for a factor of 7 in all.

**K8, K9 and K10 miss their thresholds, and the cold targets came down.** Custody checks borrows with 5.7 (ripgrep) and 6.6 times (asupersync) less CPU time than `rustc` `[OBSERVED, busy host]`, and K8 asked for 7. A second run by someone other than the author gave 5.7 and 6.4. All factors of this section are against the pinned nightly with its defaults, which are the new trait solver and Polonius alpha (§3.1). Stable `rustc` uses neither by default, and nobody has compared with it. Reading names is 20 to 30 times cheaper, and K9 asked for 28 everywhere (§26.3). Signatures, checks of items, checks of patterns and MIR are together 5.6 times cheaper for ripgrep and just and 7.0 times for asupersync, and K10 asked for 5.7. The table puts what was measured into the model of this section: 35 busy cores for frc and 7 for `cargo`, a factor of 10 for the types of bodies (K7), 5.7 for borrows (K8), 5.6 for items and MIR (K10), 10.8 for the back end of dev builds (K5), and the 12 assumed above for release. The rest of the front end is what nobody has measured: macros, imports, names inside of bodies, lints, privacy, metadata. It stands in the table with 5.0, the lowest factor found for any part so far, and with the 7 of the thresholds. Shares are from the self-profiles of K1, split by the names of the activities:

| Build | Types of bodies | Borrows | Items and MIR | Rest of the front end | Back end, tools included | Faster by, rest at 5.0 | Rest at 7 |
|---|---|---|---|---|---|---|---|
| ripgrep, check | 21% | 19% | 16% | 30% | 14% | 32× | 36× |
| nushell, check | 22% | 17% | 15% | 25% | 21% | 34× | 37× |
| asupersync, check | 30% | 15% | 18% | 22% | 15% | 34× | 37× |
| ripgrep, dev | 7% | 4% | 6% | 15% | 68% | 42× | 45× |
| nushell, dev | 9% | 7% | 6% | 12% | 66% | 42× | 45× |
| eza, release | 6% | 6% | 5% | 9% | 74% | 47× | 50× |
| just, release | 3% | 3% | 2% | 5% | 87% | 53× | 54× |
| ripgrep, release | 3% | 2% | 2% | 3% | 91% | 54× | 55× |

The targets of §23.2 are the lowest value of each kind of build, rounded down to a multiple of five: 30× for `check`, 40× for dev and 45× for release. They were 40×, 50× and 50×, which stay as the stretch. They were set after K8, with everything else at 5.7. K10 was to lower them again if it stayed below that. With its 5.6 in the table and the rest at 5.0 the same three numbers come out, so they stay. A repeat on ripgrep with the allocator and the optimization that both sides would ship with gave 5.5 for borrows and 5.4 for items and MIR (§26.3). The types of bodies are at 9.2 since Cortex also refuses wrong ones. With all three in the table, no value falls by more than 1.2, the lowest ones are 31×, 42× and 47×, and the three targets stay. They hold as long as the rest becomes at least 4.5 times cheaper. `[MODEL]` is all that this is. It leaves out the chain, which K1 found too long, the 7 busy cores are an assumption until `BAS.03` has run on a quiet host, and no part of the release back end exists. **A quarter of a `check` build still has no measurement**, 22 to 30% in the three projects. The largest single activity in it is expansion, with 4 to 5% of the build.

### 0.9 What this section does not claim

Nothing here has been built. The back-end factors are ratios of counts, some of them from one project, and are not independent of one another. The 30% share and the 7 busy cores are chosen to show the arithmetic. Two outside reviewers, both AI models, doubt the cold targets (§23.2). One expects 15 to 30× for cold release builds of pure Rust. The other would fund the experiment on selected Rust-heavy programs and would promise neither 50× nor 100× for complex projects. Both consider 50× plausible for body edits. The incumbent will also be faster by the time any lane runs, which is why every lane runs it live (§23.1).

---

## 1. Users and Product Shape

### 1.1 Who it is for

| Persona | What they need first |
|---|---|
| **P1, the coding agent.** Runs `check`, `test` and `build` hundreds of times a day. Reads errors literally. | Sub-second answers, structured diagnostics, exit codes that mean one thing. |
| **P2, the swarm operator.** Many agents, a few big machines, one shared toolchain. | Shared reuse across checkouts, bounded memory and cores, no build queue. |
| **P3, the Rust developer.** An ordinary Cargo project. | `cargo frc build` works, or says exactly why it used `rustc`. |
| **P4, the suite itself.** FrankenOS wants a native compiler with no C++ in it. franken_engine and franken_lean want a fast JIT back end. | Reflex and Suture usable as libraries. |

### 1.2 Workflows

- **WF-1, first build.** `cd project && frc build`. No configuration. Reads `Cargo.toml` and `Cargo.lock`. Writes `target/debug/<bin>`.
- **WF-2, the edit loop.** An agent changes one function and runs `frc test -p crate name`. The answer arrives in well under a second, with only the affected bodies rechecked.
- **WF-3, release.** `frc build --release`. Optimized, reproducible, runnable without frc.
- **WF-4, check only.** `frc check` runs the front end over the workspace and prints diagnostics.
- **WF-5, twenty checkouts.** Twenty agents build twenty branches of one repository. Bodies and functions that are the same in several branches are compiled once.
- **WF-6, something unsupported.** A crate uses a feature that frc has not qualified. The build succeeds anyway, through Igor, and the summary names the crate, the feature and the time it cost.
- **WF-7, a type error.** The error appears immediately in frc's own terse form. The exact `rustc` rendering follows for the failing crate (§20.4).
- **WF-8, trust but verify.** `frc build --audit` rebuilds every reused result and compares. It fails loudly on any difference.
- **WF-9, why is it slow?** `frc why --slowest` prints the critical chain with source locations.

### 1.3 Product shape

1. **`frc`**, one self-contained executable with a mapped standard-library image for each target. It runs one-shot by default and needs no daemon. `frc watch` keeps a session resident for the edit loop.
2. **`cargo frc`**, a subcommand shim, and **`frc rustc`**, a `rustc`-compatible command line for use as `RUSTC` in unmodified Cargo builds (§20.2).
3. **`frc-igor`**, a separate executable linked to the pinned `rustc`. Installed beside `frc`.
4. **Libraries**: Reflex, Suture and Sinew as crates for other suite projects.

Tier 1 targets: `x86_64-unknown-linux-gnu` and `aarch64-apple-darwin`, the two machines this is developed on. Next: `aarch64-unknown-linux-gnu` and the musl variants. Later: `wasm32`, `x86_64-pc-windows-msvc`, FrankenOS.

### 1.4 Horizons

Each gate in §26.2 leaves something usable, so stopping early is never a total loss.

| After gate | What a user has |
|---|---|
| **G0** | Published measurements of where Rust build time goes, and a reusable harness. No compiler. |
| **G1** | A drop-in `cargo frc build` that compiles everything through `rustc`'s front end and frc's own back end and linker. Faster dev builds, and an independent code generator for Rust. |
| **G2** | The above, plus `frc check` in shadow: a fast provisional answer, and `rustc`'s confirmation before exit 0. |
| **G3** | Fast by default for common Rust. Dev, check, test and edit lanes at target. |
| **G4** | Release builds at target. Version 1.0. |
| **G5** | Shared stores between machines, background optimization, FrankenOS as a target. |

---

## 2. Constraints and Non-Goals

### 2.1 Constitutional constraints

- **C1, rustc is the definition.** frc never exits 0 for a program the pinned `rustc` rejects. A deliberate difference requires a row in `registries/divergences.toml`, and no divergence may make frc accept more unsafe or ill-typed code. Speed never buys an exception.
- **C2, the compiler is memory-safe.** `unsafe_code = "forbid"` for the workspace. Exceptions are the boundary crates of §25.2, each with a row in `registries/unsafe.toml` and a reason at every site.
- **C3, exit 0 means checked.** Success means that every body in the graph, reachable or not, was accepted in this build or carries a valid verdict from the Morgue. Deferring checks past exit is forbidden.
- **C4, determinism.** Output bytes, diagnostics and their order do not depend on thread count, schedule, address layout or hash seed. One exception is explicit: a *patched* dev executable (§18.4) depends on the build it was patched from. Its behaviour does not, and `--relayout` gives the canonical bytes.
- **C5, no silent slow path.** Every use of Igor, the system linker or full relayout is reported in the build summary with its cause and cost.
- **C6, honest numbers.** A speed claim needs `cargo` and the pinned nightly live on the same machine in the same run, with the lane, the corpus commit, observed thread counts and output checks (§23.1). A before/after of our own code is maintenance.
- **C7, output is optimized.** The release profile is measured on the speed of its programs as well as on compile time. A compile-time win that breaks the run-time gate is reverted.
- **C8, clean provenance.** Ported code keeps its origin, commit and licence in `registries/provenance.toml` (§25.4).
- **C9, no ceremony.** A registry, check or document exists only if a tool or a gate reads it.
- **C10, closed dependency universe.** `core`, `alloc`, `std`, FrankenSuite crates and registered ports. Nothing from the Tokio ecosystem in anything we ship. Anything else needs an admission row. **asupersync comes first:** sessions, regions, cancellation, budgets, child processes, I/O, timers, channels, `frc watch`, the MCP server and remote sessions use it wherever it has a sensible option. An exception needs a recorded reason and a measurement (§25.7).
- **C11, warnings count.** `#![deny(warnings)]` and `-D` flags turn a lint into a rejection. A missing lint is therefore a wrong acceptance under C1, not a cosmetic gap (§20.6).
- **C12, outputs belong to the user.** No code under the rider licence is linked into a program that frc compiles (§19.7, `OQ-12`).

### 2.2 Non-goals for v1.0

- A new dialect. No frc-only syntax, no relaxed rules.
- A stable Rust ABI or `rlib` compatibility with `rustc`-built artifacts. Mixing happens at the MIR level through Igor, or at the C ABI. The one exception is a test mode (DEC-31).
- Beating LLVM's best vectorized code everywhere. The gate is a geometric mean with a per-program floor (§23.3).
- Sanitizers, coverage instrumentation, cross-language LTO, `-C` flags that name LLVM options. Such builds use `rustc`, visibly.
- Replacing rust-analyzer. A language server on Cortex is an open question (`OQ-09`).
- A package manager. frc reads Cargo's files and uses its registry cache.

---

## 3. What We Stand On

### 3.1 The language reference: pinned rustc

frc tracks **one exact nightly at a time**, recorded in `rust-toolchain.toml` and compiled into the binary. That compiler is the oracle, the fallback and the source of the standard library. Moving the pin is a deliberate task with a full conformance run (§25.5).

State of the art to beat, late December 2026:

| Fact | Tag |
|---|---|
| Current nightly is `1.103.0-nightly (6f5af70d5 2026-12-25)` with LLVM 23.1.8 | `[OBSERVED]` |
| The next-generation trait solver became the nightly default on 2026-08-21, with stabilization planned "in the next months" | `[REPORTED]` Rust blog |
| It is slower on the performance suite so far: mean wall time rose about 3.2%, with some double-digit regressions | `[REPORTED]` Nethercote, 2026-12-22 |
| "Trivially ground" goals got a fast path worth up to 13% on two trait-heavy crates | `[REPORTED]` same |
| The parallel front end is on by default on nightly since `nightly-2026-11-14`, with two threads. The flag is now `--jobs-frontend`. | `[REPORTED]` Rust blog, 2026-11-16; flag `[OBSERVED]` |
| **Polonius alpha is the default borrow checker on nightly.** The pinned compiler reports `-Zpolonius` as `default: next`. Merged on 2026-08-05. | `[OBSERVED]` in `rustc -Zhelp` and in rust-lang/rust#159343 |
| A TPDE-based debug back end for rustc is under investigation | `[REPORTED]` Nethercote |
| `rustc_abi`, `rustc_ast_ir`, `rustc_index`, `rustc_lexer`, `rustc_next_trait_solver`, `rustc_parse_format`, `rustc_pattern_analysis` and `rustc_type_ir` are written to be shared as libraries, and rust-analyzer uses them | `[REPORTED]` rustc-dev-guide |
| `rustc` is dual-licensed MIT and Apache-2.0 | `[OBSERVED]` COPYRIGHT |

`rustc` keeps getting faster. Every campaign measures against the newest nightly, never a remembered number.

### 3.2 The suite

Checked in the local checkouts on 2026-12-26. Roles are plans; versions and crate names are `[OBSERVED]`.

| Component | Role in frc | Work class |
|---|---|---|
| **asupersync** 0.7.0 | Everything that starts, waits, cancels or talks: session regions, budgets, child processes for build scripts and macro hosts, I/O, timers, `frc watch`, MCP, remote sessions. The lab runtime for schedule exploration. Compile tasks run on a compute lane inside its `Cx::scoped_cpu` (DEC-05). | REUSE |
| **frankensqlite** | Not needed for version 1.0, because build history is an append-only file (DEC-09). A candidate for queries over long histories later. | LATER |
| **frankentui** 0.11.1 | `frc top`: live timeline of lanes, chain and reuse. | REUSE |
| **fastmcp_rust** 0.14.0, **toon_rust** 0.3.0 | Agent interface: MCP tools and compact structured output. | REUSE |
| **franken_lean** | Machine-checked proofs for rewrite rules and for the borrow-check acceptance filter, once its kernel is usable for them. Until then, exhaustive small-width checking. | LATER |
| **franken_lean `fln-unsafe-region`** | A reviewed, ledgered wrapper for private file mappings on Linux, macOS and Windows, about 1,300 lines. Pattern for `frc-unsafe-map`. | ADAPT |
| **frankenlibc** | An optional static libc, giving a fully closed-world Linux target. | LATER |
| **RABS and ATP** | Sharing Morgue objects across machines. The RCH client stays an external caller, because its dependency graph includes Tokio. | LATER |
| **frankenjax `fj-egraph`** | Studied. It uses the external `egg` crate, so it is not a dependency. | REFERENCE |

**What flows back.** FrankenOS plans to keep its compiler confined in a zone permanently because LLVM is C++ (its §26.6). A pure-Rust compiler removes that reason. franken_engine and franken_lean both plan JITs; `fln-unsafe-jit` is a 15-line stub today `[OBSERVED]`. Reflex is designed as a library they can use.

### 3.3 Machines

| Machine | Facts `[OBSERVED]` | What it means here |
|---|---|---|
| **Workstation** | Apple M5 Ultra, 36 cores in two performance levels (12 and 24), 256 GB, macOS 27.0.1 | Critical-chain tasks belong on the faster level. 16 KiB pages. Every executable needs a code signature. |
| **Server** | Threadripper PRO 5995WX, 64 cores and 128 threads, eight 32 MB L3 domains, one NUMA node, 499 GB, Linux | Cross-domain traffic is the main cost. Keep a worker's tasks and arena in its domain. |

Both are shared with other work and were busy during this study, so there is no valid timing yet (§0.7). Quiet-host rules are in §23.4.

### 3.4 What does not exist anywhere in the suite

A Rust parser, macro expander, name resolver, type checker or borrow checker. An optimizing SSA back end for x86-64 or AArch64. An ELF or Mach-O writer. A DWARF emitter. An assembler for `asm!`. All are new work, and §26 orders them so that the riskiest numbers are known first.

### 3.5 The size of what we must match

Sizes of `rustc` at the pinned commit `6f5af70d5`, from the source tree `[OBSERVED]`. Lines are estimated at 36 bytes each. "Core" leaves out files that only build diagnostics, which we do not need on the success path (DEC-14).

| Area | rustc crates | All, KB | Core, KB | Core, lines | frc subsystem |
|---|---|---|---|---|---|
| Lexing, parsing, expansion, resolution | `rustc_lexer`, `rustc_parse`, `rustc_expand`, `rustc_resolve`, `rustc_builtin_macros`, `rustc_attr_parsing`, `rustc_parse_format`, `rustc_ast_passes` | 4,466 | 3,314 | ~94,000 | Scalpel |
| Types, traits, inference, item checks | `rustc_type_ir`, `rustc_next_trait_solver`, `rustc_infer`, `rustc_trait_selection`, `rustc_hir_typeck`, `rustc_hir_analysis`, `rustc_pattern_analysis`, `rustc_abi`, `rustc_ty_utils`, `rustc_privacy`, `rustc_ast_lowering` | 9,078 | 7,105 | ~202,000 | Cortex |
| Borrow check, dataflow | `rustc_borrowck`, `rustc_mir_dataflow` | 1,795 | 1,082 | ~31,000 | Custody |
| MIR construction, transforms, instance collection | `rustc_mir_build`, `rustc_mir_transform`, `rustc_monomorphize` | 2,640 | 2,501 | ~71,000 | Sinew |
| Constant evaluation | `rustc_const_eval` | 965 | 951 | ~27,000 | Sinew interpreter |
| Lints and late passes | `rustc_lint`, `rustc_passes` | 1,267 | 1,105 | ~31,000 | Cortex |
| **Total** | | **20,211** | **16,058** | **~457,000** | |

Beyond the compiler: `library/` is 2,098 files and 42.9 MB. `tests/ui` has 22,149 `.rs` files, auxiliary files included.

Three conclusions shape the plan.

1. **The front end is the project.** A back end for both targets, with linker and debug information, is estimated at 54,000 to 76,000 lines (Appendix F). The semantic core we have to match is six to eight times that.
2. **We port decisions, not files.** Much of `rustc`'s volume is plumbing for queries, spans, incremental state and error recovery that our design does not have. How much falls away is unknown until something is ported. Spike K7 (`CTX.10`) reports the ratio for the part it needs, and the estimate for the rest is redone from it.
3. **Igor makes it survivable.** Every feature that is not ported yet still compiles, through `rustc` (§14).

### 3.6 What the suite does not give us, and what it teaches

From the source audit of 2026-12-26 `[OBSERVED]` unless marked:

- **asupersync is an orchestrator, not a compute pool.** Its own README measures spawn plus join at 4.4 to 10.7 µs `[REPORTED]`. A million compile tasks would cost 4 to 11 CPU-seconds in scheduling alone. Its `Cx::scoped_cpu` is the right seam: entered once per session, it lends real threads under a cancellable region, and the compute lane runs on them (DEC-05).
- **No first-party fork-join pool fits.** frankensim's `fs-exec` has the ideas worth copying (steal within an L3 domain first, a parked crew, reduction into fixed slots) but uses mutex-guarded ranges and has no recursive `join`.
- **frankensqlite stays off the build path.** Its own correction reports 0.124 to 0.175 times stock SQLite for concurrent same-table writers `[REPORTED]`. So history goes to an append-only file (DEC-09).
- **RABS is reusable at the edges.** `rabs-protocol` and `rabs-key` model `rustc` command lines, outputs and dependency files without depending on asupersync. We use them for drop-in mode and for sharing between machines.
- **franken_lean** offers reviewed mapped regions and a safe BLAKE3 with `std::simd`. Both need adapting: relative offsets, and run-time selection of instruction sets.
- **asupersync versions differ across the suite** (0.5.0 in RCH and frankengit, 0.6 and 0.7 elsewhere). `Cx` from two versions is two types, so frc links exactly one version.

---

## 4. Prior Art

| System | What we take | What we leave |
|---|---|---|
| **ftlc** (Rysana, MIT) | No pipeline: source to executable in one process. A prebuilt library image with final symbol numbers. One-cache-line instructions. Fused optimize-emit-free per function, largest first. Bottom-up inlining with size changes committed in a fixed order. A function memo with ordinal symbols. Gated passes with a mode that runs the skipped work. | Fused parse and check. Templates re-parsed per instance. Function pointers as small integers. No prebuilt objects. Serial front end and serial final write. Replacing the reference compiler all at once. |
| **rustc** | The definition. Type and trait algorithms from its shared libraries. MIR as the point where checking meets code generation. Its test suite. | Per-crate processes. The fine-grained query system with global locks. LLVM. |
| **rust-analyzer** | Item trees that ignore body edits. Lazily expanded macros inside bodies. Proof that the solver works over a foreign interner. | Tolerance for incomplete answers. A compiler must be exact. |
| **zust** (github.com/mizchi/zust) | A small Rust-subset compiler with its own front end and function-level reuse. Its README calls its type and borrow checks partial `[REPORTED]`. Shows the appetite, and the trap: speed first, checks later. | Partial checking. Our C1 forbids it. |
| **mrustc** | Proof that one small team can compile `rustc` itself without `rustc`. | It assumes valid input and skips borrow checking. |
| **TPDE** | One analysis pass and one emitting pass, with register allocation on the fly. | LLVM IR as input. |
| **Copy-and-patch** | Pre-assembled encodings for common operation shapes. | Stencils taken from another compiler's output at build time. |
| **Cranelift** | Acyclic e-graphs, declarative lowering rules, a regalloc checker. | Its general-purpose multi-pass register allocator for dev builds. |
| **mold and wild** | Data-parallel linking. Lay out by prefix sum, copy in parallel. | Object files as the main input. |
| **Zig** | In-place binary patching for incremental builds. | Its separate language semantics. |
| **Go** | Compile speed as a design rule. Sharing generic code by shape. | Run-time dictionaries, which cost execution speed. |
| **Build Systems à la Carte, Adapton, Salsa** | Constructive traces, early cutoff. | Per-read dynamic tracking on hot paths. |

**Why ftlc is fast,** read from its source rather than its announcement `[OBSERVED]`:

| Mechanism | Where | Does Rust get the same benefit? |
|---|---|---|
| Headers and templates are processed once per program, not once per translation unit | `front/include_expand.cpp:629`, `front/preprocess.cpp:4334` | **No.** `rustc` already parses each crate once and checks generics once. How much of ftlc's gain comes from this is not known. It also reports 41× on its own source, built as one unit with few repeated headers, so much of the gain must come from elsewhere. Our counterparts are duplicate instances, dead functions, per-crate processes and LLVM. |
| Callees are finished and cleaned before callers copy them | `ir/inline.cpp:1824`, `:2535` | Yes, and more, since Rust has many more tiny functions |
| Identical functions are merged before the expensive passes | `ir/pipeline.cpp:871-899` | Yes, and more (§15.4) |
| Optimize, generate and free one function as one job | `ir/pipeline.cpp:1093-1102` | Yes |
| One 64-byte instruction, no use lists, analyses stamped with epochs | `ir/ir.h:169-217` | Yes, with 32-bit indices |
| One dominator walk does value numbering, load reuse and store forwarding, with version counters instead of a memory graph | `ir/lvn.cpp:16-24`, `:224-293` | Yes, and Rust's borrow facts make the versions sharper (§17.8) |
| Finished machine code for the runtime library ships inside the compiler | `arch/x64/codegen.cpp:8550-8802` | Yes, as the Specimen (§8.7) |
| Every skipped pass can be run anyway to prove the skip was right | `ir/pipeline.cpp:94-101` | Yes, for every shortcut we take (DEC-28) |

**Corrections to our own first impressions of ftlc,** from reading its source: parsing and semantic analysis are single-threaded; final layout and file write are serial; its function memo exists only on x86-64; and its published reuse image covers runtime functions, not user code. frc can go further on each of these.

---

## 5. Architecture and Key Decisions

### 5.1 The system in one picture

```
 Cargo.toml, Cargo.lock, *.rs
            │
            ▼
 ┌───────────────────────────────  Spark: one session, one task pool, all cores  ──────────────────────────────┐
 │                                                                                                             │
 │  OUTLINE (follows the crate graph)                BODIES (one independent task each)                        │
 │  ┌──────────────────────────────┐     ┌──────────────────────────────────────────────────────────────────┐  │
 │  │ Scalpel   lex, parse, expand,│     │ Cortex  infer   Custody  borrow   Sinew  lower   Reflex / Brawn  │  │
 │  │           resolve names      │ ──► │ types & traits  & move check      & instantiate  machine code    │  │
 │  │ Cortex    signatures, impls  │     └──────────────────────────────────────────────────────────────────┘  │
 │  └──────────────────────────────┘                                    │                                      │
 │        ▲            ▲                                                ▼                                      │
 │   Marionette    Igor (pinned rustc:                          Suture  lay out, relocate, sign, write         │
 │   macro host    fallback and oracle)                                 │                                      │
 └──────────────────────────────────────────────────────────────────────┼──────────────────────────────────────┘
            ▲  reuse by observed facts  ▼                               ▼
        ┌───────────────────────────────────┐                   target/release/app
        │ Morgue: content-addressed store   │
        └───────────────────────────────────┘
```

### 5.2 Named subsystems

| Name | Job | Attacks |
|---|---|---|
| **Spark** | The session, the task pool, seals, cancellation, the critical-chain report | C, η |
| **Scalpel** | Files, lexing, parsing, macro expansion, name resolution | W, C |
| **Marionette** | Sandboxed procedural-macro and build-script host | C |
| **Cortex** | Types, trait solving, inference, coherence, exhaustiveness | W, η |
| **Custody** | Move, initialization, borrow and unsafety checking | W |
| **Sinew** | The one IR, drop elaboration, monomorphization, sharing | W |
| **Reflex** | One-pass code generator for dev builds, macros and JIT use | W |
| **Brawn** | The optimizer and its code generator | W |
| **Suture** | Layout, relocation, signing, in-place patching, foreign objects | C, W |
| **Morgue** | The memo store: reusable parts, kept cold | W |
| **Igor** | The bridge to the pinned `rustc`: fallback and permanent oracle | correctness |
| **Inquest** | The verification campaign | correctness |

### 5.3 Three seals instead of many phases

There are no global phases. A task runs as soon as the facts it needs are final. Facts become final at **seals**. A seal is monotone: once set, the set it covers cannot change.

| Seal | Per | What becomes final | Who waits for it |
|---|---|---|---|
| **S1, names** | crate | Every module scope and exported macro | Macro and path resolution in dependents |
| **S2, impls** | crate | The header of every trait impl and inherent impl: its generics, trait and self type | Any trait query from this crate or a dependent |
| **S3, reach** | program | The set of reachable instances | Final layout order, whole-program decisions in release |

**Signatures have no seal.** The type of a function or field, the bounds of an item, its variances: each is a pure function of names and of other such facts. It is computed when the first task asks for it, and once. A trait query needs the *complete* list of impls, because absence matters. It does not need the signature of a function that nobody calls.

Headers need names and nothing else. An impl whose self type is a projection is filed under "any type", so that no trait query runs before S2. S2 of a crate therefore waits for S1 of that crate and not for S2 of its dependencies. The critical path of the front end is the chain of S1 seals along the crate graph, and one S2 at its end. In a first design S2 also held all signatures, and K1 showed that this makes the chain 1.5 to 2.7 times longer (§26.3). Function bodies are never on the path, with two exceptions: procedural macros, which must run before S1 can close (§10), and constants used in types (§13).

**Bodies can contain declarations that matter outside.** Rust lets a function body hold an `impl` for an outer type, or a `#[macro_export]` macro. S2 cannot close while such a body is unexpanded. Scalpel computes a conservative *may-declare* bit for each body from its tokens and from the transcribers of the macros it calls (§9.5). Bodies with the bit set are expanded before S2. The rest are left for later. `FRC-INV-06` guards this, and Igor checks it.

### 5.4 The four rungs

Each crate is handled at the highest rung for which its features are qualified. The choice affects speed only.

| Rung | Front end | Back end | Used when |
|---|---|---|---|
| **R0** | stock `cargo` and `rustc` | LLVM and the system linker | The target, crate type or flags are outside frc's scope. Applies to the whole build. |
| **R1** | Igor: `rustc` checks the crate and exports MIR and an outline | frc | Some feature in the crate has no frc front end yet. Speeds up code generation and linking only (§14.7). |
| **R2** | Igor's bodies are used. frc's front end runs beside it and is compared, stage by stage. | frc | Features are implemented but not yet qualified (*shadowed*) |
| **R3** | frc | frc | Every feature class in the crate is qualified |

**Release builds before Brawn.** Until `CLI.11` is done, `--release` runs at R0, and the summary says so. Reflex could compile release builds at once, but its programs would run slowly, which C7 forbids. A user can ask for it explicitly.

**Why R2 does not ship frc's own bodies.** Two front ends can both accept a program and still choose different methods, captures or drop orders. An equal verdict is not an equal meaning (§22.4). So R2 is as fast as R1 for builds. For `frc check` it already helps: frc's answer appears at once, marked *provisional*, and the exit code waits for `rustc`.

`rustc` works crate by crate, so its verdict and export are per crate and are stored in the Morgue. The cost is paid once for each distinct crate content, not on each build.

**Feature classes.** Appendix A divides the language into classes such as `F-14 closures` and `F-31 async`. Scalpel and Cortex compute the set of classes each body uses. The ledger `registries/features.toml` gives each class a state: `absent`, `shadowed` or `qualified`. Promotion requires the evidence in §22.4. A miscompile or a wrong acceptance demotes the class at once.

**Registry and git dependencies qualify first.** Cargo compiles them with `--cap-lints allow`, so only hard errors decide acceptance. In a workspace crate, and in a path dependency outside the workspace, no cap applies and a lint can be raised to an error. Such a crate reaches R3 only once class F-47 (lints) is qualified (C11).

This is how the project stays both bold and honest. From gate G1 on, *every* program builds, and the real `rustc` checks it until frc's own checks are qualified for everything it uses. Progress shows up as speed, never as risk.

### 5.5 One build, end to end

A cold `frc build` of a 300-crate workspace on 64 cores:

1. **0 ms.** Map the standard-library image. Read `Cargo.lock` and the manifests. If the unit graph for these exact inputs is stored, load it.
2. **1 ms.** Read and lex every `.rs` file under every package root, in parallel, before knowing which ones are used. Parse item skeletons. Body tokens are skipped through bracket links.
3. **5 ms.** Leaf crates close S1 and S2. Their bodies enter the pool. The outline wave moves up the graph at the speed of names.
4. **Meanwhile.** Procedural-macro crates are compiled first with Reflex, only the functions their macros reach, and loaded by Marionette. This is usually the longest chain.
5. **Throughout.** Checked bodies are lowered. Roots are instantiated and callees discovered. In a dev build, machine code is emitted as soon as an instance exists.
6. **S3.** No instance is pending. Suture assigns addresses by prefix sum, and all cores copy and relocate into the mapped output.
7. **Exit 0** only once every body has a verdict, including unreachable ones.

### 5.6 Key decisions

- **DEC-01, a new compiler rather than a rustc backend.** *Rejected:* a `-Zcodegen-backend` plugin. It cannot change the crate-per-process structure or the serial front end, so Amdahl's law caps it at a small factor. We still pass through that design as rung R1.
- **DEC-02, the pinned rustc stays forever as an oracle.** *Rejected:* a specification-only approach. Rust has no complete normative specification; behaviour is defined by the implementation.
- **DEC-03, port rustc's algorithmic libraries for trait solving, pattern analysis and layout.** *Rejected:* new solvers. Their corner cases decide which programs compile. We implement rustc's `Interner` abstraction over our own data and then add fast paths, each checked against the library path.
- **DEC-04, bodies never block the outline.** *Rejected:* a parallel version of rustc's phase order. It keeps the whole front end on the critical path.
- **DEC-05, asupersync everywhere, with a compute lane for compile tasks.** asupersync owns sessions, processes, I/O and cancellation. Compile tasks are plain closures on a *compute lane*: threads lent by one `Cx::scoped_cpu` call per session, with work stealing among them. The lane is not a second runtime. It inherits cancellation, budget and admission from the region that lent the threads. We offer it to asupersync as change request `UCR-01`. Until it is accepted, the code lives in `frc-spark`. *Why:* asupersync's README gives 4.4 to 10.7 µs for spawn plus join `[REPORTED]`, which is 7 to 18% of a 60 µs task. *Rejected:* one async task per function; a separate pool such as rayon. *Reopen if* asupersync's own spawn plus join drops below 1 µs.
- **DEC-06, observation traces rather than a query graph.** A task records which facts it read. The record is written once, at the end. *Rejected:* rustc-style red-green queries. A dependency graph shared by all threads is updated on every read, which costs time and contention. A trace is private to its task.
- **DEC-07, one IR.** Sinew carries a body from the borrow checker to machine code. *Rejected:* HIR, THIR, MIR, codegen IR and machine IR as separate allocations. *Changed on 29 December 2026:* the body that Custody checks keeps the form of its own that K8 and K10 measured, with places and borrows (§15.1). Lowering makes SSA out of it, so it writes new instructions in any encoding. Both are vectors that a worker clears and uses again.
- **DEC-08, two code generators.** Reflex is one-pass and simple. Brawn optimizes. *Rejected:* one generator with levels. A pass manager costs the fast path too much.
- **DEC-09, the store's hot index is a mapped file.** History and accounting go to an append-only file. *Rejected:* SQL lookups per function, and a database for data that nothing needs to join.
- **DEC-10, one-shot by default.** `frc` must meet its cold and clean targets without a daemon. *Rejected:* requiring a server. It hides cost, holds memory and complicates agents' lives. `frc watch` is an accelerator.
- **DEC-11, exit after checking.** *Rejected:* returning the executable early and reporting type errors later. The speed would be real, and the guarantee would not.
- **DEC-12, use the real standard library.** frc compiles the pinned `library/` sources. *Rejected:* our own `std`, as ftlc does. Behaviour, layouts and iteration orders would differ from what programs expect.
- **DEC-13, panics unwind by default.** Same as `rustc`. *Rejected:* abort-only, which would be simpler and incompatible with `catch_unwind` and the test harness.
- **DEC-14, rustc renders the final error text until our own renderer qualifies.** The error path may be slower than the success path.
- **DEC-15, separate search from acceptance.** Fast paths may *accept* only when a proof or an exhaustive check shows the full algorithm accepts too. Fast paths may never *reject*. A rejection always comes from the full algorithm.
- **DEC-16, cold means cold.** The cold lane allows only the standard-library image, because `rustc` also ships `std` prebuilt. Our image holds more than `rustc`'s: optimized generic bodies, and machine code for common instances such as `Vec<u8>`. The cold lanes are therefore also published with those instances disabled. Prebuilt images of popular crates are a separate, labelled lane.
- **DEC-17, x86-64 Linux and AArch64 macOS together from the first emitted instruction.** *Rejected:* one, then a port. The second target would find every hidden assumption too late.
- **DEC-18, no LLVM anywhere in `frc`.** `core::arch` intrinsics are generated from vendor data into our own lowering tables. An unsupported intrinsic in emitted code sends the build to R0. LLVM exists only inside the pinned `rustc`.
- **DEC-19, same licence as FrankenOS** for our own work, with upstream notices kept for ported parts (§25.4).
- **DEC-20, GitHub Actions are not used.** Checks and releases run through `dsr` and local scripts, as in the rest of the suite.
- **DEC-21, speculate ahead of S2, off by default.** After S1 has closed, a body may be checked before S2 closes, against the impl tables as they stand. Conditions: a goal of the form `?T: Trait` waits, because "only one candidate" is not yet a fact; auto-trait structure is recorded as an observation; answers stay out of the shared trait cache until validated; speculation has a memory budget. When S2 closes, the observations are compared, and the body is rerun if any differs. *Status:* built only if `SPK.05` shows more than 10% idle time during the outline, and dropped if more than 20% of speculated bodies rerun. *Rejected:* speculation before S1, where names themselves can still change.
- **DEC-22, no ambient reads.** Shared tables can be reached only through an observer handle that records the read (§8.10). *Why:* a forgotten observation is a miscompile, and the type checker is a better guard than a code review. *Rejected:* a convention plus tests. We keep the tests as well.
- **DEC-23, validate by ladder.** Digests are arranged by crate, module and item. Validation opens a level only if its digest changed (§8.11). *Rejected:* rechecking each trace on every build, which costs more than the edit itself.
- **DEC-24, MIR import is the seam between front and back end.** The back end consumes Sinew and does not know whether Igor or Cortex produced it. *Why:* back end, linker and runtime can be built and tested on real programs from the first month, in parallel with the front end. *Rejected:* front end first. Nothing would run for a year.
- **DEC-25, match Polonius alpha.** The pinned nightly's borrow checker is Polonius alpha, not NLL. Custody's exact tier is a port of that code. Its cheaper tiers accept only what both would accept (§12.5). *Rejected:* implementing the published theory, which differs from the code in how kills are handled.
- **DEC-26, lints decide acceptance.** See C11. *Rejected:* treating warnings as cosmetic.
- **DEC-27, `panic = "abort"` is a first-class fast path,** with no cleanup blocks and no language-specific tables. *Rejected:* one mode with the other emulated.
- **DEC-28, every shortcut can prove itself.** Each cache, gate and fast path ships with a mode that does the full work and compares, and the optimizer has a pass-count limit for bisection, from the first commit that introduces it. *Why:* both are cheap at the start and hard to retrofit. ftlc has the first `[OBSERVED]` and we found no sign of the second.
- **DEC-29, nothing under the rider goes into outputs.** Start code, probes and memory routines that we write live in `frc-rt` under a permissive licence, if the owner agrees (`OQ-12`). Until then outputs contain only the pinned standard library, platform files and generated code.
- **DEC-30, the program keeps its allocator.** The default stays the system allocator, as with `rustc`. *Rejected:* linking a faster one silently, which would flatter lane P8 and change behaviour.
- **DEC-31, the `Rust` calling convention is private and may differ by function.** Slices, `Option`, `Result` and small structs travel in registers, up to six words in and four out. A caller that goes through a `fn` pointer or a vtable cannot know a callee's private convention. So every function whose address is taken, vtable entries included, uses one fixed frc convention, or gets a small adapter that does. `extern` functions and exported functions follow the platform ABI. Programs that mix our code with `rustc`'s, as in miscompile bisection (`INQ.12`), are built with `--rust-abi=rustc`, a port of the pinned compiler's own rule for arguments, results, the hidden argument of `#[track_caller]` and unwinding. The two compilers' code may meet at a call only in that mode. *Rejected:* one convention for everything.
- **DEC-32, trait solving starts from the published crate.** `ra-ap-rustc_next_trait_solver` is on crates.io under MIT/Apache-2.0 (0.192.0, 2026-12-20) `[OBSERVED]`. We begin with a registered snapshot taken from the pinned commit, not a rewrite, and add fast paths in front (§11.2). *Reopen if* profiles show the solver's own structure to be the limit.

### 5.7 One process, separate crates

Compiling the graph in one process must not blur crates. These stay per crate, and mixing them is a wrong-code bug:

| Property | Why it stays separate |
|---|---|
| Edition, `cfg` set, enabled features | They decide what the source means. Tokens from macros carry their own edition. |
| Crate identity | Two versions of one crate, or one version with two feature sets, are different crates with different types. |
| Privacy and coherence | The orphan rule and `pub(crate)` are defined on crates. |
| Lint levels, `forbid`, `--cap-lints` | They decide what is an error. |
| `opt-level`, `overflow-checks`, `debug-assertions`, `panic` | Cargo profiles set these per package. They are stored on the function. For inlining across crates, the callee keeps its own overflow and assertion settings. |
| Host against target | Procedural macros and build scripts form a second graph with its own target, `cfg` and profile. |

ftlc merges options across units and calls it a limitation `[OBSERVED]`. Inquest has a two-crate test for every row (`INQ.03`).

### 5.8 Contracts between subsystems

Each arrow is a frozen data type with a version, a validator and a text form, so that both sides can be built by different agents.

| Contract | From | To | Content | Frozen at |
|---|---|---|---|---|
| `Tokens` | Scalpel | Scalpel, Marionette | tokens, bracket links, spans, editions | file read |
| `Outline` | Scalpel, Cortex, Igor | everyone | names, signatures, impl index, exported macros | S1, S2 |
| `CheckedBody` | Cortex, Igor | Custody, interpreter, Sinew | typed body with places, borrows and region constraints | end of inference |
| `Verdict` | Custody, Cortex, Igor | session end | accepted, or a reference to the full analysis | per body |
| `GenericBody` | Sinew | instantiation, Morgue | optimized SSA with type parameters | per body |
| `Instance` | Sinew | Reflex, Brawn | concrete SSA, or a reference to an equal instance | per instance |
| `Code` | Reflex, Brawn | Suture, Morgue | bytes, relocations by ordinal, unwind rows, line rows | per function |
| `Trace` | any task | Morgue | observed facts with answers | end of task |

### 5.9 How the work divides

Because of DEC-24 and the contracts above, five teams of agents can work without waiting for each other: **engine** (Spark, arenas, Morgue), **front end** (Scalpel, Cortex, Custody), **bridge** (Igor, corpora, oracles), **back end** (Sinew, Reflex, Brawn, encoders) and **product** (Suture, runtime, Cargo, CLI). The only early meeting points are the `CheckedBody` and `Instance` contracts, which `SNW.01` fixes before other back-end work starts.

---

# Part II — The Engine

## 6. Spark: Session and Scheduler

### 6.1 Scope

Spark owns everything that runs. A *session* is one build request: an asupersync region containing the compute lane, child processes and output obligations. Closing the region means nothing is left running: no build script, no macro host, no half-written file.

### 6.2 The compute lane

The session region enters `Cx::scoped_cpu` once. asupersync lends real threads, bounded by the region's budget, and joins them before the region closes. Everything below describes what those threads do between those two moments (DEC-05). `cx.checkpoint()` is polled between tasks, so cancellation needs no extra mechanism.

- One worker per physical core by default. Hyperthreads are used only if the scaling lane shows a gain (`OQ-03`).
- Each worker has a private deque, a private arena and a private cache of interned handles. Workers take their own newest task and steal the oldest from others, trying workers in the same L3 domain first.
- **Three priorities.** *Chain* tasks are on the estimated critical path: outlines, macro crates, seals. *Bulk* tasks are bodies and instances. *Idle* tasks are store writes and speculative work. A worker always takes chain work first. Within bulk work, two things must be complete at the end: every verdict, and the code. If all workers rush to the image, exit 0 waits for the last borrow check. The scheduler estimates the remaining work of both kinds and keeps enough workers on checking for the two to finish together. The build report shows both finishing times.
- **Largest first within bulk.** At the end of a build one huge function must not run alone. Cost is estimated from token count, then IR size. ftlc uses the same rule with a bucket sort over a work estimate `[OBSERVED]`.
- **Splitting.** A body or function estimated above 5 ms is split where its algorithm allows it, for example per loop nest in Brawn. A single task over 20 ms is recorded as a scheduling defect.
- **Small builds stay on few cores.** Waking 64 threads for 200 µs of work is a loss. Team size grows with queued work.

**Heterogeneous cores.** On Apple silicon there is no core pinning. Workers get a quality-of-service class, and chain tasks run on workers in the highest class.

### 6.3 Seals

A seal is a counter of outstanding producers plus a frozen flag. Producers register before S1 or S2 can close, so a macro expansion that yields new items cannot be missed. Tasks that need a seal are parked on it and released in bulk. The digest of an outline, which dependents and the Morgue use, covers names, impl headers and all signatures. It is finished when the last signature is, and no check waits for it.

A cycle between crates is impossible, since Cargo forbids it. Cycles inside a crate, such as a constant whose type mentions itself, are detected by the owning algorithm and reported as `rustc` reports them. They must never appear as a deadlock (`FRC-INV-09`).

### 6.4 Parking without blocking a core

A task that needs a missing fact suspends by returning a small continuation: the body identifier plus the fact it awaits. It is restarted from the beginning of its current *step*, and steps are kept short. There are no stackful coroutines and no thread that sleeps while holding a core. If a wait would occur inside the trait solver, the goal is reported as *not ready*, and the body retries after the seal. The lab counts retries, and more than 2% of bodies retrying is a defect.

**No worker waits for a cheap fact.** Signatures, field types and bounds have no seal (§5.3), and every body asks for them. Nobody claims such a fact. A worker that does not find it computes it and publishes it. If another worker was faster, the second result is equal and is dropped. So each worker computes a fact at most once. The critical-chain report counts the double work. In return nobody waits, and a real cycle always lies on the stack of the worker that asks, where it is found and reported as in a compiler with one thread. Errors belong to the fact and not to the worker, so they are reported once.

**No worker waits on its stack for a fact.** While a worker waits for its own `join`, it runs other tasks. If one of them needed a fact that is half computed further down on the same stack, neither could go on: a deadlock without a cycle. So only the lane's primitives wait on the stack, and only for tasks they have started. A fact that is too expensive to compute twice, such as a constant or a hidden type, is claimed, and a task that finds it claimed parks with a continuation.

*Rejected:* one claim per fact, with the other workers blocked until it is there. The parallel front end of `rustc` works like that and needs a deadlock handler, which has to find and break the cycles between threads (`rustc_interface/src/util.rs`) `[OBSERVED]`.

### 6.5 Cancellation

Each task boundary polls one flag. In `frc watch`, a file change cancels the current session and starts another. Finished results are already in the Morgue, so the new session reuses them. Time from cancellation to quiescence: under 5 ms, excluding child processes, which get a bounded grace period `[TARGET]`.

### 6.6 Determinism

Workers finish in any order. The output must not reveal it.

- **Identity is content.** Items are identified by definition path and disambiguator, types by structure. The 32-bit handles used in memory depend on arrival order and are never written, hashed or used for ordering (`FRC-INV-04`).
- **Reductions are ordered.** Results from parallel tasks are combined by stable key. Inlining decisions read only finished callees (§17.10).
- **Diagnostics are sorted** by source position before printing.
- **The lab.** The team runs under asupersync's lab runtime with a seeded scheduler. The gate builds the S corpus under many seeds and at 1, 2, 7, 36 and 64 workers and compares bytes. Schedule exploration covers seals, stealing and store publication.

### 6.7 The critical-chain report

Each task records start, end and what released it. After a build, Spark walks back from the last event and reports the chain, the total work W, chain C, efficiency η, and Graham's bound for this graph. The bound says how fast any scheduler could have been. If the build is within 10% of it, the scheduler is not the problem, and `frc why` says which task is.

### 6.8 Resource limits

`-j` limits workers. `--mem` limits memory: at 80% of the limit, Spark stops starting new instances and finishes and frees those in flight. A default limit is taken from the machine and from cgroup quotas. Several sessions on one machine share a token pool through a lock-free counter in a mapped file, so twenty agents do not start 720 workers.

### 6.9 Failure modes

| Failure | Response |
|---|---|
| A worker panics | The task is reported as an internal error with its body path. The session drains. Exit code 4. If Igor can compile the crate, the build is retried at R1 and reported (C5). |
| Deadlock on a seal | A watchdog sees no runnable task and outstanding producers. It prints the wait graph and exits 4. In the lab this fails the test. |
| Memory limit reached | Throttle, then fall back to fewer workers. Never swap silently. |

### 6.10 The lane's interface

Two primitives and one container, and nothing else on hot paths:

```rust
/// Run both, possibly in parallel. Recursive. The second may be stolen.
fn join<A: Send, B: Send>(w: &Worker, a: impl FnOnce(&Worker) -> A + Send, b: impl FnOnce(&Worker) -> B + Send) -> (A, B);

/// Split `items` adaptively. `cost` estimates nanoseconds per item. Results land in definition order.
fn par_map<T: Sync, R: Send>(w: &Worker, items: &[T], cost: impl Fn(&T) -> u32 + Sync, f: impl Fn(&Worker, &T) -> R + Sync) -> Vec<R>;

/// Work found while running. The set ends when it is empty and no producer is left.
struct OpenSet<K, T>;   // insert-once by key, drained by all workers, sealed by a counter
```

`OpenSet` serves instance discovery, macro expansion and body checking. All three share the problem of deciding when nothing more can arrive. One audited implementation of termination detection is better than three.

**Grain.** Small items are batched until a stealable unit is worth 20 to 50 µs, from the cost estimate. A million items become 10,000 to 100,000 units. At an assumed 200 ns per steal-and-run pair, scheduling then costs under 1% of the work `[MODEL]`. A range is split only when somebody can use the other half. After each grain a worker looks at its own queue, and if thieves have emptied it, the worker gives away half of what is left (Tzannes et al., "Lazy Binary-Splitting", PPoPP 2010). So a wrong estimate costs little, and a busy machine hardly splits at all.

**Deques** follow Chase and Lev, in a small boundary crate (`frc-unsafe-sync`), with the memory orderings of the published weak-memory version, checked with loom and Miri. A mutex-guarded version with the same interface stays in the tree as the test reference and as the fallback.

**Who wins must not matter.** Results are written to slots indexed by definition order. No code may ask which worker ran a task, except for statistics.

### 6.11 Topology

| | Threadripper PRO 5995WX (server) | Apple M5 Ultra |
|---|---|---|
| Cores `[OBSERVED]` | 64 cores, 128 threads, eight L3 domains of 32 MB, one memory node | 12 "Super" and 24 "Performance" cores |
| Placement | Pin one worker per core with `sched_setaffinity`, then read the mask back and report what was granted | No pinning. A quality-of-service class only. |
| Steal order | Same L3 domain, then the others in a fixed rotation | Same cluster, if the system reports clusters |
| Critical chain | Any core | Highest class, so that it lands on the 12 faster cores |
| Page size | 4 KiB, with 2 MiB huge pages by `madvise` | 16 KiB |
| Cache line | 64 bytes | 128 bytes: per-worker counters are padded to 128 on both |

ftlc confines its front end to one L3 domain, because that part is serial `[OBSERVED]`. We do the opposite: outline work for one crate stays within a domain by preference, and different crates start in different domains.

**Small machines and containers.** Worker count is the minimum of physical cores, the affinity mask, the cgroup quota and `-j`. ftlc checks the same four `[OBSERVED]`.

### 6.12 Speculation

DEC-21 allows idle workers to run bodies after S1 and before S2, if measurements justify building it. The order of preference is: chain work, bodies whose crate has S2, bodies whose crate has only S1. A speculated result waits in its session arena with its trace. When S2 closes, its observations of impl buckets and auto-trait structure are compared with the final tables. Names need no check, because S1 was closed. If they are equal the result is promoted. If not, it is dropped and the body is queued as ordinary bulk work.

Four limits keep this honest. A goal whose self type is still unknown parks until S2. Speculation never runs a procedural macro. It never produces a diagnostic, because an error against an incomplete table proves nothing. It stops when speculative memory passes 5% of the session limit.

### 6.13 What this section does not claim

No scaling figure is claimed before lane P10 runs. `join` and steal costs are assumptions until `SPK.01` measures them against rayon in the same process. Pinning is a request, not a guarantee. On macOS we do not control which core runs a worker.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **SPK.01** (G0) Compute lane: deques, join, par_map, topology | `frc-spark` with recursive `join`, adaptive `par_map` with definition-order slots, `OpenSet`, three priorities, and topology discovery for Linux (sysfs) and macOS. Runs inside one `Cx::scoped_cpu` per session, so cancellation, budgets and admission come from asupersync. Chase-Lev deques live in `frc-unsafe-sync`, beside a mutex version with the same interface. | Empty `join` and a 10^6-item `par_map` are measured against rayon in the same process on both machines. The result is recorded whichever way it goes. | The mutex-guarded deque, with larger grains. |
| **SPK.02** (G1) Seals, parked tasks, watchdog | `Seal` with producer registration, parking by returning a continuation, bulk release, digest on close, and a watchdog that prints the wait graph when nothing is runnable. | Negative: a producer registered after close is rejected with an error, never ignored. | Phase barriers per crate. Slower, simpler. |
| **SPK.03** (G1) Session on asupersync: regions, cancellation, child processes | Session region that owns the compute lane, child processes with process groups and grace periods, and output obligations (write to a temporary name, then rename). | Cancelling at any task boundary leaves no child process, no temporary file and an unchanged previous output. | None. This is the base for all later work. |
| **SPK.04** (G1) Lab port: seeded schedules and exploration | A deterministic implementation of the lane's interface under asupersync's lab runtime, seed replay, and exploration of interleavings for seals, stealing and store publication. | Negative: a seeded defect (seal closed one producer early) is found within the default budget. | Random schedules without exploration. |
| **SPK.05** (G1) Critical-chain report | Per-task records (start, end, released by), backward walk from the last event, W, C and η with both scheduling bounds, idle time by phase, and separate finishing times for verdicts and for code (§6.2). | On synthetic graphs with a known longest chain, the report finds that chain exactly. | Chrome trace output only. |
| **SPK.06** (G2) Core and memory limits shared between sessions | Token pool in a mapped file with recovery when a holder dies, memory limit with throttling, and defaults from cgroup and affinity. | Twenty sessions together never exceed the machine's worker limit by more than one per session. | A fixed share per session, given by the user. |
| **SPK.07** (G2) Offer the compute lane to asupersync (UCR-01) | Upstream change request with benchmarks, tests and the unsafe ledger entries. After acceptance `frc-spark` keeps only seals and priorities. | asupersync's own test suite passes with the lane added. | The code stays in `frc-spark`, with the reason recorded. |
| **SPK.08** (G3) Speculative body checks before S2 (DEC-21) | Speculative queue with a memory budget. Runs only after S1 is sealed. Validates bucket digests, variances and inferred bounds at S2. Speculative answers stay out of the shared trait cache until validated. | Off by default unless `SPK.05` shows more than 10% idle time during the outline on corpus L. | Leave it out. Nothing else depends on it. |
| **INQ.02** (G1) Determinism across threads and seeds | Builds of corpus S at 1, 2, 7, 36 and 64 workers, under at least 100 scheduler seeds, with permuted internal handle numbers and varied address layout, comparing output bytes and diagnostics. | All outputs and diagnostics are byte-identical. | None. A difference is a defect (C4). |

---

## 7. Memory, Interning and Identity

### 7.1 Arenas

Everything belongs to an arena with a clear lifetime. *Session* arenas hold types, names and outlines. *Body* arenas hold syntax, inference state and IR for one body and are recycled when its code is emitted. Chunks are 2 MiB, taken from 64 MiB reservations with huge pages where the system offers them, and faulted in by a helper ahead of use. The process exits without tearing down (`_exit` after flushing). These are ftlc practices `[OBSERVED]`, except that we keep one arena per worker.

The arena lives in the boundary crate `frc-unsafe-arena`. Its safe interface hands out typed 32-bit indices, never references that outlive the arena.

### 7.2 Layout rules

- Handles are `u32`. A type, a name and a span are 4 bytes each.
- A Sinew instruction is 32 bytes for the common case (§15.2).
- Hot walks touch one cache line per element. Cold fields go to side tables.
- No `HashMap` on a per-token or per-instruction path. Dense vectors indexed by handle instead.

### 7.3 The interner

Contention on shared tables is the known failure of parallel front ends. The design:

1. **A read-only base.** The standard library's names and types come from the image with fixed handles. Lookups there need no synchronization.
2. **Inference types stay private.** A type that contains inference variables is interned in the body's own table. Only *ground* types reach the shared table. Most short-lived types are never shared.
3. **A per-worker cache.** A small direct-mapped cache answers repeated lookups. ftlc answers identifiers up to 15 bytes with two loads and a compare `[OBSERVED]`.
4. **A sharded shared table.** 256 shards by hash. Insertions take a short lock, reads take none. Slots are filled once and never changed, so a hit is always right, and a miss is looked up again under the lock. When a shard grows, its old slots stay for whoever still reads them.

A term takes 16 bytes, including up to two arguments. Longer argument lists lie in a second store. Both stores consist of atomic words, which costs nothing on x86-64 and AArch64, where a relaxed load is an ordinary load, and needs no unsafe code. Workers take room in blocks, so handles are dense and nobody meets at a counter. *Rejected:* one arena per shard. Two arenas for each of 256 shards with huge pages of 2 MiB would hold 1 GiB, nearly all of it empty.

Each entry stores its flags once: contains parameters, contains regions, outermost binder, trivially `Sized`, needs drop. Gate: 40× throughput at 64 workers on the recorded type trace of the L corpus `[TARGET]`. This is spike K3 (§26.3), because a wrong answer here would invalidate B1.

### 7.4 Stable identity

`StableId` is a 128-bit hash. For an item: crate identity, definition path and disambiguators. For a type: structure over `StableId`s. For a body: its tokens with resolved names. Spans are excluded, and line numbers live in a separate table, so adding a comment changes no hash except that of the line table (`FRC-INV-05`).

Crate identity follows Cargo: name, version, source, features, `cfg` set, profile fields that affect semantics, and target.

**Positions that end up in the program.** A panic carries its file, line and column, and `line!()` is an ordinary number. Adding a blank line above a function changes these values, and a rule that ignores them would leave wrong line numbers in panic messages. Generated code therefore refers to a location by index into a per-file location table. A shift in lines changes the table and not the code. The table's digest is therefore part of the *executable's* key, though not of the function's. Otherwise a build could reuse an old executable with wrong line numbers. Where a position enters a computation, as with `line!()` in a constant, it is an observed fact like any other, and a change reruns the task.

### 7.5 Handle spaces

A handle's top bits say which layer owns it, so a lookup never searches two tables:

| Layer | Contents | Lifetime | Synchronization |
|---|---|---|---|
| **Base** | Names, types and paths of the Specimens in use | mapped file | none, read-only |
| **Session** | Ground types and names met in this build | session | sharded inserts, optimistic reads |
| **Body** | Types with inference variables, temporary substitutions | one body | none, one owner |

Going from Body to Session is explicit (`publish`) and happens only for ground results that leave the body. Several Specimens may be mapped at once. Each gets a fixed range from a table in the session header, and cross-Specimen references go through that table.

### 7.6 Failure modes

| Failure | Response |
|---|---|
| More than 2^30 session types or names | Clean error naming the largest contributor. In practice it means a recursion bug, which `rustc` reports through its type-length limit. We apply the same limit first. |
| Hash collision in a 128-bit `StableId` | Accepted as impossible in practice for non-adversarial input. Debug builds keep the full structure and compare. |
| Huge pages refused | Ordinary pages. `frc doctor` says so. |
| One shard is hot | Measured per build. Common names and types belong in the Base, and `frc why --contention` lists what does not. |

### 7.7 What this section does not claim

The 40× interner target is for the recorded type trace, not for whole builds. No allocator beats the system allocator for general use here. Arenas win only because lifetimes are known.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **MEM.01** (G0) Arena boundary crate | `frc-unsafe-arena`: typed arenas that hand out 32-bit indices, 2 MiB chunks from large reservations, huge-page advice, optional prefault helper, reset for reuse, and a plain `Vec` substitute behind the same interface. | Miri passes with strict provenance on every public path. | The `Vec` substitute. |
| **MEM.02** (G0) Spike K3: interner that scales | Three-layer interner (mapped base, sharded session table, private body table) with a per-worker cache, plus a recorded trace of type creation from `rustc` on corpus L to replay. | At least 40× the single-worker throughput at 64 workers on the recorded trace, on a quiet host. Otherwise the fallback is taken and B1 is reviewed. | One table per crate, with translation at crate boundaries. |
| **MEM.03** (G1) Stable identity and span-free hashing | `StableId` for items, types and bodies, a hash that skips spans, a separate line table, and a debug mode that keeps the full structure and compares. | Inserting a comment or blank line changes no hash except that of the line and location tables. A panic below it reports the new line number. | None needed. |
| **MEM.04** (G2) Layered handle spaces for several mapped images | Range table per session, translation of cross-image references through it, and limits with clear errors. | Mapping the images of 300 crates takes under 2 ms on a warm page cache and touches no payload page. | Relocate on load. |

---

## 8. Morgue: Memo Store and Incrementality

### 8.1 The idea

A result is reusable when every fact it read is unchanged. Predicting those facts from the source is hard, and guessing too few is a miscompile. So we *record* them. Each task runs with an observer that notes every fact it reads from outside itself. The result is stored with that list. To reuse it, look up a candidate by a cheap key and check each recorded fact.

Build-system literature calls this a *constructive trace*. ftlc instead hashes all inputs a pass could read `[OBSERVED]`. We need the trace, because "all inputs" for a Rust body includes the visible impls of the whole crate graph.

### 8.2 What is stored

| Object | Candidate key | Observed facts | Payload |
|---|---|---|---|
| **Unit graph** | hash of manifests, lock file, configuration | files read, environment | resolved units |
| **File** | content hash | none | tokens, bracket links, item skeleton |
| **Expansion** | macro identity, input tokens | names it resolved; for procedural macros, declared environment and files | tokens |
| **Outline** | crate identity | file hashes, dependency outline digests | signatures, impl index, exported macros |
| **Body verdict** | body hash | signatures, trait answers, name lookups, constants | accepted, plus checked Sinew |
| **Function code** | hash of optimized-input IR | layouts, callee summaries, symbols by ordinal | machine code, relocations, unwind and line data |
| **Build script** | script identity, declared inputs | files, environment, tools actually used | directives, output tree |
| **Specimen** | crate identity, target | all of the above | one mapped image for a whole crate |

### 8.3 Negative facts

Most stale-cache bugs come from things that were *not* there. A body that calls `x.len()` depends on there being no closer `len`. A trait goal that failed depends on no impl existing. Observations therefore include absences:

- *Name lookup* records (scope, name) and the answer, including "none".
- *Trait queries* record the digest of the impl bucket consulted: (trait, fingerprint of the self type). Adding an impl changes the digest of its bucket, and only tasks that looked in that bucket rerun.
- *Method probing* records the ordered list of candidate steps examined, up to the one that matched.
- *File lookups* record paths that were tried and missing, such as `foo/mod.rs`.

`FRC-INV-02` states the property: rerunning a task with identical observed facts gives an identical result. It is tested directly by mutation: change something not in the list, rerun and compare (§22.6).

### 8.4 Early cutoff

Editing a function body usually changes its body hash and nothing else. Its signature digest is unchanged, so outline digests are unchanged, and no other body is even looked at. Editing a private helper's signature reruns only its observers.

Four kinds of body can be seen from outside, and the trace covers each of them: a `const fn` evaluated in a type or constant, the hidden type behind `impl Trait` or `async fn`, a body that declares impls, and a function that was inlined into others. In the last case the callers' *code* is redone and their verdicts stay.

### 8.5 Physical layout

- **Segments.** Append-only files of up to 256 MB, mapped read-only. Payloads are used in place without deserialization. References inside a payload are relative.
- **Index.** An immutable base with a minimal perfect hash and 16-bit fingerprints, plus a small mutable delta. Compaction merges them. A lookup is one or two cache misses.
- **Publication.** Write the payload, flush, then publish the index entry with a release store. A crash leaves an unreferenced tail that the next open truncates. Checked with a TLA+ model and with crash injection.
- **Integrity.** Each object carries a hash of its bytes. It is verified when the segment is first mapped after a reboot or import and on every load in audit mode.
- **Accounting.** An append-only file holds sizes, last use, origins and per-build statistics. Losing it loses history but no objects.
- **Eviction.** By segment, using a cheap second-chance policy with a size limit. Default 20 GB.

### 8.6 Trust

A poisoned store is a miscompiler. Rules:

1. The key includes the digest of the `frc` executable. Two compiler builds never share entries.
2. The store is private to the user by default (mode 0700).
3. **Continuous audit.** Each build recomputes a small random sample of reused objects in idle time, 0.1% by default, and compares. Mismatches are fatal and quarantine the object class. The audit keeps an anytime-valid bound on the mismatch rate (an e-process over a Bernoulli rate, §24.2). `frc store audit` prints the bound and the number of samples behind it.
4. Objects from other machines are accepted only over an authenticated channel from a configured peer, and are audited at a higher rate until they have a record. Verdicts are the most sensitive kind, because a false one hides an unsound program. They are imported only if the owner allows it for that peer.

### 8.7 The standard-library Specimen

Shipped for each target and CPU level: names, outlines, checked generic bodies already optimized in generic form (§15.3), and machine code for common instances. It is mapped, not parsed. This is the only prebuilt content allowed in the cold lane (DEC-16).

### 8.8 Sharing between checkouts and machines

Keys contain no absolute paths. Source paths appear only in the debug line table, with a per-session prefix map. So two worktrees of a repository share all unchanged work through one local store. Between machines, objects move by content hash over ATP (gate G5).

### 8.9 Failure modes

| Failure | Response |
|---|---|
| Store missing, read-only or full | Build without it. Say so once. |
| Object fails its hash | Discard, recompute, record. |
| Two sessions publish the same key | Identical bytes: keep one. Different bytes: fatal nondeterminism report, both kept as evidence. |
| Version change | Old segments are ignored and later evicted. |

### 8.10 Observation by construction

`FRC-INV-02` fails the moment one read goes unrecorded. The code is therefore written so that an unrecorded read does not compile (DEC-22).

```rust
/// The only route from a task to shared facts.
pub struct Obs<'s> { world: &'s World, log: TraceLog }          // `world` is private

impl Obs<'_> {
    pub fn signature(&mut self, id: ItemId) -> SigRef<'_>;       // records (Signature, id, digest)
    pub fn lookup(&mut self, scope: ScopeId, name: Name) -> Option<Def>;   // records None as well
    pub fn impls(&mut self, tr: TraitId, head: TypeHead) -> ImplBucket<'_>; // records the bucket digest
    pub fn layout(&mut self, ty: Ty) -> LayoutRef<'_>;
    pub fn read_file(&mut self, path: &Path) -> io::Result<FileRef<'_>>;    // records a missing file as well
}
```

`World` has no public accessors. Crates that run tasks cannot name its fields. `static` items, environment access and `std::fs` are denied in those crates by lint. What remains uncovered is a wrong *digest*: a fact that changes without its digest changing. The mutation test of §22.6 attacks exactly that.

**Granularity is a choice with a price.** Recording "the signature of `f`" is coarser than "the second parameter type of `f`" and causes some needless reruns, but traces stay short. We start coarse and refine only the kinds that `frc why --missed` shows to be expensive.

### 8.11 The validation ladder

Checking every trace of a large project costs too much. With 60,000 bodies of about 60 observations each, that is 3.6 million digest comparisons, or tens of core-milliseconds before counting cache misses `[MODEL]`. The ladder avoids almost all of it:

1. **Session.** Compiler digest, target, flags, environment inputs. If the unit graph and all file digests are equal, the last session finished with every verdict, and the output file is still the one it wrote, the output is current. Stop.
2. **Crate.** Each crate has one digest over its inputs: its files, its flags, and the outline digests of its dependencies. Equal: everything recorded for the crate is valid without opening it.
3. **Module and bucket.** For a changed crate, compare digests of module scopes, signatures and impl buckets with the previous build's table. This gives the *changed set*, usually empty or one entry.
4. **Item.** A reverse index, stored with the crate, maps each fact to the tasks that observed it. Only those traces are opened.

Cost is thus proportional to what changed plus the number of crates, not to project size.

**File changes** are found by size, modification time, change time and inode. A stat result is trusted only if the file is at least one second older than the moment it was read, which closes the same-tick hole. ftlc uses the same rule `[OBSERVED]`. `--hash-files` reads everything.

### 8.12 Observations travel with answers

A cached answer was computed from facts too. If body B uses a cached trait answer that depended on impl bucket X, then B depends on X, although B never read it. So every shared-cache entry holds a handle to an *observation set*, and using the entry adds that set to the user's trace.

Sets are hash-consed and stored as shared unions, so adding one is constant time. At the end of a task the union is flattened, sorted and written once. Provisional answers inside a trait cycle carry the union for the whole cycle.

### 8.13 One edit, end to end

An agent changes one expression in `crates/nu-command/src/lib.rs` and runs `frc build`. One-shot mode, nothing resident, store warm. All times are `[TARGET]`.

| Step | Work | Budget |
|---|---|---|
| Start, map the store index, map the previous session table | a few page faults | 3 ms |
| Stat all inputs of the graph in parallel | 20,000 files | 5 ms |
| Lex and re-skeleton one file, compare digests | 100 KB | 1 ms |
| Item digests: one body differs, no signature does | | 1 ms |
| Check, borrow-check and lower that body | one task | 2 ms |
| Generate its instances | a few functions | 1 ms |
| Patch the executable, rehash changed pages, rename | clone plus a few pages | 5 ms |
| Verdict count, summary, exit | | 1 ms |
| **Total** | | **≈ 20 ms** |

Stat calls are the largest item. `frc watch` removes them with file events, and the first three rows disappear.

If the file holds macros that generate items, or the edit is inside a function under an attribute macro such as `#[tracing::instrument]`, that macro runs again. The body-edit lane includes that case.

### 8.14 What this section does not claim

A hit rate is not claimed for any project before edit replay (`INQ.06`) runs. Reuse between machines assumes identical compiler digests. The store does not make a first build faster.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **MRG.01** (G1) Store: object format, segments, mapped index | Segment files, the header of Appendix C, index with a perfect-hash base and a small delta, typed readers that validate offsets, and compaction. | A lookup in a store of 10^7 objects takes at most two cache misses on average, measured with hardware counters where available. | One file per object, sharded by prefix. |
| **MRG.02** (G1) Publication protocol, model and crash injection | Write, flush, publish protocol. TLA+ model of writers, readers, compaction and crash. A test harness that stops the process, or drops unsynced writes, at every step. | The model checker finds no violation with three writers, two readers, one compaction and one crash. | One writer, guarded by a file lock. |
| **MRG.03** (G2) Observation traces, absences included | Trace recording with typed facts, hash-consed observation sets that travel with cached answers (§8.12), trace storage, and lookup that compares digests. The tests use a model program whose tasks read every kind of fact through `Obs`, because real body checks come later. | Adding an impl reruns exactly the bodies that consulted its bucket. The test counts them. | Hash everything a crate can see. Correct, with far fewer hits. |
| **MRG.04** (G2) Audit sampling and mismatch bound | Idle-time recomputation of a random sample, the anytime-valid bound of §24.2, quarantine by object class, `frc store audit`. | A store with one corrupted object in 10,000 is detected within the sample count the bound predicts, over 100 trials. | Fixed-size sample on request. |
| **MRG.05** (G2) Limits, eviction and build history | Size limit with second-chance eviction by segment, never evicting what a running session uses, and an append-only history file for `frc why --history`. frankensqlite stays an option behind an owner decision. | The store stays within its limit plus one segment under continuous load. | Delete all segments of older compiler builds. |
| **MRG.06** (G5) Sharing objects between machines | Export, import and fetch of objects by content hash from configured, authenticated peers, using RABS contracts and ATP, with a higher audit rate for foreign objects. | A build with a warm peer and an empty local store gives the same bytes as a local build. | Copy segment files by hand with `frc store export`. |
| **MRG.07** (G1) Obs capability: no ambient reads (DEC-22) | `Obs` as the only route from tasks to shared facts, private world tables, and lints that deny statics, environment access and file access in task crates. | Negative: a task crate that tries to read a table directly does not compile. A compile-fail test proves it for every table. | Convention and review, with the mutation test as the only net. |
| **MRG.08** (G2) Validation ladder and reverse index (DEC-23) | Digests by session, crate, module and bucket, a stored reverse index from fact to observers, input checks by file metadata with the one-second rule. | After a body edit in a model graph of 300 crates, the number of traces opened is at most ten. | Validate every trace of changed crates. |

---

# Part III — Front End

## 9. Scalpel: Source to Resolved Items

### 9.1 Reading files before knowing which are needed

`mod foo;` names files one at a time, and following that chain is serial. Instead, Scalpel lists each package's source directories, reads every `.rs` file and lexes them all at once. Module resolution then finds its files already lexed. Unused files cost a few microseconds each. `#[path]` and `include!` targets outside those directories are read on demand. The volume is real: nushell's graph is 236 MB as written `[OBSERVED]`. At 1 GB/s per core that is 0.24 core-seconds, or about 7 ms on 35 busy cores, against a serial discovery of several thousand files.

**What exists** `[OBSERVED, busy host]`. `files/ahead.rs` does this for one crate at a time and follows its modules, in rounds: workers read, lex and parse all files that are known, and each `mod a;` in them whose conditions hold leads to a file for the next round. The files get their numbers only when the walk asks for them, in the order of the modules. So a wrong guess costs time and changes nothing. What only a macro leads to is read later. One worker needs 57 ms for the 525 files of nu_command, and 32 workers need 7 ms. Listing the directories of all packages first is not built.

### 9.2 Lexing

- **Token:** 8 bytes: kind, flags, 32-bit payload. Positions are in a parallel array that only diagnostics and spans touch.
- **Bracket links:** each opening delimiter stores the distance to its match. Skipping a function body or a macro argument is one step. Mismatched delimiters are found here.
- **SIMD:** whitespace, comment, identifier and string scanning with NEON and AVX2 kernels in `frc-unsafe-simd`, with a scalar version that must agree on every input.
- **Rust's hard cases:** nested block comments, raw strings with any number of `#`, lifetimes against character literals, `1..2` against `1.`, and edition-dependent prefixes. The lexer is stateless across tokens except for nesting depth.
- **Large files** (over 256 KB) are split. Each chunk's lexer starts at a guessed boundary, and the result is kept only if the previous chunk ends exactly there. Otherwise that chunk is lexed again.

`rustc_lexer` is the oracle: token-for-token equality over every file in the corpora and under fuzzing.

### 9.3 Parsing

The parser is hand-written recursive descent with precedence climbing, producing a flat preorder array of nodes. First pass: *item skeletons*. Attributes, visibility, names, generics and signatures are parsed. Bodies become a token range. Second pass, on demand and per body: statements and expressions.

`rustc` reports syntax errors inside bodies even under `cfg`-active but unused code, so every body is eventually parsed (C3). Parsing bodies late changes only when, not whether.

**What exists** `[OBSERVED, busy host]`. `crates/frc-scalpel` has the parser, with nodes of 12 bytes and both passes. A test writes `rustc`'s own tree in the same form and compares every node, its flags and its token. There is no difference in 12,930 files of the corpora, 3,141 of the standard library and 22,149 of `tests/ui`, and both accept the same files. 197 files of `tests/ui` have unstable syntax that goes to `rustc`. Files alone were not enough. When they had nothing left to show, random programs showed about 25 rules of `rustc` that no file had touched. After 220 million programs without a difference, 1.1 billion new ones still showed three more, such as that `a::<b>> ::c` is no comparison for `rustc`. Since the repairs, 700 million, half of them damaged, show none. So one more rare rule is likely. The programs have no line breaks and no tokens from macros.

On one core the parser reads 14 million lines per second into whole trees, and 26 to 32 million into skeletons. Both are inside the budget of §9.7. Tokens and tree together take 5 to 6 nanoseconds per byte, and `rustc`'s parser 4.8 to 6.0 times as long for the same files. Leaving bodies for later saves about half of the parser's time, but only a fifth to a quarter of the time for tokens and tree together. So the lexer is the part to improve, and what late bodies are really for is macro expansion (§9.5), not parsing.

Still missing are the packed tables below and the checks that `rustc` makes on the finished tree (`rustc_ast_passes`).

**Large tables stay packed.** One file of `encoding_rs`, a table of integers, makes up about a fifth of the source bytes that ripgrep compiles for its target `[REPORTED: review]`. A run of integer literals in an array is stored as one node with packed values and position deltas. Type, range and length are checked over the run, and the interpreter copies it into an allocation in one step. Lints that look at literals see the same values as before.

### 9.4 Macro expansion and name resolution

These two are mutually recursive: expansion adds names, and names decide which macro is called. `rustc` runs a fixed-point loop over the crate. Scalpel does too, restricted to module-level items, with three changes:

1. **Work is a worklist of unresolved calls,** each parked on the exact (scope, name) it needs. Defining that name wakes it. No repeated sweeps. For macros this is not worth building: of 895,548 calls in hyperfine, eza, nushell and asupersync with their libraries, only 1,134 lookups had to be repeated `[OBSERVED]`.
2. **Independent calls expand in parallel.** Expansion is a pure function of the macro, its input tokens and hygiene marks. Results merge in source order.
3. **`macro_rules!` matchers are compiled** once per macro. Rust picks the *first* arm that matches and treats some fragment parse failures as hard errors, so an arm may only be skipped if it provably cannot match. Two rules are enough for that. An arm whose first token has another kind is skipped. And each arm knows how many of its first steps are the same as in the arm before: if that one failed within them, this one fails too, else it goes on behind them. Within an arm, the matcher follows a single way as long as the next token leaves only one, and tries all ways at once, as `rustc` does, only where it leaves more.

**Hygiene.** Names carry a syntax context as `rustc` defines it: mixed-site for `macro_rules!`, call-site and def-site for procedural macros. A context is a handle, and equality is one compare.

**What exists** `[OBSERVED, busy host]`. `crates/frc-scalpel` expands single calls of `macro_rules!` and `macro`: definitions with all of `rustc`'s checks, fragments, metavariable expressions and syntax contexts. Igor's phase `macros` gives it each definition and each call that `rustc` expands, and compares the rule that was taken and every token with its spacing, edition and context. All 732,485 calls in ripgrep, just, fd, hyperfine, eza, nushell, asupersync and the libraries of each make the same tokens. So do 4,201 of 4,258 calls in three folders of `tests/ui`. Of the other 57, 20 have tokens that the comparison cannot write down, 14 are left to `rustc`, and 23 call macros whose definition is wrong or left to `rustc`. A program that hands every kind of fragment on to every other one adds 68,000 calls, three quarters of them wrong, and 320 of these are left to `rustc`: it repeats the attributes of some statements. A wrong edition, context, name or spacing, planted into the input, is noticed.

A call costs 0.9 to 1.4 µs, and `rustc` needs 6.6 times as long in ripgrep, 5.1 times in just and 4.6 to 5.8 times in the other five projects. The first version, which tried rule after rule and all ways at once, took twice as long. A definition costs 10 to 14 µs. That is as long as in `rustc` for ripgrep, and `rustc` needs 1.35 times as long for just. This section first gave 2.2 to 2.6 times for definitions. That came from reading each one a single time, so it showed the state of the caches and not the work. All of this is too little, because parsing and expanding together have to cost 28 times less than in `rustc` (K9, §26.3). For definitions the way there is to read each macro once: `rustc` reads those of a library again in every crate that uses them, and one process for the whole graph does not have to. Nobody has counted yet how much that saves.

What a macro makes is parsed as well, as items, statements, an expression, a type or a pattern, depending on where the call stands. What stood for a `$x` is one unit there, and `rustc`'s parser treats it in its own way in many places. For example, it refuses `if a && if b {} else {} $x` when `$x` is a block, and takes the same text with the block written out. Files show nothing of this, and random programs with such units in them found twelve kinds of text that only one of the two parsers took. Since the repairs, 180 million programs show no difference. In the seven projects, both parsers read all results as the same trees, with 11 million nodes, except for one that has tokens of several editions and could not be compared. `rustc`'s parser takes 5.5 to 6.4 times as long for them.

**Names, what exists** `[OBSERVED, busy host]`. The same crate finds out what names mean outside of function bodies. It knows modules, imports, globs and shadowing, preludes, other crates, visibility, the textual scope of `macro_rules!`, and the errors for names that are missing, private or ambiguous. The rules are those of `rustc`'s resolver (§9.11). It runs on one thread and in rounds, as `rustc` does, not yet as a worklist. Igor's phase `resolve` tells it what each piece of the crate declares and asks it every question that `rustc` asks its own resolver while macros are expanded. At the end it compares what each import stands for, and every name in every module with its visibility and the imports it came through.

| Compared | Crates | Questions about macros | Imports | Names in modules | Different |
|---|---|---|---|---|---|
| The seven projects with their libraries | 1,342 | 1,091,156 | 181,699 | 1,898,566 | 0 |
| The standard library | 31 | 64,432 | 9,267 | 327,853 | 0 |
| `rustc`'s own `tests/ui`, with helper crates | 23,620 | 106,875 | 10,712 | 224,072 | 0 |

In `tests/ui`, another 1,318 crates end before their names can be compared, and 101 calls use an unstable syntax for delegation that Scalpel leaves to `rustc`. Both sides must also agree on what is wrong. Of the 10,383 crates there that `rustc` accepts, Scalpel finds a fault in one, `imports/dummy-import-ice`. `rustc` should reject it too, but it takes two parts of a path for one because they have the same position. Of the 867 crates that `rustc` rejects with an error that could concern Scalpel, it finds a fault in 807. The errors in the other 60 were not looked for there: names in bodies and signatures that two globs bring, private types, the search for `main`, parameters of macros, attributes and unstable features. Two rules were still missing after all of this agreed, and only a search for each message of `rustc`'s resolver in those tests showed them: no macro may have the path of a tool's attribute, and no crate can call its own procedural macros. Five planted faults are all noticed: every item is `pub`, every module is `#[macro_use]`, hygiene is ignored, imports are resolved only at the end, and each import has the number of another one.

In this comparison `rustc`'s syntax tree says what the crate declares. The next one does without that tree.

**All of it together, what exists** `[OBSERVED, busy host]`. Scalpel expands a whole crate by itself (`SCL.08`). It starts at the first file, walks over what stands there (§9.6), looks up the calls, expands them with its own macros, parses what they make, walks over that, and goes on until no call is left. For names it also knows most macros of the compiler, such as `derive`, `cfg_select!`, `include!`, `format_args!`, `assert!`, `asm!` and `#[test]`. Two things come from outside: what other crates contain, which Igor reads from their metadata, and what the functions of macro crates make, which Igor writes down while `rustc` calls them. `rustc` finishes first. Then the piece that each call made must have the same steps as `rustc`'s, and in the end all imports and names must mean the same.

| Compared | Crates | Pieces | Steps | Different | Crates left to `rustc` |
|---|---|---|---|---|---|
| The seven projects with their libraries | 1,342 | 1,060,025 | 3,553,819 | 0 | 0 |
| Five of them with `--all-targets`, so with tests | 586 | 440,229 | 1,302,509 | 0 | 0 |
| The standard library | 31 | 50,202 | 316,170 | 0 | 0 |
| `rustc`'s own `tests/ui`, with helper crates | 21,947 | 102,529 | 496,440 | 0 | 1,963 |

In `tests/ui`, `rustc` rejects 1,710 of the crates that are left to it. The other 253 have almost only unstable syntax and macros in them, some headers before the first item and marks for the direction of text, attributes from the command, or macros nested too deep. Outside of `tests/ui`, no crate is left. Since calls are expanded by several workers (below), their order is no longer the one of `rustc`. For no crate that `rustc` accepts did that change the result. In four tests that it rejects for an ambiguous name of a macro, Scalpel now goes on with the other one of the two, and finds the same error.

**Several workers, what exists** `[OBSERVED, busy host]`. One thread looks calls up and applies the rules, because both need tables that grow with every call, and together they are a small part of the work. What the calls made is collected, and then all workers parse it and walk over it at once (`SCL.03/4`, `expand/rounds.rs`). The pieces are taken in again in the order of the calls. Only what may declare a macro for the calls behind it has to be read before the next call, and a look at its tokens outside of brackets decides that. So 895,548 calls needed 3,227 rounds. The `impl`s of derives are written and read in the same way, and so are signatures and bodies, item by item, when all names are final (`expand/units.rs`). What is cut into parts does not depend on the workers, so no number does either.

With 1, 8 and 64 workers, Scalpel finds the same in all 1,103 crates of those four projects, and 1,000 random orders of the parts make no difference in two tests that have a bit of everything. The comparisons of pieces, names, literals, types and items with `rustc` were repeated for these crates, for 2,495 crates of six projects with their tests, for the standard library and for `tests/ui`, and no verdict changed. A planted fault, words that keep the number that one worker gave them, was noticed in both crates it was tried on. `rustc` and Scalpel also stop at the same depth of macros in macros: in seven kinds of places and for three limits, both take what is one below the limit and refuse what is at the limit.

| Milliseconds, fastest of 5 | Workers | Files | Expansion | Signatures and bodies |
|---|---|---|---|---|
| nu_command, 525 files | 1 | 57 | 95 | 158 |
| | 8 | 11 | 87 | 26 |
| | 32 | 7 | 95 | 18 |
| | 64 | 7 | 97 | 21 |
| asupersync, 1,155 files | 1 | 450 | 1,831 | 1,876 |
| | 8 | 55 | 953 | 449 |
| | 32 | 37 | 1,098 | 433 |
| | 64 | 35 | 1,400 | 483 |

More than 8 workers bring little. In the expansion, most of what is left is serial: copying the tokens of derives, growing the one list of all tokens, and taking pieces in. For signatures and bodies, each worker first copies all tables of names. Both come next. One idea was given up: to expand equal calls only once. In nu_command, nu_protocol and asupersync, 67 to 76% of the calls of rules are different, but these make 85 to 90% of the tokens, and every copy would still need marks of its own.

Not there yet: calling the functions of macro crates (Marionette, §10), closing S1 module by module (§9.10), `cfg_accessible`, and `macro_rules!` with rules for attributes and derives. The calls that a `format_args!` becomes are no text here. They are made when bodies are read (§11.10). How long all of this takes was not compared with `rustc`.

**Standard derives, what exists** `[OBSERVED]`. `expand/compiler/derive.rs` writes the `impl`s of `Clone`, `Copy`, `Debug`, `Default`, `Eq`, `Hash`, `Ord`, `PartialEq` and `PartialOrd` (`SCL.06/1`). Each is written as Rust and then parsed like what any other macro makes. Names, bounds and types are copied from the type, so they still belong to who wrote them. No derive declares a name, so all are written at the end, when nothing else waits. The text of each call is compared with what `rustc`'s printer says about the same call, without attributes for lints, documentation and LLVM, which Scalpel does not write yet.

| Compared | Crates | Calls with the same text | Crates with another text |
|---|---|---|---|
| The seven projects with their libraries | 1,342 | 114,355 | 0 |
| The standard library | 31 | 5,106 | 0 |
| `rustc`'s own `tests/ui` | 24,888 | 3,790 | 1 |

The crate that differs, `proc-macro/derive-cfg-nested-tokens`, has a `#[cfg]` inside the length of an array. `rustc` decides it before the derive runs, and Scalpel afterwards, in the copy. The result is the same. In types with a macro call, `rustc` shows what the call made, so only what stands in front of it is compared. The option `-Zfmt-debug`, which changes what `Debug` writes, leaves the crate to `rustc`. Text was worth comparing beside meaning: it showed that Scalpel did not know this option, which no name had shown. A planted mistake, `self` for `&self`, is noticed.

**Literals and formats, what exists** `[OBSERVED, busy host]`. Scalpel knows what `concat!`, `concat_bytes!`, `env!`, `option_env!`, `stringify!`, `include_str!`, `include_bytes!`, `line!`, `column!`, `file!`, `module_path!` and `cfg!` say, also when one of them is an argument of another macro. For `stringify!` that takes `rustc`'s printer for tokens, with its rules about spaces and long lines, and for `line!` the outermost call. A `format_args!` becomes a list of texts and arguments, each with the number of the argument, its trait, width and precision. A test build describes each test by its name, its place and the message of `#[ignore]`. Igor compares every literal in every body with the one in `rustc`'s expanded tree, by its value and by how it is written, and every format part by part.

| Compared | Literals and formats | Of these made by macros of the compiler | Different | Text not known |
|---|---|---|---|---|
| The seven projects with their libraries | 2,355,425 | 79,638 | 0 | 8,359 |
| Five of them with `--all-targets`, so with tests | 876,697 | 34,701 | 0 | 3,632 |
| The standard library | 84,851 | 2,660 | 0 | 689 |
| `rustc`'s own `tests/ui`, with helper crates | 135,348 | 5,390 | 0 | 2,648 |

"Not known" means that Scalpel says so itself. In eza, all 1,632 of these are the text of an `assert!` without a message, which `rustc` prints from the syntax tree of the condition. The first run over `tests/ui` found six differences, among them two rules of `stringify!`, wrong literals in `concat_bytes!`, and the value of a foreign `static`, whose names `rustc` looks up although no value may stand there. In 55,000,000 random formats, both sides found the same parts and took the same texts for wrong.

The first version was too slow: `rustc` needed only 1.5 to 2.3 times as long for the imports, and 3.4 to 3.9 times for the questions about macros. Three things changed since. All that is known about a name lies in one place, so most lookups end after one step. A glob brings a name when somebody asks for it, and not before. And names are no longer copied from module to module. The way to measure changed too. Both sides used to take turns within one run, question by question, and each pushed the other's data out of the caches. Now Igor writes down what it told Scalpel and repeats it afterwards without `rustc` in between. That helps Scalpel, and `rustc`'s own times still come from the run where both take turns. In the first repetition `rustc` takes 5.6 to 12.0 times as long for the imports of the seven projects and 4.2 to 9.6 times for the questions, and in the fastest of several 7.0 to 16.0 and 7.0 to 13.4 times. The host was busy. Three parts are not compared yet: Scalpel is told what there is, while `rustc` walks over its syntax tree for that. Reading the tables of other crates is counted apart. And the last checks of all imports take Scalpel 14 to 470 ms per project, for which there is no number from `rustc` alone.

**Names in signatures and bodies, what exists** `[OBSERVED, busy host]`. After the last macro, Scalpel answers every path in signatures and bodies, decides whether a name in a pattern is a constant or a new variable, and finds the loop or block that a `break 'a` leaves (`SCL.07`). `rustc` keeps a table for each scope and looks through one after the other, from the inside to the outside. Here each name has a chain of what it is bound to now, so most lookups are done after one step, and what a name means in the module is found only once. Igor walks over `rustc`'s expanded tree in the order of `rustc`'s own pass, writes down where scopes start and end, what is bound there and which paths there are, and compares each answer with what `rustc` hands to its next stage.

| Compared | Crates | Paths to variables | Other paths | Jumps with a label | Different |
|---|---|---|---|---|---|
| The seven projects with their libraries | 1,342 | 4,712,537 | 7,391,656 | 971 | 0 |
| The standard library | 31 | 262,882 | 464,580 | 64 | 0 |
| `rustc`'s own `tests/ui`, with helper crates | 23,620 | 283,245 | 475,336 | 306 | 0 |

Another 8,162 paths in 209 crates of `tests/ui` belong to unstable syntax for delegation and are left to `rustc`. Wrong programs count as well. In `tests/ui`, 1,069 errors with a number, counted once per crate and number, come from both sides. The rest has known causes. Only `rustc` has those about lifetimes, unstable syntax for delegation and return types, the constructor `Self` of an outer item, which its type checker refuses, and one about a visibility. Only Scalpel has those in crates that `rustc` gives up for another reason, such as a missing library or a syntax error, and one where `rustc` says it in another way. Of the crates that `rustc` accepts, Scalpel still finds a fault only in `imports/dummy-import-ice`. One test has expected meanings that were written by hand before any program had seen its text, and a planted fault, constants in patterns taken for variables, is noticed. Twice while these tests were written, the expectation was wrong and Scalpel right.

Not there yet: links in documentation, the search for `main`, and unstable syntax for delegation, return types and `move(…)`.

In this comparison `rustc`'s tree says what stands in signatures and bodies. The next one does without that tree. After its own expansion (§9.4), Scalpel walks over its own trees, and where a call stood, over what it made. The piece of each call says which nodes a condition took away and which became another call, so nothing is decided twice. All names, new variables, targets of labels and complaints must be the same as before, in the same order. The `impl`s of the standard derives are compared as text (§9.4), because `rustc` and Scalpel write them at different times.

| Compared | Crates | Names in signatures and bodies | Different | Crates left to `rustc` |
|---|---|---|---|---|
| The seven projects with their libraries | 1,342 | 10,530,952 | 0 | 0 |
| Five of them with `--all-targets`, so with tests | 586 | 3,503,299 | 0 | 0 |
| The standard library | 31 | 657,799 | 0 | 0 |
| `rustc`'s own `tests/ui`, with helper crates | 21,947 | 608,464 | 0 | 1,963 |

These are the crates of §9.4, and those that are left are the same. Of the others in `tests/ui`, `rustc` accepts 10,117 and rejects 9,867. The first run over them found 33 differences. Most of them were labels in complaints, and two were rules that nobody had thought of: a constant like `{ empty! {} N }` is still a single name once the macro is gone, and a `$a:expr` that stands where a pattern should be stays an expression. This walk has not been made fast, and its time was not compared with `rustc`.

How long it takes: 69 ms for ripgrep with its libraries in the first repetition and 61 ms in the fastest of three, 175 and 155 ms for just, 298 and 247 ms for eza, 141 and 126 ms for hyperfine, 95 and 83 ms for fd. By its own report, `rustc` needs 554, 1,282, 1,976, 1,591 and 711 ms for its pass `late_resolve_crate`, in runs right before these. That is 6.6 to 9.1 times as long, but not for the same work: `rustc`'s pass also walks over the tree, resolves lifetimes, collects the traits in scope and finds unused labels. The host was busy, so this supports no claim.

**Lifetimes, what exists** `[OBSERVED]`. `rustc` decides in the same pass what each lifetime means, so Scalpel's walk does too (`CTX.04/2`). It knows what may be left out at each place, and what that stands for: a parameter that nobody wrote, the only lifetime of the inputs or that of `self`, `'static` in a constant, or one that is found later in a body. For the path of a type it has to know how many lifetimes the type has, which it asks about types of other crates. Igor then compares one lifetime after the other. Parameters have other numbers on both sides, so the same one must stand for the same one everywhere.

| Compared | Crates | Lifetimes | Different |
|---|---|---|---|
| The seven projects with their libraries | 1,342 | 786,999 | 0 |
| Five of them with `--all-targets`, so with tests | 586 | 252,264 | 0 |
| The standard library | 31 | 42,587 | 0 |
| `rustc`'s own `tests/ui`, with helper crates | 19,984 | 54,982 | 0 |

Lifetimes that an expression leaves out, as in `f::<u8>(x)`, are always found later and are not in these numbers. The first run found one mistake: in `where 'a: 'b`, the walk had forgotten `'a`. It also found that `'r#static` is `'static`. The errors count as well. In `tests/ui`, both sides find the same set of errors about lifetimes in each crate, with one exception: `rustc` refuses a lifetime in `const { … }` only as it checks types, if an unstable feature for constants is on. Whether a parameter is bound early or late is decided in Cortex, which now reads these lifetimes (§11.10) and decides it as `rustc` does. Lints about lifetimes are missing.

**Traits in scope, what exists** `[OBSERVED]`. In `a.b()` and in `a::b`, only types decide which `b` is meant. But whether a trait is in scope has nothing to do with types, so the walk notes for each such name which traits can be seen there and have a member called `b` (`SCL.07`). Most places in a module ask for the same few names, so each answer is kept for its module and each list exists once: the type checker gets the number of a list. Foreign globs are read in full only when the first method call asks. Igor compares each list with the one that `rustc` gives its type checker. The order does not count, because two traits that fit are an error in any order.

| Compared | Crates | Lists of traits | Different |
|---|---|---|---|
| The seven projects with their libraries | 1,342 | 1,444,969 | 0 |
| Four of them with `--all-targets`, so with tests | 404 | 337,027 | 0 |
| The standard library | 31 | 67,669 | 0 |
| `rustc`'s own `tests/ui`, with helper crates | 19,732 | 52,474 | 0 |

The first version kept the traits in the order in which it found them. That was the order of `rustc` everywhere but in 529 lists of nushell, where a foreign glob was read later. Lists are now sorted, and the lint about traits from two globs that disagree is missing.

**Glob imports and shadowing** follow `rustc`'s rules, including the ambiguity errors that arise when an expansion later introduces a conflicting name. The resolver keeps the reason for each binding so that a late conflict is reported exactly.

### 9.5 The may-declare analysis

To seal S2 without expanding every body, Scalpel must know which bodies could declare something visible outside. For each body it computes a bit from:

- the tokens `impl`, `macro_rules`, `macro_export`, `extern`, and attributes that register items;
- for each macro call, whether that macro's transcribers can produce such tokens, directly or by forwarding caller tokens, as a least fixed point over the macro call graph;
- any procedural macro call, which always sets the bit unless its expansion is already stored.

Derives inside a body count too. Built-in ones add only impls for the type they stand at and are clear. Any other derive is a procedural macro.

The bit may be wrong only in the safe direction. Standard macros such as `vec!`, `println!`, `assert_eq!` and `matches!` are proved clear when the standard library image is built.

K2 applied this rule by macro name to the corpora. Under 2% of bodies keep the bit in every project, and no body judged clear declared anything visible outside `[OBSERVED]` (§26.3). The danger is real, though. In `zerocopy`, `transmute_ref!` is used as an expression and adds an `impl SizeEq` that the whole crate can see.

An impl whose type or trait is declared in the same body cannot be named from outside. Nearly all impls found in bodies are of this kind, most of them visitors for `serde`. If flagged bodies ever hold up S2, such impls can be judged clear as well.

### 9.6 Editions and `cfg`

Each token range carries its edition, because macros mix editions across crates. `cfg` is evaluated on skeletons before resolution. `cfg` inside bodies is evaluated when the body is parsed.

**What exists** `[OBSERVED, busy host]`. Scalpel finds out by itself what the files of a crate declare (`SCL.08`). It starts at the first file, reads the file of each `mod a;` from where `rustc` would take it, decides `cfg` and `cfg_attr`, and knows which attributes belong to macros. A node with such an attribute becomes one call as a whole, together with the paths of the derives behind it. All of this happens in one walk over the flat tree, and no tree is changed. The result is a list of steps: declare this, enter that module, here is a call. The tables of names take the list as it is. Igor compares it with the list that comes from `rustc`'s tree. Both must have the same steps in the same order, with equal visibilities, paths and contexts, and every call must stand at the same place.

| Compared | Crates | Files | Steps | Macro calls | Different |
|---|---|---|---|---|---|
| The seven projects with their libraries | 1,342 | 15,729 | 1,152,790 | 131,949 | 0 |
| The standard library | 31 | 895 | 126,340 | 7,638 | 0 |
| `rustc`'s own `tests/ui`, with helper crates | 22,419 | 23,105 | 444,311 | 45,963 | 0 |

Another 1,199 tests and two helper crates are left to `rustc`. It rejects most of these tests too, usually for wrong syntax. It accepts 132. Of these, 83 have unstable syntax, most of it for delegation, contracts and `move(…)`, 18 have names with letters outside ASCII, 15 have a header before the first item or marks for the direction of text, 11 get attributes from the command, four are nested deeper than Scalpel follows, and one is of an edition that is not finished. Errors were compared as well. Where `rustc` complains about a condition in a file, Scalpel does too. A small program has 1,560 items with every order of three attributes out of ten, or out of seven where only those are allowed: conditions, derives, marks and macros. The numbers that it must give were worked out by hand first. With the loop of §9.4 all calls of each item are compared, one after the other, and all are the same. A planted fault, a crate without any of its settings, is noticed.

For ripgrep with its libraries, the walk takes 17 ms, and 145 ms together with reading and parsing the files, on one thread. `rustc` does the same in several passes and reports no time for it.

What macros make goes through the same walk (§9.4). Not there yet: checks of the attributes that are no macros, and which of them are unstable. An attribute that nobody knows is an error, as in `rustc`, and so is one that belongs to a derive that is not there.

### 9.7 Budget

| Step | Budget per core `[TARGET]` |
|---|---|
| Lexing | 1 GB/s |
| Skeleton parsing | 10 M lines/s |
| Full parsing | 5 M lines/s |
| Outline of a 300-crate graph, from first read to last S2, on 64 cores | 120 ms excluding procedural macros |

The lexer reaches 0.23 to 0.36 GB/s (K9, §26.3), the skeletons 26 to 32 M lines/s and full parsing 14 M lines/s `[OBSERVED, busy host]`.

### 9.8 Failure modes

| Failure | Response |
|---|---|
| Syntax the parser does not know | Crate goes to R1, and the missing construct is named. |
| Recursion limit in expansion | Same limit and error as `rustc`. |
| A body was judged clear but declares something | Caught when that body is expanded. Internal error in release builds, retried at R1. Fatal in tests. |

### 9.9 Attribute macros are outline work

`#[tokio::main]`, `#[tracing::instrument]`, `#[async_trait]` and similar attributes take a whole function or impl as input and may add, rename or remove items. The function's body therefore belongs to the *input* of outline work, although it is body text. Consequences:

- S1 cannot close before these macros have run. They get chain priority.
- Their inputs are cached by content, so only the edited function reruns.
- The result of an attribute macro is parsed as a skeleton plus deferred bodies, like source text.
- K2 counts such items separately from bodies that merely might declare something.

Derives need care as well. They cannot change the item they are attached to, but a custom derive may add *any* items: `derive_builder` creates a new struct `FooBuilder`. A late name can also shadow a glob import and so change what an existing path means. Therefore:

- **Built-in derives** (`Debug`, `Clone`, `PartialEq` and so on) emit only impls. They hold S2 and not S1.
- **Custom derives** hold S1 for their module, like attribute macros. The resolver counts both kinds of outstanding work separately.

Scalpel does this for whole crates. Built-in derives go to a list of their own, and the names of the crate are final without them. A custom derive that makes a struct with the name of one behind a glob import gives the same meaning as in `rustc`.

**Some answers are final before S1.** A path that finds an *explicitly declared* item, not one imported by a glob, may use it at once. No later expansion can shadow such an item, because a second declaration of the same name in the same namespace is an error. Only two kinds of answer have to wait: "found through a glob" and "not found". Most cross-crate paths are of the first kind, so a dependent can often resolve its imports while the custom derives of its dependency are still running. This holds for types and values. Macro names follow textual order, where a later definition may shadow an earlier one, so they always wait as §9.4 describes.

### 9.10 Seals by module

A crate-wide S1 makes a large crate wait for its slowest macro, and all its dependents with it. K1 shows that this matters: three crates of nushell hold 64% of the chain (§26.3). So S1 closes module by module. A module scope closes when no unexpanded item-position macro, attribute macro or custom derive remains in it or in any module it glob-imports. Dependents can then resolve paths into closed modules while others are still open. The soundness condition is that no later expansion can add a name to a closed scope. Rust guarantees this apart from `#[macro_export]`, which places names at the crate root and so keeps only the root's macro namespace open.

### 9.11 Where `rustc` keeps the rules

The port map. Paths are at the pinned commit `[OBSERVED]`.

| Rule | rustc source | Notes |
|---|---|---|
| Building module scopes | `rustc_resolve/src/build_reduced_graph.rs`, `def_collector.rs` | 88 KB together |
| Import fixed point, globs, ambiguity | `rustc_resolve/src/imports.rs`, `ident.rs` | 184 KB. The order-sensitive part. |
| Macro name lookup and scopes | `rustc_resolve/src/macros.rs` | textual scope of `macro_rules!`, path-based scope, preludes |
| Paths inside bodies | `rustc_resolve/src/late.rs` | 256 KB, much of it recovery |
| Expansion loop | `rustc_expand/src/expand.rs`, `placeholders.rs` | 115 KB |
| `macro_rules!` | `rustc_expand/src/mbe/` | matcher 28 KB, transcriber 44 KB, checks 24 KB |
| Built-in macros and derives | `rustc_builtin_macros` | 445 KB: `format_args!`, `asm!`, `cfg`, test harness, derives |
| Attributes | `rustc_attr_parsing` | 574 KB |
| Procedural macro server | `rustc_expand/src/proc_macro_server.rs` | 33 KB |

### 9.12 What this section does not claim

We do not claim that `macro_rules!` automata help: ftlc gives no evidence and neither do we, and `SCL.03` measures it. We do not reproduce `rustc`'s recovery after syntax errors. The official message comes from `rustc` (DEC-14). Lexing is a small share of build time, so a fast lexer is necessary and not a source of advantage.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **SCL.01** (G1) Lexer with bracket links and SIMD kernels | Tokens of 8 bytes with separate positions, bracket links, NEON, AVX2 and scalar scanners, chunked lexing of large files, edition-dependent prefixes, raw strings, nested comments. | Token-for-token equality with `rustc_lexer` on all corpora and 10^9 bytes of fuzz input. | The scalar version. |
| **SCL.02** (G1) Parser: item skeletons, then bodies | Flat preorder tree, skeleton pass, body pass on demand, all editions, unstable syntax used by the standard library, and packed nodes for long runs of literals (§9.3). | The tree equals `rustc`'s AST, through a normalized dump, on every file of the corpora and the standard library. | Send the crate to R1 and name the construct. |
| **SCL.03** (G2) `macro_rules!` with hygiene | Matcher, transcriber, fragment parsing, metavariable expressions, syntax contexts, first-token dispatch compiled per macro, expansion of independent calls in parallel. | Expanded tokens and syntax contexts equal `rustc`'s on every call in the corpora. | Arms in order, without dispatch. |
| **SCL.04** (G2) Module scopes, imports and globs as a parked worklist | Module tables, `use` declarations, glob imports with shadowing, re-exports, preludes, extern crates, visibility, ambiguity errors. | Every path at item level resolves to the same definition as in `rustc` on the corpora. | Repeated sweeps as in `rustc`. |
| **SCL.05** (G2) May-declare analysis | Per-body bit from tokens and macro transcribers with a fixed point over macro calls, separate counts for attribute macros, a check at body expansion that catches wrong clears. | No body judged clear declares anything visible outside, on all corpora and `tests/ui`. | Expand every body before S2. |
| **SCL.06** (G2) Built-in macros, derives and `format_args!` | All built-in macros of the pinned compiler, standard derives, `format_args!` with its lowering, `asm!` parsing, test and bench harness, `cfg_select!` and the environment macros. | Expansions equal `rustc`'s after normalization, for every use in the corpora. | R1 for crates that use a missing macro. |
| **SCL.07** (G2) Path resolution inside bodies | Ribs for locals, labels, generic parameters and items declared in bodies, textual macro scopes, disambiguation between bindings and constants in patterns, edition rules. | Every path in every body of the corpora resolves as in `rustc`, by definition identity. | None needed. |
| **SCL.08** (G2) Attributes, `cfg`, editions and attribute-macro ordering | Attribute parsing with validation, `cfg` and `cfg_attr` evaluation, order of derive helpers and attribute macros, separate accounting of outstanding work for S1 and S2, and early use of explicitly declared names (§9.9). | The order in which attributes and derives apply equals `rustc`'s on a table of 50 combinations. | Hold S1 until all macros have run. |

---

## 10. Marionette: Procedural Macros and Build Scripts

### 10.1 Why this decides the target

A typical application graph has `serde_derive`, `thiserror`, `clap_derive` or `tracing-attributes` below most of its crates. All of them need `syn`, `quote` and `proc-macro2`. Under Cargo this chain takes seconds, and nothing above it can start expanding. With a 200 ms budget for the whole critical chain, this is the largest single risk (R-06).

### 10.2 Four measures, in order of value

1. **Reuse.** Macro crates change rarely. After the first build their code is in the Morgue. In every lane but the coldest the chain is a lookup.
2. **Compile less.** From the macro entry points, compile only reachable functions, with Reflex and no debug information. A single derive uses a fraction of `syn`. Checking the remaining bodies is bulk work, off the chain.
3. **Start early.** Macro crates and their dependencies get chain priority from the first millisecond.
4. **Memoize expansions.** The same `#[derive(Serialize)]` input gives the same output. Keyed by macro identity and input tokens without spans, then spans are reattached.

Crates that do not use a macro do not wait. S1 for a crate waits only for the macros it calls at module level.

**Which compiler builds the macros?** Until every crate of a macro's own graph is at R3, code that ships must not depend on an unqualified macro build (`FRC-INV-26`). Then `rustc`'s bodies are used for it, as at R1. Measures 2 and 3 thus reach full effect only once `syn`, `quote` and their relatives are at R3. They are ordinary Rust without unusual features, so they are early candidates.

### 10.3 The host

Macros are arbitrary native code and may crash, loop, read files or depend on global state. They run in a separate process:

- **Transport.** Token streams travel as flat arrays in shared memory. The macro-side `proc_macro` library is compiled from the pinned `library/proc_macro`, with its server calls answered locally wherever possible. Most macros need two messages per call: input and output.
- **Pool.** Several host processes, each serving many calls. `rustc` runs a crate's macros in one process in expansion order, so a macro with global state can observe that order. A macro crate that writes to mutable statics is run in one host, in source order (`OQ-06`).
- **Limits.** Time and memory limits per call. A crash is reported as a macro panic with its message.

### 10.4 Purity

A memoized expansion must depend only on its key. The host therefore observes. On Linux a seccomp filter, and on macOS a sandbox profile, reports any file, environment, clock, random or network access outside the declared `tracked_env` and `tracked_path` interfaces. A macro that does such a thing still works. Its expansions are marked impure, recorded with what they read, and not reused unless those reads can be validated.

### 10.5 Build scripts

The same observer runs `build.rs`. Cargo trusts `rerun-if-changed`. frc obeys those directives for *whether* to rerun, exactly as Cargo does, and additionally records what the script really read. A mismatch is reported once as a warning, because it is a bug in the package. Scripts that call a C compiler are bounded by that compiler. Their output is stored by observed inputs, so it is paid for once per machine.

Build scripts and macros that need the network fail in the sandbox under `--hermetic` and run normally by default.

### 10.6 A tempting shortcut, deferred

We could implement `Serialize`, `Debug` or `Error` derives natively in the compiler. ftlc builds in common type traits this way `[OBSERVED]`. It would remove `syn` from many builds. It would also duplicate someone else's semantics. Allowed only for an exact source hash of the macro crate, with expansions compared to the real macro in the audit. Not before G4, and only if the measured chain needs it (`OQ-07`).

### 10.7 The chain in numbers

For a crate that derives `Serialize`, the chain from an empty store is: read and lex `unicode-ident`, `proc-macro2`, `quote`, `syn`, `serde_derive`; close their outlines; check, lower and generate the functions the macro reaches; load; expand; continue with the dependent's outline.

`[MODEL]` Suppose the reachable part of `syn` and friends is 6,000 functions and 60,000 lines. At 0.4 M lines/s checking is 0.15 core-seconds, and generation at 60 µs each is 0.36. On 35 cores that is about 15 ms if it were perfectly parallel. The chain through those crates' outlines adds perhaps 30 ms. So a cold procedural-macro chain of 50 to 80 ms looks possible, *if* checking the unreached remainder of `syn` is pushed off the chain. Its verdict is needed before exit 0, not before the macro runs.

**Running unverified code.** A macro runs before the last body of its crate is checked. If that later check fails, the build fails, and nothing it produced is published. The macro process is sandboxed as usual. The functions it executed were themselves checked, because generation needs checked bodies.

### 10.8 What the host must imitate

- `proc_macro::Span` methods, including `source_text`, `file`, `line` and joined spans. Macros build error messages and sometimes names from them. An expansion that read positions is keyed by them as well. One that read `source_text` is keyed by the text, comments included.
- `TokenStream` printing. Many macros parse the output of `to_string()`, so spacing must equal `rustc`'s. Golden tests cover it.
- `proc_macro::tracked::env_var` and `path`, `OUT_DIR`, `CARGO_*` variables per invoking crate, and the working directory.
- `HashMap` iteration order inside a macro is random per process under `rustc` too. A macro whose output depends on it is unstable today. We run it with a fixed seed and report the macro if two seeds disagree in audit mode.

### 10.9 Shared work between macro crates

A large project has dozens of macro crates, and nearly all of them use `syn` and `quote`. `cargo` compiles `syn` once per feature set and then links it into every macro library. frc has one instance table (§15.5), so each function of `syn` is generated at most once per version and feature set. Macro crates that keep state run in separate processes, and those processes map the same code pages.

### 10.10 Scripts that ask, and scripts that compile C

**Scripts that ask.** Many build scripts only run `rustc --version` or try to compile a few lines. Each run starts a process and sits on the chain. In a small project a handful of them can use up a 50× budget. frc answers these questions itself (§20.7, `MAR.06`).

**Scripts that compile C** are the hardest limit on the cold target. A graph that contains SQLite, OpenSSL or zstd waits for a C compiler that we do not control. No Rust compiler, however fast, can finish sooner than the longest of those compilations. §23.2 therefore reports this *foreign floor* for each project.

What we can do is stop C work from blocking Rust work. The dependents of a `-sys` crate need its directives and generated bindings. They do not need its object files until the link, and frc owns the link. So `CC`, `CXX` and `AR` point to a small client. It records the job, returns a placeholder object, and runs the real compiler beside the build, under the session's core limit. Real objects replace the placeholders before the link.

This is safe only under strict rules:

- Exit 0 is never given while a job is pending.
- Only invocations with `-c` whose result goes into an archive are deferred. A compilation is never deferred if its output is executed, inspected or used to decide something, as `configure`-style tests do. If a script opens a placeholder, the client waits for the real file first.
- If a deferred compilation fails, everything the script produced is discarded, and the script is rerun with the real compiler in place. Some scripts react to a failure by trying something else, and that must still work.
- `ar`, `ranlib` and `nm` read the objects, so the same client handles them.
- CMake and other build systems with their own dependency logic are not covered, and the summary says so.

The gain is overlap. The floor itself stays where it is. In every lane but the coldest, stored objects remove the C work altogether.

### 10.11 What this section does not claim

The sandbox prevents accidents and detects impurity. It is not a defence against a malicious macro on the build machine beyond what the operating system provides. The time of C compilers counts in full in the lanes. How many scripts tolerate a placeholder object is unknown until `MAR.07` tries the corpora.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **MAR.01** (G2) Macro host process and `proc_macro` server | Host executable, shared-memory transport of token streams, the bridge of the pinned `library/proc_macro`, spans with source text, limits for time and memory, a pool with one host per stateful macro crate. | Expansions of the 50 most used macro crates equal `rustc`'s, token for token, spacing included. | Expansion through Igor. |
| **MAR.02** (G2) Sandbox and purity observation | Linux filter and macOS profile that report file, environment, clock, random and network access, a purity record per expansion, and `--hermetic`. | Negative: a macro that reads a file outside its declared inputs is marked impure, and its expansion is not reused after the file changes. | Reuse only macros on a reviewed list. |
| **MAR.03** (G2) Expansion reuse | Key from macro identity and input tokens without spans, reattachment of spans, extra key parts when a macro read positions. | Moving a derived struct down by ten lines reuses the expansion, and an error inside it points to the new lines. | Rerun every macro. |
| **MAR.04** (G2) Build scripts: execution, directives, reuse | Compile and run `build.rs`, parse all `cargo::` directives, obey `rerun-if-*` exactly as Cargo does, record what was really read, store output trees. | For the corpora, directives, `OUT_DIR` contents and the decision to rerun equal Cargo's. | Let Cargo run build scripts. |
| **MAR.05** (G2) Compile macros with Reflex, reachable part first | Macro crates at chain priority, code generation for functions reachable from the entry points only, one shared copy of `syn` and `quote` for all macros in the host, remaining bodies checked later. | With 45 macro crates in one graph, each `syn` function is generated at most once per feature set and version. | Build macro crates through R0. |
| **MAR.07** (G3) Run C compilers beside the build instead of in front of it | A `CC`, `CXX` and `AR` client that records the job, returns a placeholder object and runs the real compiler under the session's core limit. Real objects replace placeholders before the link. Results are stored by content. | Output is byte-identical to a build with the client off. | Run C compilers in place, and store their results. |

---

## 11. Cortex: Types and Traits

### 11.1 Scope

Collection of signatures, well-formedness, coherence, type inference, method lookup, coercion, trait solving, closure analysis, exhaustiveness and layout.

### 11.2 Trait solving

`rustc_next_trait_solver` is generic over an `Interner`. Cortex implements that interface over its own tables, as rust-analyzer does `[REPORTED]`. The crate is about 14,600 lines and is also published as `ra-ap-rustc_next_trait_solver` `[OBSERVED]`; we take a registered snapshot of the pinned commit (DEC-32). This gives us the acceptance behaviour of the default nightly solver from the start. Speed then comes from *around* the solver:

1. **Impl index.** For each trait, impls are bucketed by a fingerprint of the self type's head and up to three argument heads. Most queries touch one candidate.
2. **Trivial goals.** `u32: Copy` and similar ground goals are answered from per-type flags or a table. Nethercote's December work shows how much such goals matter `[REPORTED]`.
3. **A shared answer cache** for ground and canonical goals, keyed by goal, parameter environment and the set of crates visible. Read without locks. Provisional results inside cycles never enter it.
4. **Failures are cached too,** since method probing asks mostly failing questions.
5. **Parameter environments are interned** and elaborated once.

A fast path that answers must agree with the library solver. `FRC_VERIFY=traits` runs both on every goal. Bulk comparison over the corpora is part of Inquest.

### 11.3 Inference

Each body is checked by one task with private state:

- a union-find with an undo log for type, integer, float and constant variables, so that a probe is snapshot, try, roll back;
- a list of pending obligations, retried when a variable they mention is unified, not in rounds;
- region variables collected as constraints and passed on to Custody. Cortex erases regions for its own decisions, as `rustc` does.

The order in which `rustc` applies expectations, coercions, fallback and closure signature deduction is observable: it decides which programs compile. Cortex ports that order function by function from `rustc_hir_typeck`, with the source commit noted in the module. This is the largest port in the project, and the one where cleverness is least welcome. We change the data structures and keep the decisions.

**Probing never formats.** A failed probe returns a code. If the body fails overall, it is checked again in explaining mode, on a cold path, to build the diagnostic.

### 11.4 Method lookup

Candidates come from a per-name index: inherent impls by self-type head, and traits in scope that have a method of that name. Autoderef steps are computed lazily. For a common call such as `v.len()` the answer is a cached (receiver head, name, traits-in-scope digest) entry, valid only when the receiver type is known at that point.

### 11.5 Coherence and well-formedness

Overlap checks run per trait in parallel and only between impls whose fingerprints may unify. The orphan rule is a local check. For a dependency from the Morgue, only pairs with a new impl are examined.

### 11.6 When a body does depend on another body

| Case | Handling |
|---|---|
| `-> impl Trait` and `async fn`: a caller may need the hidden type for auto traits such as `Send` | The defining body is checked on demand. The caller parks. A cycle is an error in `rustc` and here. |
| Constants and `const fn` in types, array lengths, discriminants, patterns | Evaluated on demand (§13). |
| Closures | Checked with their parent body. |
| Inferred outlives bounds, variances, auto-trait structure of types | Computed from signatures, by a parallel fixed point per crate, when first asked for. |
| `#[inline]` and cross-crate inlining | A back-end matter. Not a checking dependency. |

### 11.7 Exhaustiveness and layout

`rustc_pattern_analysis` and `rustc_abi` are used as ported libraries. Layout must match `rustc` exactly, since programs observe `size_of`, and unsafe code relies on niches `rustc` documents. Layout results are ground facts and are stored with the type.

### 11.8 Repetitive code

Derive output and macro-generated impls make thousands of bodies that differ only in names. Before checking, a body's token stream is normalized by replacing each resolved path with an ordinal. If a body with the same normal form was already accepted *and* the facts observed for each ordinal are equal, the verdict is reused, and the generic body is the stored one with its ordinals bound to other items. This is the ordinary Morgue rule applied inside one session.

**This is common.** In each of seven projects, 30 to 41% of all tokens after expansion are in bodies that equal an earlier one up to names, and 55 to 69% of all bodies are such repeats `[OBSERVED]` (K2, §26.3). Most are derive output: `fmt`, `clone`, `eq`, `deserialize`. The count is an upper bound. It compared literals by kind only, and it did not ask whether the facts are equal. The real normal form keeps the values of literals, because lints and constant evaluation look at them. `CTX.15` builds this and measures what is left.

### 11.9 Budget

0.4 M expanded lines per second per core for inference, including trait solving `[TARGET]`. In the model of §0.5 that is 75 µs per body. At most 35 µs of it may go to trait goals, which is what K6 leaves after the redesign of §11.13 `[MODEL]`. Shared-cache hit rate and solver time per body are reported by `frc why`.

### 11.10 Where `rustc` keeps the rules

Paths at the pinned commit. Sizes `[OBSERVED]`.

| Decision | rustc source | KB | Class |
|---|---|---|---|
| Expression checking, expectations | `rustc_hir_typeck/src/expr.rs`, `fn_ctxt/checks.rs` | 306 | F-02 to F-10 |
| Patterns and binding modes | `rustc_hir_typeck/src/pat.rs` | 148 | F-13 |
| Coercions, least upper bounds | `rustc_hir_typeck/src/coercion.rs`, `demand.rs` | 153 | F-04, F-17 |
| Method probing and confirmation | `rustc_hir_typeck/src/method/probe.rs`, `confirm.rs` | 149 | F-09 |
| Closure capture analysis | `rustc_hir_typeck/src/upvar.rs`, `expr_use_visitor.rs` | 194 | F-14 |
| Closure signatures | `rustc_hir_typeck/src/closure.rs` | 47 | F-14 |
| Casts, operators, calls | `cast.rs`, `op.rs`, `callee.rs` | 165 | F-02, F-10, F-15 |
| Lowering written types | `rustc_hir_analysis/src/hir_ty_lowering/` | 330 | F-05 to F-08 |
| The order of parameters, clauses and arguments | `rustc_ast_lowering/src/item.rs`, `path.rs`, `lib.rs` | 252 | F-05 |
| What `for`, `?`, `.await`, patterns and formats stand for | `rustc_ast_lowering/src/expr.rs`, `block.rs`, `pat.rs`, `format.rs` | 150 | F-02, F-13 |
| Well-formedness | `rustc_hir_analysis/src/check/wfcheck.rs` | 122 | F-05, F-06 |
| Impl items against trait items | `check/compare_impl_item.rs` | 116 | F-06, F-19 |
| Lifetime binding | `collect/resolve_bound_vars.rs` | 118 | F-21 |
| Coherence | `rustc_hir_analysis/src/coherence/`, `rustc_trait_selection/src/traits/coherence.rs` | 110 | F-06 |

`fn_ctxt/suggestions.rs`, `method/suggest.rs` and the `error_reporting` trees, together more than 1.5 MB, are not ported.

**From Scalpel's trees to signatures, what exists** `[OBSERVED]`. `frc-cortex/src/read.rs` reads each item off the expanded tree, as it is written (`CTX.04/1`). It puts the parts in the order that `rustc`'s lowering has: parameters that nobody wrote behind the others, every bound as a clause, and `Fn(u8) -> u8` as the arguments of a trait. The prototype from K10 (§26.3) makes signatures from that and checks the items, as it did before from `rustc`'s HIR. So both can be compared item by item, with the same code behind them and with `rustc`'s own signatures beside them.

| Compared | Crates | Items from Scalpel | From `rustc` | Signatures the same | Left out | Different |
|---|---|---|---|---|---|---|
| The seven projects with their libraries | 1,342 | 1,289,049 | 140 | 1,284,824 | 4,365 | 0 |
| Six of them with `--all-targets`, so with tests | 2,495 | 1,405,648 | 84 | 1,397,706 | 8,026 | 0 |
| The standard library | 31 | 96,032 | 2 | 95,824 | 210 | 0 |

The items from `rustc` are the lists of functions that it adds to macro crates. The row with tests has all projects but `nushell`. What the projects leave out are functions that return a hidden type, such as `impl Iterator` or that of an `async fn` (`CTX.14`). The standard library also has the `rust-call` ABI, pattern types, aliases of traits and `const` bounds. In each of these crates both ways lead to the same verdicts about items, for the same reasons. In `tests/ui`, 23,396 crates were compared, and Scalpel's tree could be read in 18,524 of them. The counts differ in 207. In all but one of the differences between reasons, the new reader leaves an item out, and nothing is accepted that was not accepted before. All 207 are tests with errors or with unstable features, such as pinned references. `rustc` still computes the constants in types, such as the length of an array.

`tests/ui` found five mistakes in the first version that the projects and the standard library had not shown. The worst one: an `impl Debug` that only stands inside the length of an array became a parameter of the function around it.

**From Scalpel's trees to bodies, what exists** `[OBSERVED]`. The prototype from K7 got each body from `rustc`'s HIR. `frc-cortex/src/read/bodies.rs` now reads the bodies of functions and constants off the expanded tree instead, with the meaning of names, the traits in scope and the lifetimes that Scalpel found. `for`, `?`, `.await`, `format_args!`, `let … else` and some others become what they stand for, in the same order as in `rustc`'s lowering, because the order decides what is inferred. Cortex checks each body as before. The type of every expression, each coercion and each chosen method is compared with `rustc`'s.

| Compared | Crates | Bodies | From Scalpel | From `rustc` | The same as in `rustc` | Left out by Cortex | Different |
|---|---|---|---|---|---|---|---|
| The seven projects with their libraries | 1,342 | 803,959 | 803,216 | 743 | 803,672 | 287 | 0 |
| Six of them with `--all-targets`, so with tests | 2,495 | 990,404 | 990,024 | 380 | 990,144 | 260 | 0 |
| The standard library | 31 | 65,471 | 65,064 | 407 | 65,339 | 113 | 19 |

What the projects leave to `rustc` has inline assembly (278), is in the crate `ahash`, which turns on the unstable `min_specialization` (305), is a list of functions that `rustc` adds to a macro crate (140), or has other reasons (20).

A few functions of the library want some of their arguments to be constants, such as the second one of `_mm_shuffle_epi32(a, 0x4E)`. `rustc` makes `_mm_shuffle_epi32::<0x4E>(a)` of that, and the argument becomes a constant with a body of its own. Cortex does the same. `rustc` makes these definitions, and those of names in `<…>` that turn out to be constants, only after it has looked up all names. So Scalpel keeps a list of them, and Igor finds the definition of each by its place.

The row with tests first lacked `asupersync` itself with its tests. That crate alone has 267,652 bodies and more than half a million definitions, and a table in Cortex had no room for them. The row also showed a right body that Cortex rejected, `RangeSubset::new_tree` in `proptest`. In `S { start: a, end: b }`, the type that is expected around it is only a hint for the fields, and Cortex had taken it for a fact. Both are repaired.

A crate that uses one of 47 unstable features which Scalpel's rules do not cover goes to `rustc` as a whole. In the standard library, which was read in spite of its features, Cortex gives the same answers from both trees. The 19 that differ there are types with a pattern in them, such as `1..`.

In `tests/ui`, 23,317 crates have 89,276 bodies, and 63,465 of these come from Scalpel. What counts there is that a wrong program stays wrong: compared with a run that reads HIR, no body went from rejected to accepted. In 16 crates a reason is worded differently or a goal stays open instead. Three crates were in only one of the runs. In two of them, both with procedural macros that the same crate calls, Igor stops with a panic. In the third, `type-alias/lack-of-wfcheck`, the run never ended, because it asked for the value of `{ loop {} }` in an alias that nobody uses. That is repaired.

A planted mistake, a borrow of the other kind in each body, is noticed in every body that has a borrow.

### 11.11 Where an independent checker silently differs

The list that review should attack first. Each row becomes targeted generator work in `INQ.05`.

| Trap | Wrong direction | How it is caught |
|---|---|---|
| **Order of obligation processing** when several candidate impls exist. An early unification can choose a type that a later one would not. | Either | Compare the type of every expression with Igor's, not only the verdict |
| **Integer and never-type fallback,** edition-dependent | Different behaviour | Expression types; editions 2015 to 2024 in the generator |
| **Autoref and by-value probing order,** inherent before trait at each step | Different behaviour: another method is called | Compare the resolved callee and adjustments per call |
| **Precise closure captures.** Which fields are captured, by what mode, decides both drop order and borrow errors. | Either | Compare capture lists, and drop order at run time |
| **Temporary lifetimes** in tail expressions and `if let`, changed in edition 2024 | Different behaviour | Drop-order traces |
| **Opaque types and auto-trait leakage** | Too wide | Mutations that make a hidden type `!Send` |
| **Ambiguity in coherence.** Overlap checks must assume downstream crates may add impls. | Too wide, unsound | Two-crate generator |
| **Region constraints dropped as "irrelevant"** | Too wide, unsound | Custody mutation corpus (`CUS.04`) |
| **Variance** computed too permissively | Too wide, unsound | Compare variances for every type in the corpora |
| **Unsized coercion and vtable layout** with upcasting | Miscompile | Differential execution |
| **Lints at `deny`** | Too wide | §20.6 |

Comparing verdicts only is not enough. Most silent differences change *what the program does*, so V2 compares types, callees, adjustments and captures.

### 11.12 The life of a body

One task runs these steps, with no locks and one arena: parse (if not already done) → resolve paths and locals → collect expectations and infer → drain obligations → fall back → write types back → patterns and exhaustiveness → capture analysis → build Sinew → Custody → emit the verdict, the trace and, if reachable, the generic body.

A median body should pass through in 40 to 80 µs `[TARGET]`, short enough that locality is excellent and long enough that scheduling cost disappears. Where a closure's capture analysis must finish before the parent's borrow check, the order is as in `rustc`: parent inference, captures, closure bodies, parent borrow check.

**Snapshots.** Probing needs cheap undo. The union-find, the obligation list and the opaque-type table all share one undo log. A probe records its position and rolls back to it. ftlc uses `setjmp` with an undo log for this `[OBSERVED]`. We return `Result` instead.

### 11.13 Goals that need no solver

K6 (§26.3) recorded the goals of `rustc`'s own type checking and tried a prototype of this table on them, `crates/frc-igor/src/table.rs`. Every row below that K6 covers gave the same answer as `rustc` for each of 611,770 distinct goals `[OBSERVED]`.

| Answer without the solver | Precondition | Checked by |
|---|---|---|
| Exact match of a goal with a `where` clause | Asked first. A clause of the same trait that has bound lifetimes or something to normalize sends the goal to the solver. | K6, verify mode |
| Bound declared for an associated type, `type Item: Bound` | The type is that projection and stays one. A bound that an outer associated type states about an inner one goes to the solver. | K6, verify mode |
| `Sized`, `Copy`, `Clone`, `Send`, `Sync`, `Unpin` for integer, float, `bool` and `char` types | The type is known. `{integer}: Clone` stays undecided, as in `rustc`. | K6, verify mode |
| `Copy` and `Clone` for `&T` | none, for any `T`. `&mut T` is neither. | K6, verify mode |
| `Send` for `&T` | `T: Sync`, a separate goal. `&Cell<u8>` is **not** `Send`. | K6, verify mode, seeded defect |
| `str`, `[T]`, `dyn Trait` | **not** `Sized`, `Copy` or `Clone`. `Send` and `Sync` follow the element or the bounds. | K6, verify mode, seeded defect |
| `Sized` for structs, `Copy` and `Clone` for tuples, arrays and closures | The parts decide. An array of unknown length stays undecided. | K6, verify mode |
| Auto traits for structs, enums and closures | Impls for this head decide if there are any, otherwise all fields or captures. A goal that meets itself counts as "yes". | K6, verify mode |
| An impl whose header matches and whose conditions the table can answer | Exactly one impl applies, and every other one of this head and every blanket impl is refuted. A header with a projection inside goes to the solver unless its head already differs. | K6, verify mode |
| `T: Unsize<dyn Trait>` | Every bound of the `dyn` type holds for `T`, and `T: Sized` | K6, verify mode |
| "This trait has no impl for this type head" | bucket is empty, no blanket impl, sealed crate set | K6, bucket digest |
| Associated type of a type with one matching impl | As for the impl, then read from it | verify mode. K6 did not cover it. |
| "This type is well-formed" | One bit in the interned type, computed once. For generic types once per environment | verify mode. K6 only counted it. |
| "No method of this name exists anywhere in scope" | per-name filter over traits in scope and inherent impls | verify mode |
| Repeated goal without open types | shared cache, looked up by the ids of trait and types | trace union (§8.12) |

DEC-15 applies: a fast path answers yes with proof, answers "no candidate" only when the table is sealed, and otherwise passes the goal to the solver.

**A "no" needs more care than a "yes".** On nushell the first version of the table answered 7 of 611,074 distinct goals wrongly, and each was a wrong "no". Three rules were missing. All three have a regression test in `crates/frc-igor/tests/programs/goals.rs`:

- `where (A, B): Clone` holds even if nothing is known about `A`. So clauses come before the structure of a type.
- An impl for `Entry<fn(&<dyn Debug as Strict>::Object)>` matches a type that is written differently. So "not equal" refutes a header only if nothing inside has to be normalized.
- `type Component: TryFrom<u8, Error: Into<String>>` states a bound about the inner `Error`. So the search for bounds has to walk outwards through all enclosing projections.

**What the design does about cost.** The goals that the table answers are the cheap ones, so counting answers is not enough:

1. *Well-formedness belongs to the type.* It is half of all goals and 20 to 26% of the price of first evaluations. nushell asks 5.3 million times about 0.4 million types. The interner has free bits for the answer.
2. *A goal is a key of interned ids.* 50% of all goals repeat a closed goal of the same crate that the table does not answer. `rustc` pays about 460 ns for each cached answer, because it builds a canonical form first.
3. *Auto traits get a summary per type definition.* It lists the parameters whose arguments must be `Send`, computed once over the graph of types. `Send` for a closure cost `rustc` up to 164 ms on the busy host.
4. *Impls are indexed by the head of the first argument as well.* `Index`, `PartialEq`, `Shl` and `From` have hundreds of impls per type, and the second head leaves few of them.
5. *Projections come next.* They are only 4% of the goals, but 22 to 31% of the price of first evaluations. Most belong to `Index`, `FnOnce`, `IntoIterator`, `Iterator` and `Try`, where one impl applies and names the type.

### 11.14 What this section does not claim

We do not claim that porting inference is quick. It is the largest risk to the schedule (R-08), though not to correctness. 0.4 M lines per second is a target without evidence. It implies a front end about 7 to 10 times cheaper than `rustc`'s (§0.8). K6 shows how the trait goals can fit into it, and that they are the smaller part: 70 to 75% of `rustc`'s type checking is something else. K7 tested both parts together on real bodies and found a factor of 9, without captures and lints (§0.8).

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **CTX.01** (G2) Type tables and rustc's `Interner` interface | Types, constants, regions, predicates and generic arguments in the layered interner, with cached flag words that also say whether a type is well-formed, and an implementation of `rustc_type_ir::Interner` and the solver's delegate trait. | Every type and signature in Igor's export of corpus M round-trips through our tables unchanged. | None. Everything in Cortex needs it. |
| **CTX.02** (G2) Port of the shared trait solver | Snapshot of `rustc_next_trait_solver` at the pinned commit with origin and licence recorded, connected to our tables, with candidate assembly, opaque types, coherence mode and recursion limits. | For goals dumped from rustc on corpus M, the canonical response is equal: certainty, substitutions, outlives constraints and opaque types, not only yes or no. | Igor's verdict for crates whose goals differ. |
| **CTX.03** (G2) Impl index, fast answers, shared answer cache | Impl buckets by trait, head and head of the first argument with digests, blanket impls held apart, the answers of §11.13 including projections, a summary per type definition for auto traits, and a session cache keyed by interned ids whose entries carry their observations. Provisional answers inside cycles are never cached. | With `--verify-shortcuts`, every fast answer equals the solver's on all corpora. | The solver for everything. |
| **CTX.04** (G2) Signatures, generics, variances, inferred bounds | Lowering of written types, generics and where clauses, elided and late-bound lifetimes, associated types, defaults, variance computation and inferred outlives bounds, with a digest per item. | Every signature, predicate list and variance equals Igor's export on the corpora. | Igor's outline for crates with unsupported signatures. |
| **CTX.05** (G2) Coherence and well-formedness | Overlap check in the solver's coherence mode, orphan rule with `#[fundamental]`, negative impls, well-formedness of items and impls, comparison of impl items with trait items. | `tests/ui/coherence`, `tests/ui/wf` and `tests/ui/associated-types` agree on accept or reject. | Igor's verdict for the crate. |
| **CTX.06** (G2) Body inference: expressions, coercion, operators, fallback | Inference tables with one undo log, expectations, coercion sites and least upper bounds, casts, operators, calls, obligation queue, integer and never-type fallback by edition, and write-back. | The type and adjustments of every expression equal Igor's on corpus M, or the body is listed with the first difference. | R1 for crates that use a missing class. |
| **CTX.07** (G2) Pattern checking and exhaustiveness | Binding modes and match ergonomics by edition, and the exhaustiveness algorithm of `rustc_pattern_analysis`, which is already generic over its context. | Verdicts and reported witnesses equal rustc's on `tests/ui/pattern` and on all matches in the corpora. | Igor's verdict for the body's crate. |
| **CTX.08** (G3) Closures: kinds, signatures and precise captures | Deduction of closure signatures and kinds, capture analysis with edition rules, `move`, reborrows and packed fields, async closures. | Capture lists with paths and modes equal Igor's for every closure in the corpora. | R1 for crates with closures. In practice that is nearly every crate, so this task is on the path to G3. |
| **CTX.12** (G2) Method lookup and autoderef | Autoderef steps, inherent and trait candidates, by-value, autoref and pointer steps, unsizing of arrays, private and unstable candidates, edition rules, and per-name filters. | The resolved function and adjustments of every method call equal Igor's on the corpora. | R1 for the crate. |
| **CTX.14** (G3) Opaque types, coroutines and async | `impl Trait` in all positions, defining scopes, auto-trait leakage with dependencies between bodies, coroutine witnesses, `async fn` in traits. | Hidden types and `Send` verdicts equal Igor's on the async corpora. | R1 for crates with async. |
| **CTX.15** (G2) The body task: from tokens to verdict, trace and generic body | The task that runs all steps of §11.12 for one body or closure group, parks on seals, and emits verdict, trace and generic body. Largest bodies start first. Before the check, a body is looked up by its form without names, and a body that repeats an accepted one with equal facts takes over its verdict (§11.8). | 10,000 bodies checked in random order and at any worker count give identical verdicts, traces and bodies. | None. This is the core of the design. |
| **CTX.17** (G2) Privacy, stability and item-level passes | Privacy of types and fields, stability and feature gates, attribute placement, entry point, language items, `Copy` and `Drop` conflicts, `repr` rules, recursion through types. | `tests/ui/privacy`, `tests/ui/stability-attribute` and `tests/ui/feature-gates` agree on accept or reject. | Igor's verdict for the crate. |
| **CTX.18** (G2) Layout and argument conventions | Layout of all types with niches, field order, `repr` variants, SIMD types and coroutines, platform argument rules for both targets, and rustc's private rule for `--rust-abi=rustc`. | Size, alignment, field offsets, niches and register classes equal Igor's for every type in the corpora and std. | Layouts from Igor's export. |

---

## 12. Custody: Ownership and Borrowing

### 12.1 What it checks

Moves and initialization, borrow conflicts as the pinned `rustc` defines them (§12.3), region errors against declared bounds, drop-check, mutability, two-phase borrows, unsafety, and the restrictions on constants. Input is Sinew before drop elaboration, which has the same information as `rustc`'s MIR at that stage.

### 12.2 The rule for speed

Custody follows DEC-15: **fast paths may accept, and only the full algorithm may reject.**

Most bodies are easy. `rustc`'s own source notes that the number of borrows in a body is "usually very low (single digit in 90% of cases in our benchmark suite)" `[OBSERVED: rustc_borrowck/src/polonius/mod.rs]`. Four tiers run in order, and a body leaves at the first one that accepts it:

| Tier | Test | May |
|---|---|---|
| **0** | No loan outlives the statement that creates it | accept |
| **1** | Merge related regions into classes with one union-find pass, then ordinary liveness of locals | accept |
| **2** | NLL's scopes: directed subset relation, no locations | accept |
| **3** | Port of Polonius alpha, as in the pinned `rustc` | accept or reject |

§12.5 gives the algorithm and §12.7 the argument. Both start from region constraints, and §12.10 is about their cost, which is most of the cost of borrow checking in `rustc`. Moves, initialization, mutability and region errors are not loan conflicts and have their own checks (§12.6).

### 12.3 Following rustc

The pinned nightly uses **Polonius alpha** by default `[OBSERVED]`. It accepts more programs than NLL did. A checker that stops at NLL would reject valid nightly programs, and one that follows the published Polonius theory would differ from the implementation, whose source describes its kill handling as an approximation and carries a note to analyse potential unsoundness `[OBSERVED]`. So tier 3 is a port of the code, not of the paper (DEC-25). When the pin moves, the port follows. Tiers 0 to 2 stay valid as long as the new analysis accepts everything they accept, and `CUS.03` states that as a proof obligation for each pin.

### 12.4 Budget and evidence

Tiers 0 to 2 accept all 160,048 bodies that K8 compared in ripgrep, asupersync and their libraries `[OBSERVED]`. 69% have no loan at all or none that anything could conflict with. Classes are enough for another 20%, and 11% need directions. The plan had assumed 85% for the three tiers together. Coroutines are not among these bodies, and `CUS.01` counts them. The budget is 10 µs for a median body.

Wrong acceptance here is a memory-safety hole in every program built. So this subsystem has the strictest promotion rule in §22.4, including a corpus of rejecting programs made by mutation: take accepted bodies, delete a `clone`, reorder a use and a move, extend a borrow, and require that frc and `rustc` agree.

### 12.5 The tiers in detail

**Input:** a `CheckedBody` with places, loans, assignments, and outlives constraints `'a: 'b` with their cause, but no solution. Constraints that a closure passes to its parent are included.

**Tier 0.** While lowering, each borrow expression is marked if its result is used only within the same statement and the loan's region has **no outlives path to any region outside that statement**: not to a region in a local, not to a region of the signature, and not to `'static`. Looking at the result type is not enough. `thread::spawn(|| use_it(&x))` returns a type that does not mention the loan and still requires it to be `'static`. `x.len()`, `v.push(1)` and `&a == &b` are of this kind. If all loans are marked and no statement conflicts with itself, the body has no loan conflict. The two-phase rule for `v.push(v.len())` is handled here too, since it is decided within one statement.

**Tier 1.** Union the two regions of every outlives constraint. Each class then over-approximates every region value in it. A loan is *live at P* if some local whose type mentions a region of the loan's class is live at P, **or if the class contains a universal region**, `'static` included. Universal regions are live in the whole body. Liveness is the usual backward dataflow, over a bit vector of only those locals that carry regions, with drops counted as uses unless the type is known not to touch its borrows. For each access, test conflicting loans. One pass, no fixed point beyond liveness.

**Tier 2.** As NLL: propagate liveness along *directed* outlives constraints by strongly connected component, then cut each loan's scope where its region stops containing the point (`OutOfScopePrecomputer` in `rustc_borrowck/src/dataflow.rs`). Kills on overwritten places apply here.

**Tier 3.** The localized constraint graph of `rustc_borrowck/src/polonius/`: nodes are (region, point), edges come from typing constraints at a point and from liveness between points, with direction set by variance. Loans are traced through it on demand.

### 12.6 What the tiers do not decide

These are checked for every body, by direct ports, and any doubt sends the body to tier 3 or to Igor:

- moves out of borrowed or uninitialized places, and use after move (forward dataflow over move paths);
- assignment to immutable places, and `mut` requirements;
- **universal regions**: a function that returns `&'a T` from a `&'b T` without `'b: 'a` has no loan conflict at all and must still fail;
- type tests such as `T: 'a`, higher-ranked bounds and placeholder errors;
- member constraints of opaque types;
- closure requirements passed up to the parent body;
- drop-check with `#[may_dangle]`;
- the unsafety checker, and the rules for `const` bodies.

Universal regions have a cheap acceptance that reuses tier 1's classes. Count `'static`, every region parameter, every anonymous region of the signature and every placeholder as universal. **If no class contains two universal regions, no undeclared relation between them can be required,** and the check passes. Otherwise the full check runs. Judging by the shape of the signature would be unsound: `fn f<'a, 'b, 'c: 'a>(v: &Cell<&'b T>, y: &'c T) { v.set(y) }` stores through a call, and `fn g<'a>(x: &'a T) { needs_static(x) }` stores nothing. Both are seeded defects in `CUS.04`. Type tests are checked separately.

### 12.7 Why the tiers are sound

Let `Live_k(P)` be the set of loans tier *k* considers live at point *P*. A body has a loan conflict under tier *k* if some access at *P* conflicts with a loan in `Live_k(P)`. If

> `Live_3(P) ⊆ Live_2(P) ⊆ Live_1(P)` for every *P*,

then no conflict in a lower tier implies no conflict in tier 3, and accepting early is sound.

- **Tier 0** accepts only loans that end with their statement. Its condition on outlives paths makes that true in every other tier as well.
- **2 ⊆ 1.** Union-find closes the outlives relation symmetrically. Any directed path is contained in a class, so a region's value in tier 2 is contained in its class value in tier 1. A class with a universal region is live everywhere in tier 1, which covers every point that a universal region contributes in tier 2. Tier 1 ignores kills, which can only add loans.
- **3 ⊆ 2.** Take a path in the localized graph from the loan's region at its origin to a live region *R* at *P*. Edges between regions come from the same outlives constraints that NLL uses. Edges between points stay on one region. Erasing the points therefore gives a path from the loan's region to *R* in NLL's relation. *R* is live at *P*, so NLL places *P* in the loan's region. The same erasure applies at every point along the control-flow path, so the loan has not left NLL's scope at *P*.

The second step depends on the pinned code creating no edge without an NLL counterpart, and on both analyses using the same kills. Both are properties of source code, not of the theory. `CUS.03` checks them by reading, by an assertion that runs all tiers and compares the live sets on the corpora, and finally in Lean for a core calculus.

### 12.8 Failure modes

| Failure | Response |
|---|---|
| Tier 1 accepts under 60% of bodies | R-07: drop tier 1 and start at tier 2 |
| Live sets violate the inclusion on any body | The class returns to shadowed, the body goes into the regression set, and early acceptance is off until explained |
| Tier 3 rejects and Igor accepts | Igor's verdict stands. V2 difference. |
| Tier 3 accepts and Igor rejects | Wrong acceptance: §22.9 |

### 12.9 What this section does not claim

The argument in §12.7 is a sketch until `CUS.03` is done. It covers loan conflicts only. It says nothing about whether Polonius alpha itself is sound: we follow `rustc`, including where it is wrong (§22.7).

### 12.10 Where rustc's time goes, and constraints without types

The tiers of §12.5 make the second half of borrow checking cheaper: whether a loan is still alive when something touches the place. The first half finds out which region must outlive which, and that is where the time goes `[OBSERVED, busy host]`. These are samples of the pinned `rustc` in `cargo check`, three runs each:

| Share of `mir_borrowck` | `regex-automata` | `serde_core` |
|---|---|---|
| Collecting the region constraints | 72% | 77% |
| Solving them, loans in scope, moves, conflicts | 19% | 15% |
| MIR that is built only because borrow checking asks for it | 8% | 6% |

`mir_borrowck` is 23 and 27% of all samples. Tiers that cost nothing would therefore save less than a fifth of it.

To collect the constraints, `rustc` checks the types of the MIR a second time. It first gives every region in every type of the body a new variable. So each of these types is new and has to be interned, and each goal runs through a query with its own copy of the types.

**The design,** which K8 has tested:

- **A type in a body is an erased type and a run of slots.** Cortex already knows the erased type. The slots are consecutive small numbers, one for each place in the type where a region stands. No type with a region is ever interned.
- **A plan says what an operation demands.** What a call, a field access or a constant demands from regions depends on its erased types and on nothing else, because trait selection ignores regions, in `rustc` as well. So it is worked out once per erased type, as a list of pairs of slots. Using it in a body means adding an offset to each number.
- **Tier 1 needs no list of constraints.** Using a plan merges classes of slots. Only bodies that tier 1 does not accept need the directions, and they come from the same plan.
- **A closure passes the merges among its captured regions to its parent,** which applies them like a plan.

**What K8 (`CUS.08`) found** `[OBSERVED, busy host]`. The design gives the right answers: in 143,675 functions each loan ends at the points where `rustc`'s ends. It is 5.7 to 6.6 times cheaper than `rustc`, which is less than K8 asked for (§26.3). Three things came out differently than planned:

- **Plans are read off the structure of the types.** The first version asked `rustc`'s solver what each operation demands. The declarations are enough for nearly everything: which bound or `impl` fits, and what it requires. The solver is left for the rare cases, and a comparison of both found no difference. Type checking has already chosen that bound or `impl`. So in frc the trace of the body (§11.12) hands the choice over, and Custody does not look for it again.
- **Tier 3 runs per loan, and not per body.** Nothing that tier 2 accepts has to be looked at again. In the two projects no loan got that far.
- **The checker is no longer the largest part.** It takes 30% of the time. The rest is reading signatures and making plans, once per crate. Two crates seldom need the same plan, so sharing plans between crates would save only 4 to 6%.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **CUS.01** (G1) Acceptance tiers 0 to 2, measured on Igor's MIR | Tiers 0, 1 and 2 of §12.5 over imported bodies and region constraints, with a report of the share accepted per tier and the time per body. | No body that rustc rejects for a loan conflict is accepted, over `tests/ui/borrowck`, `tests/ui/nll` and the mutation corpus. | Start at tier 2. |
| **CUS.02** (G2) Tier 3: port of Polonius alpha | Port of `rustc_borrowck/src/polonius` with localized constraints, liveness by variance, kills, loans in scope and access conflicts, over our bodies. | Conflicts (place, loan, point) equal rustc's on every body of the corpora and the `nll` and `borrowck` suites. | Igor's verdict for bodies that tier 2 does not accept. |
| **CUS.03** (G3) Proof that the tiers are sound | Written proof with every assumption about the pinned code named, a check of each assumption by reading and by assertion, then a Lean proof for a core calculus without `sorry`. | Each assumption links to the source line that establishes it, and a pin move reopens those whose lines changed. | The written proof and the assertion. |
| **CUS.04** (G2) Corpus of programs that must be rejected | Mutations of accepted bodies (remove a `clone`, move before use, extend a borrow, drop a bound, shorten a lifetime, make a type invariant), classified by rustc, plus generated programs. | At least 100,000 rejecting programs across all Custody classes, with rustc's verdict and error code stored. | The `tests/ui` rejecting set only. In that case no Custody class can be promoted. |
| **CUS.05** (G2) Moves, initialization, mutability | Move paths, forward dataflow for maybe-initialized and maybe-moved places, assignment and `mut` rules, partial moves, moves out of borrows and arrays, drop flags for elaboration. | Errors equal rustc's by code and place on `tests/ui/moves` and `tests/ui/borrowck`. | Igor's verdict. |
| **CUS.06** (G2) Universal regions, type tests, closure requirements | Region errors for universal and placeholder regions, implied bounds, `T: 'a` tests, member constraints of opaque types, requirements passed from closures to parents, and the cheap acceptance of §12.6. | Verdicts equal rustc's on `tests/ui/regions`, `tests/ui/lifetimes`, `tests/ui/higher-ranked` and `tests/ui/implied-bounds`. | Igor's verdict. |
| **CUS.07** (G2) Unsafety checker and rules for const bodies | Operations that need `unsafe`, `unsafe_op_in_unsafe_fn` by edition, unsafe fields and attributes, target-feature calls, and the operations allowed in `const` bodies. | `tests/ui/unsafe` and `tests/ui/consts/const-eval` agree on accept or reject. | Igor's verdict. |
| **CUS.08** (G0) Spike K8: borrow-check real bodies with slots and plans | A success-only borrow checker over `rustc`'s MIR for the bodies of `regex-automata`, `serde_core` and an async crate with their libraries: slots and plans (§12.10), tiers 1 and 2, moves and mutability. Igor supplies bodies and plans. | CPU time per body is compared with `rustc`'s `mir_borrowck` for the same bodies, with empty and with full caches. | `rustc`'s cost for this part goes into the budget, and the cold targets come down. |

---

## 13. Constant Evaluation

Constants run in an interpreter over Sinew with `rustc`'s memory model for this purpose: allocations with provenance, initialization masks, alignment and validity checks, and the same undefined-behaviour errors. Behaviour is ported from `rustc_const_eval`.

- Evaluation is on demand and memoized by instance.
- Constants needed in types go to the chain queue. All others are bulk.
- Step limits match `rustc`'s lint behaviour.
- **It is also our differential oracle.** The same interpreter runs whole Sinew functions in tests and is compared with both code generators (§22.5). That gives it a second user from G1, before the front end exists.
- Results that contain pointers are stored as allocation graphs with relocations by `StableId`, so they can be shared between crates and kept in the Morgue.
- Promotion of `&CONST_EXPR` to a static follows `rustc`'s rules exactly (`rustc_mir_transform/src/promote_consts.rs`), because it decides which borrows are `'static`.
- Long evaluations, such as large lookup tables, may use a Reflex-compiled version only if it reports the same errors. Deferred until a corpus program needs it.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **CEV.01** (G1) Sinew interpreter | Interpreter for every Sinew operation with allocations, provenance, initialization masks, alignment and validity checks, unwinding, and step limits. | Every operation has a test for its normal result and for each way it can fail. | None. Oracles depend on it. |
| **CEV.02** (G2) Constants, statics and promotion with rustc's rules | Evaluation of constants, statics, const generics and inline constants, interning of results, promotion rules, `const fn` checks, memoization by instance, storage by `StableId`. | Bytes, relocations, padding state and mutability of every constant in the corpora equal Igor's. | Values from Igor's export. |

---

## 14. Igor: The rustc Bridge

### 14.1 What it is

A separate executable built against the pinned nightly with `rustc-dev`. It drives `rustc` through `rustc_driver` and exports each stage in frc's own formats: tokens, expanded items, resolutions, signatures, the type of every expression, adjustments, MIR before and after borrow checking, layouts, constants, reachable instances and the verdict.

### 14.2 Three jobs

1. **Fallback.** At R1, Igor's export replaces the front end for one crate. The exported MIR is translated to Sinew and compiled like any other. This is what makes `frc` complete at G1.
2. **Oracle.** Each stage of our front end is compared with the export of the same stage. A difference is located at the first stage where it appears, down to the expression.
3. **Verdict.** At R2, `rustc` must accept the crate before frc exits 0, and its bodies are the ones that ship (§5.4). A verdict is stored, so each crate content is judged once.

### 14.3 Why it stays out of process

It loads LLVM and `rustc`'s global state, and it is unsafe code we do not control. It also has a different release cycle. Its output is validated on import like any untrusted file.

### 14.4 The standard library needs it first

`library/` uses many unstable features, and some of them no other crate uses. During G1 and G2 the standard-library Specimen is built from Igor's export. Our own front end takes over class by class. Compiling `core`, `alloc` and `std` at R3 is a criterion of G3.

### 14.5 Costs

R1 runs at `rustc` front-end speed plus export. The export must add under 15% to `rustc`'s time `[TARGET]`. `rustc` runs of different crates are scheduled by Spark across the graph.

### 14.6 Failure modes

| Failure | Response |
|---|---|
| Internal compiler error in `rustc` | Reported as such. The build falls to R0, which would presumably fail in the same way, and shows `rustc`'s own message. |
| Export does not validate | Internal error. Never guess. |
| Pin mismatch between `frc` and `frc-igor` | Refuse to start. Name both versions. |

### 14.7 What the bridge can and cannot buy

At R1 the `rustc` front end still runs, crate by crate. If the front end is a share *f* of `cargo`'s CPU work, then even a back end that costs nothing cannot cut the work by more than 1/*f*. A share of 30% allows 3.3×, a share of 60% allows 1.7×. The chain through `rustc`'s own outlines also stays. K1 measured *f*, with metadata and the passes on generic MIR included: 21% for ripgrep, 25% for just and 43% for eza in release, 43% for ripgrep and 50% for nushell in dev `[OBSERVED, busy host]`. So R1 can save at most a factor of 2 in dev and of 2 to 5 in release.

**What it saves today** is far less, because much of what `rustc` does around code generation stays `[OBSERVED, busy host]`. These are whole dev builds from nothing on x86-64 Linux, seconds on the clock and CPU seconds, the better of two rounds:

| | `cargo check` | LLVM | Cranelift | Reflex (`RFX.05`) | Reflex and `frc-ld` |
|---|---|---|---|---|---|
| ripgrep | 4.3 / 18.3 | 7.7 / 34.3 | 6.8 / 27.5 | 7.3 / 26.1 | 7.0 / 25.4 |
| just | 9.4 / 52.0 | 14.6 / 76.3 | 13.2 / 67.9 | 12.8 / 63.9 | 12.8 / 64.3 |
| eza | 16.3 / 81.1 | 20.6 / 95.3 | 19.6 / 89.2 | 19.6 / 87.2 | 20.0 / 89.4 |

So Reflex saves 9 to 24% of the CPU time and 5 to 12% of the time on the clock, about as much as Cranelift. It removes about half of what a build costs beyond `check`. In ripgrep the other half is `rustc` looking for instances (2.1 s more than in `check`) and writing metadata with MIR in it (2.1 s more), next to 3.2 s for Igor's export and Reflex together, 93 µs per function. A better code generator can only touch the last part. A user gains little from R1, then, and what a front end of our own has to replace is more than the checks.

**R1 is a correctness and coverage milestone, not a speed milestone.** Its value is that the back end, linker and runtime face every real crate from the start. Any text that announces G1 must say so.

### 14.8 The export

- **Generic, not instantiated.** Igor exports each body once, polymorphic, in the phase after borrow checking and before drop elaboration, plus the body that `rustc` generates code from. Instantiation is our job, or we would inherit `rustc`'s duplicates. A body refers to its types, constants and callees through numbered slots, and each instance lists what fills them.
- **Bodies alone are not enough.** Turning `T::method` into a function needs trait selection, which frc does not have at G1. So the export also holds what `rustc`'s collector resolved for each crate: the callee of every call per instance, vtables, shims, drop glue, constant allocations with provenance, symbol names and argument conventions.
- **The oracle stays independent.** `rustc`'s runs use macros and build scripts that `rustc` compiled. If they consumed tokens or files produced by frc's own code, both sides could agree on the same mistake.
- **One interface.** The bridge uses `rustc_middle` directly, and its matches name every case. When a pin move adds a construct, the bridge no longer compiles, and the error says where. The first plan was to use `rustc_public` where it suffices. It was dropped, because at the pin it stops the program with `unimplemented!` on async closures, unsafe binders and view types, and reduces projections in debug information to text.
- **Cost.** The export adds 4.5% to 5.0% to the instructions `rustc` executes for a dev build of ripgrep, fd or hyperfine, and at most 11% for a single crate `[OBSERVED]`. Cycles on a busy host say 5% to 11%, which is indicative only.
- **Format.** The same section layout as Morgue objects, with relative offsets, so an import is a mapping plus validation. The validator checks index ranges, dominance, types of operands and that every referenced item exists. It treats the file as untrusted.
- **One rustc run per crate,** with `-Zno-codegen` where possible, `metadata` output for dependents, and Cargo's own flags. Results are stored under the crate's content key, so an unchanged dependency is exported once per machine and pin.

### 14.9 What this section does not claim

`rustc_middle` and `rustc_driver` are not stable interfaces. A pin move can break the bridge, and the cost of repair is unknown until the first move (`GOV.05`).

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **IGR.01** (G0) Igor: export expanded items, generic MIR, layouts, instances | `frc-igor`, a driver built against the pinned `rustc` with `rustc-dev`. Exports items, polymorphic MIR after borrow checking, layouts, the verdict, and what rustc's collector resolved: instances, callee per call, vtables, shims, drop glue, constant allocations, symbol names and argument conventions. Section format of §14.8. | ripgrep and its dependencies export completely. Every body `rustc` built is present, by count and by name. | Textual MIR for the spikes only. |
| **IGR.02** (G2) Igor: export every stage for comparison | Tokens, resolutions per path, signatures, variances, expression types, adjustments, resolved callees, closure captures, drop order, promoted constants, live loans per point, lints. | Negative: for each stage, a deliberately altered frc result is reported at the exact expression or item. | Compare verdicts, MIR and layouts only. |
| **IGR.03** (G1) MIR to Sinew import with validation | Translation of all MIR statements, terminators, constants and shims to Sinew, and a list of constructs not yet covered. | Every body in corpus M either imports and passes the Sinew verifier, or is on the list of missing constructs by name. | None. G1 needs it. |
| **IGR.04** (G1) Standard-library image from Igor's export | Specimens of `core`, `alloc`, `std`, `test` and `proc_macro` for both targets, with outlines, generic bodies, layouts and common instances, plus a manifest of digests. | The `alloc` test-suite subset runs from the image in the interpreter, without `rustc` running. | Import bodies on demand from Igor's export files. |
| **IGR.05** (G1) Export format: specification and hostile-input validator | Written specification, validator for ranges, dominance, operand types and references, and a fuzzer. | Fuzzing for 24 CPU-hours finds no panic and no accepted malformed body among mutations of valid files. | None needed. |

---

# Part IV — Back End

## 15. Sinew: IR and Monomorphization

### 15.1 One IR, three states

| State | Contains | Produced by | Used by |
|---|---|---|---|
| **Checked** | Places, borrows, regions as constraints, types with parameters, drops as written | Cortex, or Igor's MIR | Custody |
| **Generic** | SSA, drops elaborated, still with type parameters, optimized in generic form | Lowering | Instantiation, constant evaluation, the Morgue |
| **Concrete** | SSA, sizes and offsets known | Instantiation | Reflex, Brawn |

Generic and Concrete have the same instruction encoding (§15.2). Checked is the `Body` of `frc-custody`, whose blocks and actions agree with `rustc`'s for 731,446 bodies (K10, §26.3). Nobody has measured a gain from giving it the encoding of the other two. Lowering has to elaborate drops and to build SSA, so nothing could stay in place. `SNW.02` measures that step. If it costs more than building the Checked body, this is looked at again. Constants that types mention are lowered before they are computed, as in `rustc`.

### 15.2 Encoding

An instruction is 32 bytes: 2 bytes opcode, 2 bytes flags, 4 bytes type handle, 4 bytes block, 4 bytes source location, and 16 bytes for operands or an immediate. Calls and other instructions with more than four operands use a side array. Values are instruction indices. Blocks are index ranges. This is half the size of ftlc's 64-byte instruction `[OBSERVED]`, which holds pointers where we hold 32-bit indices.

Rust facts are explicit, because recovering them is expensive: `noalias` and `readonly` on parameters, valid ranges and niches, `nonnull`, no-overflow, checked against unchecked arithmetic, bounds checks as one instruction rather than a compare and a branch, and unwinding edges on calls.

### 15.3 Generic optimization

Before any instantiation, generic bodies go through inlining of trivial callees, copy and constant propagation, removal of reference round trips, simplification of `match` on known variants, and dead-code removal. A call to a trait method stays symbolic unless the impl is already determined.

For the standard library this happens when the Specimen is built. `for x in v.iter()` instantiates a body in which `into_iter`, `next`, `as_ref`, `offset` and their wrappers are already one short loop. LLVM repeats that reduction for each instance. This is bet B4 and probably the largest saving in release builds.

Generic optimization may only use facts that hold for every instantiation. Each rule states them.

### 15.4 Equal bodies are compiled once

`Vec<u32>::push` and `Vec<i32>::push` compile to the same machine code, as do `Option<&A>::map` variants for many types. `Vec<f32>::push` does not, because its argument arrives in a floating-point register.

frc finds such cases by comparing what the code generator would get. In Concrete state a type is reduced to what the code depends on:

- size, alignment, register class, valid range and offsets: `Option<T>` has a niche for `NonZeroU32` and none for `u32`;
- the alias facts, which follow from needs-drop, `Freeze`, `Unpin` and `UnsafeUnpin`;
- the values of constants, `type_id` and type name included.

Local names become ordinals, and each callee, vtable and constant is replaced by its class. Bodies that are then equal form one class and are compiled once, whether or not they come from the same generic function. A hash proposes the match and a full comparison decides. That hash is also the key under which the Morgue stores function code (§8.2), so it has to be computed anyway.

**Calls are compared by the class of the callee, not by its name.** `f::<u32>` calls `g::<u32>`, and `f::<i32>` calls `g::<i32>`. The two `f` can be merged only if the two `g` are already known to be the same code. Two calls further down, `TypeId::of::<T>()` may tell them apart. So classes are built from the leaves upwards, and an instance is compared only after its callees have their class. Members of a call cycle are not merged. K2 shows that this loses little (§26.3).

**Merging code never skips an error.** Constants and assertions that `rustc` evaluates for the second instance are evaluated for it as well (§15.5).

The rule is sound because the code generator sees nothing except the body that was compared. Rust does not promise distinct addresses for distinct functions, so merging is allowed. Debug information for a merged instance names the first instance unless full debug names are requested (`OQ-08`).

**What this replaced.** An earlier version of the plan recorded every question that lowering asks about a type parameter. A second instance with equal answers would then have reused the first result without being lowered at all. K2 bounded what that can save (§26.3): 5 to 16% of the code in release builds and 10 to 17% in dev builds. R-04 wanted it dropped under 10%, and three of ten builds are above that by more than a point. Comparing finished bodies finds every one of these cases, and equal bodies of *different* generic functions as well, with far less machinery. It gives up one thing, the time to lower the second instance. `SNW.05` measures that time. If it is large, recording answers can be added in front.

`rustc` tried to predict such cases by static analysis (polymorphization). That never became the default and was later removed `[REPORTED]`.

### 15.5 Discovering instances

There is no separate collector. Discovery uses the `OpenSet` of §6.10. Lowering an instance finds its callees. Each new (function, arguments) pair is inserted into a sharded set, and the winner enqueues it. Vtables, drop glue, statics and promoted constants are found in the same way. When no instance is pending, S3 closes. A deterministic walk from the roots then fixes the order.

`rustc` can report errors at this stage: recursion limits, too-generic constants, `const { assert!(..) }` in instances. The same errors must appear, and which instances are considered *mentioned* or *used* follows `rustc`'s collector, because it determines which post-monomorphization errors a user sees (`FRC-INV-12`).

**Three sets that must not be confused.**

| Set | Contains | Decides |
|---|---|---|
| **Checked** | every body in the graph | exit 0 (C3) |
| **Required** | every instance `rustc`'s collector would visit: starting in *each crate* from its exported non-generic functions, following calls, and also functions that are only *mentioned* in code the optimizer may later remove | errors that appear only after instantiation |
| **Emitted** | what the finished program can reach | the output |

frc emits only the third set. It must still evaluate the constants of the second. A public function in a dependency that nobody calls may instantiate a generic with a failing `const { assert!(..) }`, and `cargo build` rejects that. For instances that are required and not emitted, frc evaluates constants and discovers callees, and generates no code. `cargo check` does not perform this step, so `frc check` does not either.

### 15.6 Drop elaboration and unwinding

Drops become conditional or static according to Custody's initialization facts. Each call that may unwind has an edge to a cleanup block. A bottom-up summary of functions that cannot unwind removes most of those edges in release builds.

### 15.7 What an operation can be

About 120 operations, in families. The list is closed. Adding one means adding it to the interpreter, both generators, the verifier and the text form in the same change.

| Family | Operations | Rust-specific points |
|---|---|---|
| Integer | add, sub, mul, div, rem, shifts, bit counts, widening multiply, up to 128 bits | Separate forms for wrapping, checked (value plus overflow bit) and unchecked. Release arithmetic wraps, so no operation may assume "no signed overflow" unless the source said `unchecked_`. |
| Float | arithmetic, compare, `minimum`/`maximum` forms, saturating conversion | `as` saturates. On AArch64 that is the native instruction. |
| Memory | load, store, copy, set, atomics with ordering, volatile | Alias scope, alignment, valid range and "may be uninitialized" on each |
| Address | local, static, function, thread-local, `offset` with and without provenance rules | Function addresses are real. |
| Aggregate | build, extract, insert, discriminant get and set | Enum layout stays symbolic until the Concrete state |
| Check | bounds check, overflow check, null and alignment checks of debug builds | One instruction with a cold exit, so it can be hoisted, merged and removed as a unit |
| Control | jump, branch, switch, return, unreachable, tail call | |
| Call | direct, indirect, virtual, foreign, `asm!` | Optional unwind edge as a side exit of the call, not the end of a block. Otherwise blocks multiply. |
| Vector | lane-wise operations, shuffles, reductions, target intrinsics by table index | One operation whose immediate selects the encoding |
| Lifetime | storage live and dead, borrow, retag marker | Used by Custody and alias scopes, erased before emission |

### 15.8 Intrinsics and language items

The standard library reaches the compiler through intrinsics and `#[lang]` items. `library/core/src/intrinsics/mod.rs` alone declares 146 public intrinsic functions at the pinned commit, by a plain text count `[OBSERVED]`, and SIMD and platform intrinsics come on top. Many have a fallback body in Rust, which we compile until a direct lowering exists. The rest must be implemented in the interpreter and both generators. `SNW.06` keeps a generated table with one row per intrinsic and its status in each. If emitted code needs an intrinsic without a lowering, the build goes to R0, and the summary names the intrinsic and the crate.

### 15.9 A second way to share: one body for many layouts

Merging equal bodies still leaves separate copies of `RawVec::grow_amortized` for element sizes 1, 2, 4, 8, 16 and 24. Such a function spends its time in the allocator or in `memcpy`, and nobody would notice an extra argument. For generic functions that are cold, or in the dev profile, Sinew can emit *one* body that takes a small static descriptor with size, alignment and drop function. Swift compiles unspecialized generics in this way. A value of type `T` travels in different registers depending on `T`, so the shared body takes such values by address, and callers go through a small adapter.

The choice is made per generic function from its body, never per call, so it does not depend on the program. It applies when all uses of the type parameter are size, alignment, drop, move and pointer arithmetic.

**K2 leaves this undecided.** The limit was fixed in advance: under 15% of instance work on corpus L, the idea is dropped. K2 gives an upper bound by counting all instances of one generic function as one body if they call the same generic functions and differ only in sizes, constants and drop code. On top of §15.4, that is 11.8% of nushell's code in a release build and 12.4% in a dev build, but 17.4% of asupersync's. The adapters reduce the real saving. So `SNW.07` stays, comes after §15.4, and measures again. Kill: under 15% less instance work on corpus L, or more than 1% run-time loss on lane P8.

### 15.10 What this section does not claim

K2 weighs code by the number of IR instructions, and that is not time. In the seven crates where we measured both, LLVM saved a little over half of what the count promised (§26.3). How much the passes on generic bodies save (`SNW.04`) is not known at all, and it is the larger part of bet B4.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **SNW.01** (G1) IR definition, builder, verifier, text form | 32-byte instructions with 32-bit indices, the operation families of §15.7, three states, side-exit unwind edges, alias scopes, builder, verifier, printer and parser. | Print and parse round-trip for every construct. | None. |
| **SNW.02** (G2) Lowering from checked bodies, drop elaboration | Places, matches to decision trees, temporaries by edition, two-phase borrows, overflow and bounds checks, drop scopes and flags, cleanup paths, coroutine transform. | Drop and storage events per control-flow path equal those of Igor's MIR on the corpora. | Import MIR through Igor. |
| **SNW.03** (G1) Parallel instance discovery | Sharded set of instances on `OpenSet`, discovery of callees, vtables, drop glue, statics and constants, a deterministic order from the roots, S3. | The set equals rustc's collector for programs without generics-dependent `const` conditions, compared by name. | The instance list from Igor. |
| **SNW.04** (G2) Optimization of generic bodies | Passes that hold for all type arguments: inlining of small generic callees, copy and reference elimination, constant folding, removal of unreachable cleanup when it does not depend on types. | Instantiated bodies are at least 30% smaller by instruction count than without the passes on corpus M, or the bet is recorded as failed. | Per-instance clean-up only. |
| **SNW.05** (G3) Equal bodies are compiled once | Reduction of types to what code depends on, a canonical form and hash of lowered bodies, classes built from the leaves upwards, one compilation per class, names and debug information for merged code. | In verify mode, every merged instance is compiled anyway and compared byte for byte, relocations included. | Exact duplicates only. |
| **SNW.06** (G1) Intrinsics and language items | A table generated from the pinned `library/core`, with one row per intrinsic and language item and its state in the interpreter, Reflex and Brawn. Lowerings for all that std and the corpora use. | An intrinsic without a row fails the check. The table is regenerated at each pin move. | The fallback body where std has one, else R0. |
| **SNW.07** (G3) One body for many layouts | Descriptor with size, alignment and drop function, a per-function decision from its body, adapters for by-value arguments. | The decision depends only on the generic body, so it is the same in every program. | One copy per type. |
| **SNW.08** (G2) Required instances and errors after instantiation | Roots per crate as in rustc's collector, mentioned items, evaluation of required constants for instances that are not emitted, size and recursion limits. | Negative: an uncalled public dependency function that instantiates a failing `const { assert!(..) }` fails `frc build` and passes `frc check`, as with Cargo. | Igor's verdict from a full `rustc` build. |

---

## 16. Reflex: The Dev Code Generator

### 16.1 Goal

Emit reasonable code at the greatest possible rate: at least 10× the throughput of LLVM `-O0` through `rustc`, with run time no worse than `-O0` `[TARGET]`. TPDE reports 8 to 24 times with run time within about 9% `[REPORTED]`, so this is known to be possible.

### 16.2 Design

Two passes over each function:

1. **Analysis.** One walk that computes loop depth, block order, and for each value the last use and use count. Uses the block order of the IR, which lowering already emits in a good order.
2. **Emission.** One walk in block order. Each instruction asks for its operands in registers, picks an encoding and appends bytes. Values live in registers until pressure or a block boundary forces a spill. Phi moves are resolved at edges. Values live across a loop get fixed registers when few enough.

Common patterns are fused in the walk: address computations, compare and branch, load and operate, bounds check and access. Encoders are tables generated at build time from a description checked by an independent disassembler (§22.5).

Because generic bodies arrive pre-optimized (§15.3), dev code is better than its generator suggests. Iterators and `Option` methods are already inlined where inlining does not disturb debugging.

### 16.3 Debugging quality

The dev profile promises a usable debugger: every local visible, stepping by line, panics with correct locations. User-crate functions therefore keep each named local in a stack slot by default. Standard-library and dependency functions do not. `[profile.dev] opt-level = 1` selects register locals everywhere.

### 16.4 As a library

Reflex accepts Sinew built by anyone and can place code in executable memory through `frc-unsafe-exec`. Marionette uses this to load macros, and `frc run` to start programs without writing a file. franken_engine and franken_lean can depend on the crate.

### 16.5 Failure modes

An unsupported instruction in a function sends that function to Brawn's emitter. If both lack it, the build goes to R0, and the summary names the instruction.

### 16.6 Registers in one pass

- Values are numbered in emission order. The analysis walk records, per value, the last use and whether it is live across a call or a loop back edge.
- Each block starts from a register state fixed by its first predecessor. Other predecessors emit moves to match it. A loop header fixes its state on entry, and the back edge restores it.
- At a call that may unwind, only callee-saved registers and stack slots survive into the cleanup block. Values needed there are spilled before the first such call and never again.
- Spills go to a slot that belongs to the value for its whole life, so a value is stored at most once.

### 16.7 AArch64 is not a port

ftlc's AArch64 back end is much weaker than its x86-64 one: 7 fold kinds against 27, no integer NEON, no reuse of overflow flags, no loop alignment `[OBSERVED]`. We cannot inherit from it, and the workstation is an Apple machine. The minimum for G1 on both targets:

| Need | x86-64 | AArch64 |
|---|---|---|
| Overflow check, signed | `add` or `sub`, then `jo` | `adds` or `subs`, then `b.vs` |
| Overflow check, unsigned | `add` or `sub`, then `jc` | `adds` then `b.cs`; `subs` then `b.cc`, because the carry flag means "no borrow" |
| Bounds check | `cmp` then `jae` to a cold block | `cmp` then `b.hs` to a cold block |
| Address folding | base, index, scale, displacement | base with scaled register or immediate, pre- and post-index |
| Saves | `push` and `pop`, or moves | `stp` and `ldp` pairs |
| Far branches | none needed | veneers beyond ±128 MiB for calls, ±1 MiB for conditional branches |
| Constants | any 64-bit immediate | `movz`/`movk`, or a literal pool |
| Platform rules (macOS) | | `x18` reserved, small stack arguments packed, variadic arguments on the stack |

### 16.8 The budget, checked

60 µs per instance at an assumed average of 120 instructions is 0.5 µs per instruction, about 2,000 cycles at 4 GHz. That leaves much room, because the figure includes lowering from the generic body, unwind rows, line rows and relocations. TPDE's published ratio against LLVM `-O0` `[REPORTED]` suggests the emission walk itself can be several times cheaper. If K5 shows 20 µs, the model in §0.5 is corrected downwards, not left as slack.

K5 shows 53 µs with process start, input and output, and 5.3 µs for the emission itself (§26.3) `[OBSERVED, busy host]`. The average function is smaller than assumed: 233 bytes of machine code, some 55 instructions. The model keeps its 60 µs until Reflex also writes unwind rows and line rows. That is when it can be corrected.

### 16.9 What this section does not claim

Reflex does not compete with Brawn on run time. The target is `-O0`, and the gain over it that comes from pre-optimized generics is a hope until lane P8's dev variant measures it.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **ISA.01** (G0) Encoder tables for x86-64 and AArch64, checked by a disassembler | A frc-isa crate with one text description per target, read by a build step that generates the encoders. Each row gives operand kinds, required CPU features, flags read and written, and fixed registers. An independent check decodes the output with llvm-objdump from the pinned toolchain's llvm-tools component, used in tests only. | Every row is encoded with all register classes, boundary immediates and addressing forms, and decodes to the same instruction and operands. | Generate the rows from a published machine-readable instruction description, with its licence recorded in the provenance registry. |
| **RFX.02** (G1) Reflex: shared one-pass core and the x86-64 target | The analysis and emission walks, register state fixed per block, fusion of compare and branch, addresses and checks, and all Sinew operations for x86-64: calls, foreign ABI, cleanup edges, atomics, 128-bit integers, thread-locals, and saturating float conversions. User-crate locals stay in stack slots for the debugger, as section 16.3 requires. | Every Sinew operation has an executed test on x86-64, shown by the coverage report of INQ.11. | Send a function with an unsupported operation to Brawn's emitter, and the build to R0 if both lack it. |
| **RFX.03** (G2) Load code into the running process through frc-unsafe-exec | A small boundary crate that places code and data in memory that is never writable and executable at once, applies relocations, flushes the instruction cache, registers unwind tables, and frees everything when its owner ends. It runs inside the macro host, not in the compiler process. | A panic inside loaded code unwinds to its caller on both systems. | Write a shared library and load it with the system loader. |
| **RFX.04** (G1) Reflex: the AArch64 target for Linux and macOS | AArch64 lowering for all Sinew operations: paired saves, scaled and pre- or post-indexed addresses, flag-setting arithmetic, literal pools, branch veneers, and atomics with and without LSE. The macOS rules are included: x18 reserved, packed small stack arguments, variadic arguments on the stack. | Every Sinew operation has an executed test on AArch64, on Linux and on macOS. | R0 on AArch64, stated in the README and in frc doctor, until this passes. |
| **RFX.05** (G1) Reflex inside of cargo build, through Igor | `FRC_IGOR_CODEGEN=1 RUSTC=frc-igor cargo build` checks with rustc, generates code with Reflex and links as usual. What Reflex cannot do goes to LLVM, with the reason. The parts come in the order of their use: whole crates without unwinding, unwinding, line tables, and LLVM for single functions. | The tests of ripgrep and of two more projects of corpus M pass under plain `cargo test` with this compiler and the default dev profile. | LLVM for the crate, as today. |

---

## 17. Brawn: The Optimizer

### 17.1 Goal

Release code within 10% of LLVM `-O3` run time, geometric mean, no program worse than 1.35×, at 15× or more of its compile throughput per core `[TARGET]`.

### 17.2 Principles

- **Spend effort where it pays.** Passes are gated by cheap facts about the function: no loops, no loop passes. A checking mode runs each skipped pass and fails if it changes anything. ftlc's `GATED` macro does this `[OBSERVED]`.
- **Keep one function in cache.** Optimize, allocate, emit, free, next. ftlc does this too, and it keeps memory flat.
- **Use what Rust guarantees** rather than rediscovering it: exclusive references, valid ranges, no data races on plain memory, panics as cold edges.
- **Few passes with strong cores** instead of many small ones.

### 17.3 Pipeline

| Stage | Scope | Contents |
|---|---|---|
| 1. Summaries | program, bottom-up by strongly connected component | may unwind, may write, captures, constant result |
| 2. Inlining | same order, by dependency counters (§17.10) | A caller starts when its last callee is finished. Decisions read only finished callees and counts fixed beforehand, so order cannot matter. |
| 3. Memo | function | Look up the post-inlining body. A hit skips everything below. |
| 4. Rewriting | function | An acyclic e-graph for value numbering, algebraic simplification, load forwarding and redundancy, with extraction by cost |
| 5. Memory | function | Scalar replacement of aggregates, dead-store removal, copy elision for moves and returns |
| 6. Checks | function | Bounds, overflow and discriminant checks removed by a range analysis over dominating conditions and loop variables |
| 7. Loops | loops only | Invariant motion, unswitching, induction variables, unrolling, vectorization |
| 8. Selection and allocation | function | Rule-based selection, linear scan with splitting on SSA, spill placement by loop weight |
| 9. Emission | function | Bytes, relocations, unwind table, line table |

**Inlining and removal of unused functions come first** and decide most of the result. The budget depends on callee size after generic optimization, constant arguments, closure arguments, call count and loop depth.

**The e-graph is bounded.** Rewrites are applied once, when a node is created, as in Cranelift's acyclic design. There is no saturation loop. Each function has a node budget. When it is reached, rewriting stops and the current best is kept.

**Vectorization** targets counted loops over slices, reductions and simple `zip`/`map`/`fold` chains, which is most of what Rust programs contain. Straight-line packing comes second.

### 17.4 Rules are data

Rewrite rules live in one table with their preconditions. For each rule the build checks: exhaustive equivalence at 4 and 8 bits, sampled equivalence at 32 and 64, and preconditions stated. The rule matcher is compiled from the table into a decision tree. Rules with a machine-checked proof carry its identifier. A rule without a check does not build (`FRC-INV-14`).

### 17.5 Whole-program knowledge

For an executable, S3 closes the world: every use of a private static, every caller of a private function and every type behind a `dyn Trait` is known. Brawn could propagate constant arguments, drop unused parameters and turn a virtual call with one or two possible targets into a checked direct call. These facts depend on the callers, so using them makes the code useless in any other program. They are used only with `lto = "fat"` and by `frc anneal` (§17.13). Functions whose address is taken use the fixed convention of DEC-31. Dynamic libraries and exported symbols are treated as open.

### 17.6 Annealing: optimization after the build

Compile time is precious while someone waits and nearly free afterwards. `frc anneal` takes functions, hottest first if a profile exists, and spends seconds on each: larger inlining budgets, saturation with a large e-graph, exact scheduling of small blocks, trying several allocation orders. Improved code goes to the Morgue in a separate class, with a check that both versions agree on recorded inputs.

A normal build never picks these up on its own, because that would make output depend on machine history. `frc build --release --annealed=<epoch>` names a frozen set by digest, and that digest is an input like any other (`FRC-INV-03`). Gate G5.

### 17.7 Profiles

`frc build --release --profile-use=<file>` uses sampled profiles from `perf` or Instruments for inlining, layout and splitting. The profile's digest is an input.

### 17.8 Memory facts from references

ftlc's value numbering handles memory without a graph. A load's key contains version counters for its alias class and base, a store raises counters, and stale entries simply stop matching `[OBSERVED: ir/lvn.cpp:16-24, 224-293]`. We keep the mechanism and replace the classes. C++ type-based aliasing has no counterpart in Rust, but reference parameters give stronger facts.

**The rule: claim exactly the attributes that `rustc` gives LLVM for the same signature, and nothing else.** The pinned compiler sets them on *parameters* only, never on return values or local reborrows `[OBSERVED: rustc_ty_utils/src/abi.rs]`. They are taken from a port of that function and compared with Igor's export in V2.

| Parameter | Claim | Holds only if |
|---|---|---|
| `&mut T` | exclusive during the call: writes elsewhere do not raise its version | `T: Unpin` **and** `T: UnsafeUnpin`. Self-referential futures alias themselves. |
| `&T` | not written during the call | `T: Freeze`, that is, no `UnsafeCell` outside an indirection |
| `Box<T>` | as `&mut T` | the conditions of `&mut T`, the global allocator, and the compiler flag that can turn it off |

Separately, a load may assume the valid range of its type (`bool`, `char`, references, enum tags, `NonZero`), except after a read marked "may be uninitialized".

**Scopes survive inlining.** ftlc loses `restrict` when it inlines, because the fact lives on the parameter `[OBSERVED]`. Here an inlined parameter becomes a scope identifier on the memory instructions of the inlined body. That is the extent LLVM gives it, and no more.

**The borrow checker's regions are not alias facts.** A region is an upper bound on how long a reference may be used, and unsafe code may legally touch the memory within it. Stronger facts, on the strength of Tree Borrows or similar models, are a separate and measured step for later (`OQ-16`).

### 17.9 Removing checks

Bounds checks matter twice. Each costs a compare, and one check left in a loop adds an exit that blocks vectorization. ftlc's passes would not remove them: its symbolic loop facts accept only signed compares, and it has no transitive reasoning `[OBSERVED: ir/ranges.cpp:252-260]`. Rust indices are `usize`.

One pass walks the dominator tree and keeps a scoped set of facts of the form `a + c ≤ b`, over the *mathematical* integers, with `a` and `b` values or zero and `c` a constant:

1. Facts come from dominating branches, from passed checks, from induction variables (`i` starts at 0, steps by 1, and leaves the loop when `i ≥ n`), and from lengths known to be equal after `split_at`, `chunks` or slicing.
2. A check is removed if its condition follows by at most four steps through the set. This is the ABCD algorithm, bounded.
3. In a loop, a check on `i` against an invariant length is hoisted: test `n ≤ len` before the loop, run a check-free copy if it holds and the original if not. The panic, its message and the side effects before it remain as they were, because the original loop is still there.

**Sums may wrap, and then nothing follows** (`FRC-INV-25`). Release arithmetic is modular. In

```rust
if i + 1 <= v.len() { v[i] }
```

`i = usize::MAX` makes the sum 0, the test passes, and the access must still panic. A fact may therefore pass through an addition only if that addition is proved not to wrap: by a passed overflow check, by `unchecked_add`, or by a dominating bound such as `i < n`. Every removed check stores its proof, a list of the facts used. A small separate checker verifies the proof in test builds and in `--verify-shortcuts` mode. Tests include values next to 0 and to the integer limits.

### 17.10 Inlining for Rust

- **Order without barriers.** Each function has a counter of unfinished callees. Cycles are condensed first, and the members of a cycle are processed one after the other in stable order. That is a serial step, so K1 looked for the largest cycles: 19 functions with 1,759 IR instructions in ripgrep (dev), 2 with 5,402 in asupersync (release), 181 with 57,646 in nushell (dev), all in its parser `[OBSERVED]`. The longest single function has 15,203. Only nushell's cycle is long enough to need splitting. A function starts when its counter reaches zero, which happens only after its callees' summaries are final. Counts used in decisions, such as "called from exactly one place", are computed *before* inlining starts, and only for private functions within their own crate. A count over the whole program would be a caller fact, which §17.13 allows only in `lto = "fat"` builds. The result does not depend on the schedule, and no core waits at a barrier.
- **Cost by specialization.** The callee is walked with the call's known constants, known enum variants, known closure bodies and small by-reference objects, visiting only blocks that remain reachable and stopping at the limit. ftlc's `specialized_size` does this for constants and small objects `[OBSERVED: ir/inline.cpp:1078-1224]`. Iterator adapters are exactly this shape.
- **Cold paths leave first.** Panic calls, formatting for errors and `Err` construction are moved out of line *before* sizes are computed. Otherwise a hot three-instruction function with a panic message looks large.
- **Target features.** A callee is inlined only if its enabled features are a subset of the caller's. The verifier enforces it. Breaking the rule yields illegal instructions behind a CPU check (`FRC-INV-22`).
- **Attributes** `#[inline(always)]`, `#[inline(never)]`, `#[cold]` and `#[track_caller]` are honoured. `rustc_force_inline` functions must be inlined or the build falls back.

### 17.11 `Option`, `Result` and `next()`

`for x in iter` builds an `Option` in `next()` and immediately takes it apart. Three rules make that free: a discriminant read of a value whose variant is known folds at once; a block that only merges a known variant with an unknown one is split by predecessor (jump threading), with no size cap for blocks that contain nothing but moves; and aggregates of any size split into scalars when no address escapes, also across calls whose summary says "does not capture". ftlc stops at 256 bytes `[OBSERVED]`, which is too small for nested futures.

### 17.12 Vectorization, first version

Counted loops over slices with one or several blocks after if-conversion, integer and float element types, reductions for integers, `min`, `max`, `and`, `or`, and count. No reordering of float sums. NEON at 128 bits and AVX2 at 256 bits have equal priority. AVX-512 follows the CPU level in the profile. A simple cost model compares the vector and scalar bodies from a per-core table. Overlap between slices is ruled out by alias scopes where possible and by a run-time check otherwise.

### 17.13 What closed-world facts may do

Whole-program facts make code better and make reuse worse: if the caller's constants change a callee's code, the callee's machine code is useful in one program only. Two classes:

| Class | Examples | Used in |
|---|---|---|
| **Own facts,** derived from a function and its callees | may unwind, no capture, private calling convention, constant result | every build. The result can be reused in any program. |
| **Caller facts,** derived from who calls it | constant propagated from all callers, unused parameter removed, `dyn` call with one possible target | only `lto = "fat"` builds and `frc anneal` |

So the default release build keeps its code reusable between programs and between edits, and Cargo's existing switch asks for the rest.

### 17.14 Finding a miscompile

`--opt-fuel=N` takes the *emitted* code of the first *N* functions, in stable order, from Brawn and that of the rest from Reflex. Inlining still sees the same callees for every *N*, or else a bisection could jump around instead of converging. `--pass-fuel=N` stops the pass pipeline of one function after *N* steps. Two bisections of about 16 builds each find the function and the pass. The interpreter then finds the instruction. These switches exist from the first Brawn commit (DEC-28).

### 17.15 Failure modes

| Failure | Response |
|---|---|
| A function exceeds its node or time budget | Emit the best version so far. Record it. Budgets are counts, never clocks, so output stays deterministic. |
| Allocator checker finds a wrong assignment | Internal error in tests. In release builds of frc the function is redone by Reflex and reported. |
| A program is more than 1.35× slower than LLVM's | It joins the P8 worst list, which sets the order of work |

### 17.16 What this section does not claim

"Within 10% of LLVM" is a target. ftlc is 8% behind GCC on average, with individual results much worse `[REPORTED]`, after some 43,000 lines of tuned optimizer code `[OBSERVED]`. Matching LLVM's vectorizer on numeric kernels is not planned for version 1.0. Projects that need it can give the final build to LLVM through R0.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **BRN.01** (G3) Summaries and deterministic inlining by dependency counters | Call-graph cycles found and condensed, per-function counters of unfinished callees, summaries (may unwind, may write, captures, constant result), cost by walking the callee with known arguments, cold paths moved out of line before sizes are computed, and removal of functions that nobody reaches. | Bytes are identical at 1, 2, 8 and all workers and under 1,000 lab schedules. | Waves with barriers. Same output rules, more idle time. |
| **BRN.02** (G3) Rewrite rules as checked data, with a bounded acyclic e-graph | A rule table with stated preconditions, a generated matcher, the acyclic e-graph with a node budget, extraction by cost, and a checker that tests each rule exhaustively at 4 and 8 bits and by sampling at 32 and 64 bits. | Every rule has a recorded check. A rule without one does not build (FRC-INV-14). | Plain value numbering plus the same checked rules, without the e-graph. |
| **BRN.03** (G3) Memory passes: alias versions, aggregates and known tags | Load and store forwarding with version counters per alias scope, scalar replacement of aggregates without a size cap, dead-store removal, copy elision for moves and returns, folding of known discriminants, and jump threading through blocks that merge known variants (section 17.11). | Alias facts are exactly those rustc gives LLVM for the same signature: parameters only, compared in V2. | Treat every pointer as possibly aliasing. Slower code, never wrong. |
| **BRN.04** (G4) Loops: invariant motion, unswitching, induction variables, unrolling | Loop recognition, invariant code motion that respects panics and side effects, unswitching on invariant conditions, strength reduction of induction variables, and unrolling with a remainder loop. Each pass is skipped by a cheap test when it cannot apply. | Each pass shows a gain on at least three programs of lane P8, or it is removed. | Ship with invariant motion only, and name the remaining gap in the P8 report. |
| **BRN.05** (G3) Instruction selection and register allocation, with a checker | Rule-based selection over the ISA.01 tables for both targets, linear scan with live-range splitting on SSA, spill placement by loop weight, and a symbolic checker that verifies each assignment without sharing code with the allocator. | The checker runs on every function in tests and on a sample in normal builds. | Simple linear scan without splitting. |
| **BRN.06** (G3) Reuse of optimized functions after inlining | A key from the post-inlining body, the callee summaries it used, CPU level, optimization level and compiler digest; storage of code with relocations by ordinal; and a verify mode that compiles anyway and compares bytes. | After a body edit in corpus M only the changed function and callers that inlined it or used its changed summary are recompiled. The test counts them. | Reuse only when the whole call tree below a function is unchanged. |
| **BRN.07** (G5) frc anneal: spend idle time on the hottest functions | frc anneal with a time limit, larger inlining and e-graph budgets, several allocation orders, comparison on recorded inputs, and frozen epochs that a build names by digest. | A build without --annealed gives the same bytes before and after annealing (FRC-INV-03). | Leave it out. Nothing else depends on it. |
| **BRN.08** (G4) Vectorizer for counted loops and slice chains | Vectorization of counted loops with one or several blocks after if-conversion, integer reductions, min, max, and, or and count, for NEON and AVX2 with equal priority and for AVX-512 where the CPU level allows it. A cost model per core type compares vector and scalar bodies. Overlap is excluded by alias scopes or by a run-time test. | The zip, map, sum, fold and chunks_exact examples of the P8 set vectorize on both targets, checked on generated code. | Scalar unrolled loops, and advice to use R0 for numeric kernels. |
| **BRN.09** (G3) Pass driver: gates that prove themselves, budgets and fuel | The driver that takes one function through all passes and frees it: cheap gate tests, a verify mode that runs skipped passes and fails if they change anything, node and step budgets counted in operations, --opt-fuel, --pass-fuel, and an IR dump after each change. | Verify mode over corpus S finds no gate that skips a pass which would have changed the function. | None. INQ.12 and every later Brawn task need it. |
| **BRN.10** (G3) Removal of bounds, overflow and tag checks, with proofs | A scoped set of ordering facts over the dominator tree, from branches, passed checks, loop variables and equal lengths; a bounded search of at most four steps; hoisting with a check-free copy of the loop. Each removed check records the facts used, and a small independent checker verifies that record. | A fact passes through an addition only if that addition is proved not to wrap (FRC-INV-25). | Remove only checks that repeat an identical earlier check. |
| **BRN.11** (G4) Closed-world facts for lto = "fat" | Constant arguments propagated from all callers, unused parameters removed, checked direct calls for dyn calls with one or two possible targets, and a separate class of store entries for the results. | Used only with lto = "fat" or frc anneal. The default release build is unchanged, byte for byte. | Treat fat LTO as the default release build and say so in the summary. |
| **BRN.12** (G5) Sampled profiles for inlining and layout | A reader for perf and Instruments samples, mapping to functions and blocks by stable identity, use in inlining, splitting and function order, and the profile digest as an input of the build. | The same profile file gives the same bytes on every machine. | Function order from the profile only. |
| **CLI.11** (G3) `frc build --release` through Brawn | The release path of `frc build`: summaries and inlining over the whole program, the pass pipeline, code generation and layout, and the profile settings `opt-level`, `lto`, `codegen-units`, `debug`, `strip`, `overflow-checks`, `debug-assertions` and `panic`. A setting that frc cannot honour leads to R0 and is named. | All projects of corpora S and M build with `--release` at R1 and pass their own tests, on both targets. | The projects that fail stay at R0, which is LLVM, and the summary says so. |

---

## 18. Suture: Straight to an Executable

### 18.1 Main path

When S3 closes, the size of everything is known except branch forms, which each function fixed for itself during emission.

1. Order functions: hot, normal, cold, in deterministic order within each group.
2. Assign addresses by a parallel prefix sum over sizes and alignments.
3. Create the output file at its final size and map it.
4. All workers copy code and data and apply relocations as they go.
5. Write headers, symbol table, unwind index and notes.
6. **macOS:** hash each page with SHA-256 in parallel and write the ad-hoc signature. The kernel refuses unsigned code on Apple silicon.
7. Publish by atomic rename.

Budget: 50 ms for a 100 MB output on 36 cores with a warm page cache `[TARGET]`, spike K4. On macOS, writing through a mapping to an executable that is later run has signature-cache rules to respect. The spike measures mapping against parallel `pwrite` and picks one.

### 18.2 Foreign code

Real projects link C. Suture reads ELF and Mach-O relocatable objects, static archives and shared-library stubs well enough for: C objects produced by build scripts, `libc`, system libraries, the C runtime start files, macOS `.tbd` stubs and frameworks. It implements symbol resolution, archives, common symbols, weak definitions, COMDAT groups, GOT and PLT, thread-local storage, init arrays and unwind-table merging.

Linker scripts beyond the few commands of §18.6, unusual relocations and LTO bitcode go to the system linker: frc writes one relocatable object holding the whole Rust program, runs the linker once and reports it (C5).

### 18.3 Outputs

`bin`, `test`, `example` and `bench` executables first. Then `cdylib` and `staticlib`. A Rust `dylib` stays at R0. `rlib` is not produced on the main path. In the `RUSTC` compatibility mode a small placeholder satisfies Cargo (§20.2).

### 18.4 The living executable

For dev builds, layout includes slack: each function gets room to grow by about 25%, and each region has free space at its end. A side file keeps the relocation index: for each symbol, who refers to it.

On an edit:

1. Recompile the changed instances.
2. If new code fits its old slot, write it there. If not, place it in free space and patch references through the index.
3. Update line tables and unwind entries for those functions only.
4. Rehash the touched pages (macOS).
5. Write to a clone of the file (copy-on-write where the filesystem has it) and rename. A running copy of the old program is never modified.

When free space falls below a threshold, do a full layout, which takes tens of milliseconds. Release builds never patch, so a release executable depends only on its inputs. For dev builds, `frc build --relayout` gives the canonical bytes, and Inquest checks that patched and canonical programs behave the same.

### 18.5 Failure modes

| Failure | Response |
|---|---|
| Undefined symbol | Same information as the system linker, plus the Rust item that needs it |
| Duplicate symbol | Follow the platform's rules. When unsure, use the system linker. |
| Side file missing or stale | Full layout |
| Disk full | Error before the rename. The old output stays. |

### 18.6 What a real executable needs

**Linux with glibc.** `Scrt1.o`, `crti.o`, `crtn.o` and the compiler's `crtbeginS.o` and `crtendS.o` are found through the system C compiler's search path, once, and cached. `libc.so` on many systems is a linker script that names other files, so the few script commands used there (`GROUP`, `AS_NEEDED`, `OUTPUT_FORMAT`) are understood. Output is a position-independent executable with a dynamic section, symbol versions, `RELRO`, a build identifier, GNU hash table and relative relocations. The packed form of those (`DT_RELR`) is used only if the target's minimum glibc can load it, and `rustc`'s default target supports glibc versions that cannot. `libgcc_s` provides unwinding.

**macOS.** Load commands for the platform version, `libSystem.B.dylib` through its `.tbd` stub, chained fixups, function starts, compact unwind, and an ad-hoc signature with one SHA-256 per page. ftlc's direct Mach-O writer is about 490 lines because it accepts no foreign input `[OBSERVED]`. Reading foreign objects is where the work is.

**Patching on macOS** must never modify a file that has been executed, because the kernel keeps signature state with the file and kills the process on a mismatch. §18.4 already avoids it: clone the file (`clonefile`), patch the clone, rehash only changed pages, rename. Spike K4 includes this path and requires `codesign --verify --strict` to pass.

### 18.7 Names

Backtraces must work without debug information, as they do with `rustc`. Every function gets its symbol in the scheme the pinned `rustc` uses by default, from a port of `rustc_symbol_mangling` (90 KB). `strip` in the profile is honoured. Names are formatted in parallel during emission and written once.

### 18.8 When to call another linker

| Input or option | Decision |
|---|---|
| Only system shared libraries | Suture |
| Archives or objects from build scripts, plain relocations | Suture |
| `-C link-arg` with an option on the understood list | Suture |
| Any other `link-arg`, linker plugin, LTO bitcode, unusual relocation or section | Write one relocatable object for the Rust part, run the configured linker once, report it (C5) |

The understood list starts short and grows with the corpora. This keeps the scope of our linker tied to what projects use, not to what linkers can do.

### 18.9 Many executables at once

A workspace's test build links one library graph dozens of times. Suture lays out the shared part once per session as an ordered list of (function, bytes) with relocations by ordinal. Each executable then selects what it reaches, assigns addresses and copies. The cost of the second to eightieth executable is a copy, not a link.

### 18.10 What this section does not claim

Suture is not a general linker and is not offered as one. The 50 ms figure for 100 MB assumes the output fits in the page cache.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **SUT.02** (G1) ELF executables for Linux | Position-independent executables with dynamic section, symbol versions, RELRO, GNU hash table, relative relocations (packed only where the target's minimum glibc can load them), thread-locals, init arrays, unwind index, build identifier and symbol table. C start files are found once through the system compiler and cached. The few linker-script commands used by libc.so are understood. | Hand-assembled test programs start and run on the oldest and newest supported glibc. They print, start a thread, run a thread-local destructor and call into a C library. SUT.03 adds the corpora. | Write one relocatable object and call the system linker (SUT.07). |
| **SUT.03** (G1) Foreign objects, archives and shared libraries as input | Readers for ELF and Mach-O relocatable objects, static archives, shared libraries, .tbd stubs and frameworks. Symbol resolution covers weak and common symbols, COMDAT groups, GOT and PLT, thread-local storage and merging of unwind tables. Input files are treated as untrusted. A test-only front, `frc-ld`, takes the command line that rustc gives its linker. With it, Suture links whole corpora from rustc's own objects before frc generates any code. | With `-C linker=frc-ld`, every project of corpora S and M, C parts included, links from rustc's objects, starts, unwinds and passes its tests on the oldest and newest supported systems, or is listed with the reason why not. | The system linker for the whole program. |
| **SUT.04** (G3) Patch the previous dev executable after an edit | Slack behind each function, a side file with the reference index, in-slot replacement or placement in free space, updates of unwind and line tables, rehash of touched pages on macOS, and publication by clone and rename. | Patch and publish take at most 5 ms at the median for a one-function edit of a 100 MB program, on both systems. | A full parallel layout after each edit. |
| **SUT.05** (G3) Shared and static libraries: cdylib and staticlib | cdylib on both systems with export lists, versions, install names and the thread-local models for shared libraries, and staticlib archives that other linkers accept. | Exported symbols equal those of rustc's output for the corpora. | R0 for these crate types. |
| **SUT.06** (G1) Mach-O executables for macOS, signed | Executables with platform version, libSystem through its .tbd stub, chained fixups, function starts, compact unwind with DWARF where needed, thread-local descriptors, symbol table, and an ad-hoc signature hashed in parallel. | Hand-assembled test programs run on the oldest supported macOS and the newest. They print, start a thread, run a thread-local destructor and call into libSystem. SUT.03 adds the corpora. | Write one relocatable object and call the system linker (SUT.07). |
| **SUT.07** (G1) Decide when to use the system linker, and hand over cleanly | A list of understood link arguments, detection of everything else, output of the whole Rust program as one relocatable object, one run of the configured linker, and a line in the build summary with the option that caused it and the time it took. | Every link-arg in the corpora is on the understood list or leads to the system linker. | None. This is the fallback. |
| **SUT.08** (G1) Symbol names equal to rustc's | A port of the pinned rustc's default mangling, with its origin recorded, formatted in parallel during emission, and support for no_mangle, export_name, link_name and the strip setting. | For corpora S and M, the name frc computes for each instance equals the one in Igor's export. | None needed. |
| **SUT.09** (G3) Many executables from one layout of the shared part | One ordered list per session of functions and data with relocations by ordinal, from which each executable selects what it reaches, assigns addresses and copies. The executables are written in parallel under the session's memory and I/O limits. | For a workspace with 80 test programs, each one after the first costs at most a fifth of the first, in CPU time. | Link each executable separately, in parallel. |

---

## 19. Runtime, Unwinding, Debug Information

### 19.1 Runtime

The program contains the pinned `std` as compiled by frc. `compiler_builtins` supplies 128-bit arithmetic and soft-float routines. `memcpy`, `memmove`, `memset` and `memcmp` come from the platform libc, or from tuned versions for static targets.

### 19.2 Unwinding

`.eh_frame` with a binary-search header on Linux. Compact unwind with DWARF fallback on macOS. Language-specific tables in the format `rust_eh_personality` expects. Panics must cross C frames marked `C-unwind`, and frames compiled by `rustc` in the test mode of DEC-31.

### 19.3 Debug information

Cargo's dev profile defaults to full debug information, so its cost is in our benchmark.

- Line tables are written during emission.
- Type entries are emitted once for the whole program. `rustc` repeats them per codegen unit.
- Variable locations come from Reflex's stack slots directly. In release builds, location lists come from the allocator.
- On macOS, `rustc` leaves debug information in object files, and tools collect it later. Without object files we write a `.dSYM` bundle in parallel.

Tested with scripted sessions in LLDB and GDB: breakpoints, backtraces through panics, printing locals, `Vec`, `String` and enums with the pinned pretty-printers.

### 19.4 `asm!`

Inline assembly needs an assembler. We write one for each target, covering the instructions found in `std`, `compiler_builtins` and the corpora first. Encodings come from the same tables as Reflex. An unknown mnemonic in emitted code sends the build to R0 with the instruction named. `global_asm!` and `naked` functions follow.

### 19.5 `core::arch`

The standard library implements vendor intrinsics through LLVM names. Our table maps each to a Sinew vector operation or a direct encoding. It is generated from the pinned `stdarch` sources and covers what the corpora use first: NEON, SSE to AVX2, AES, CRC, `pclmul`. AVX-512 follows. Each entry is tested against `rustc`'s output on random inputs.

### 19.6 Backtraces and panic text

`std::backtrace` reads unwind tables, symbols and line tables from the running file. Location strings in panics are part of the program's output, so paths, columns and `--remap-path-prefix` must match `rustc`'s. Inlined frames must appear in backtraces when line tables are present, which requires inline records from the inliner, not only from debug builds.

### 19.7 What ends up in a user's program

Three kinds of code: the user's and their dependencies'; the pinned standard library, which is MIT or Apache-2.0; and small pieces that a compiler supplies, such as stack probes and start-up glue. We use the versions in `compiler_builtins` and the platform's own start files, so nothing written by us is needed at first. If `frc-rt` ever becomes necessary, it carries a permissive licence that the owner has approved (`OQ-12`, DEC-29). A check lists every object that enters an output and fails on one whose licence is unknown.

### 19.8 Allocation

`#[global_allocator]` is honoured. The default is the system allocator. The optimizer knows `__rust_alloc` and its relatives and may remove a pair of allocation and free whose memory is never observed, as LLVM does for `rustc`. It does nothing cleverer.

### 19.9 Thread-locals

All ELF models are needed: local-exec for executables, initial-exec and general-dynamic with descriptors for shared libraries. macOS uses thread-local variable descriptors. `#[thread_local]` statics with destructors register through the platform's own function, as in `std`.

### 19.10 What this section does not claim

Debug information for optimized code will be less precise than LLVM's until G4. frc does not support sanitizers, coverage or profiling instrumentation in version 1.0. Such builds run at R0.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **ISA.02** (G2) Assemblers for asm!, global_asm! and naked functions | Parsers for Intel and AT&T syntax on x86-64 and for AArch64 syntax, over the ISA.01 tables. They cover operands, register classes, modifiers, clobbers, options, labels and the directives that the corpora use. A list records what is not supported. | Every asm! block in corpora S, M and L either gives the bytes rustc gives, or is on the unsupported list by instruction or directive. | The build falls back to R0, and the summary names the crate and the instruction. |
| **ISA.03** (G2) Tables for core::arch and portable SIMD | A generated table that maps each stable core::arch intrinsic and each core::simd operation to an encoding or a short sequence, with its required features. The interpreter has matching semantics for the same table, so results can be compared. | The table has one row per intrinsic of the pinned library, with a status for each target and for the interpreter. | The library's Rust fallback body where one exists, otherwise R0 for the build, and the summary names the crate and the intrinsic. |
| **RTM.01** (G1) Unwind tables and personality on both systems | `.eh_frame` with header on ELF, compact unwind with DWARF fallback on Mach-O, language-specific tables, landing pads, foreign and forced unwinding, `panic = "abort"` without tables. The test programs are built with the driver of INQ.13, which learns AArch64 and macOS here, and use rustc's own `std` objects, read by SUT.03. | A panic at every call of a test program runs exactly the drops that rustc's build runs. | None. G1 needs it. |
| **RTM.02** (G1) Debug information and debugger sessions | Line tables at every debug level, functions, variables, types and scopes for dev builds, inline records, split between shared and per-function parts so that it is written in parallel. | Scripted `lldb` and `gdb` sessions (break by line and name, print locals, step, backtrace) match rustc's dev build on 50 programs. | Line tables only, reported in the summary. |
| **RTM.03** (G1) Start-up, thread-locals, allocator and the output licence check | Platform start files, ELF and Mach-O thread-local models, allocator shims for `#[global_allocator]`, stack probes from `compiler_builtins`, and a check of every object that enters an output. | Programs with thread-locals with destructors, a custom allocator and deep recursion behave as with rustc on both targets. | None. |
| **RTM.04** (G1) Backtraces and panic text | Location strings with path remapping, per-file location tables, symbol names, inline frames, and behaviour with and without debug information. | Panic text and backtraces equal rustc's on 100 programs, addresses excluded, in dev and release, with and without debug information. | None. |

---

# Part V — Product

## 20. `frc`, Cargo Compatibility, Diagnostics

### 20.1 Commands

```
frc build | check | test | run | bench | clippy    same flags as cargo where they apply
frc watch                                          resident session for the edit loop
frc why [<item>|--slowest|--rung|--missed]         explain time, reuse and fallback
frc store status | audit | gc | export | import    the Morgue
frc anneal                                         improve hot functions in idle time
frc doctor                                         check toolchain, pin, sandbox, linker, disk
frc rustc ...                                      rustc-compatible command line
frc mcp                                            agent interface over MCP
```

`frc clippy` and `frc doc` delegate to the pinned tools. Lints that live in `rustc` itself are part of the front end and are implemented class by class. Warnings are included in the comparison with `rustc`.

### 20.2 Working with Cargo

**Native mode** (`frc build`, `cargo frc build`). frc reads the manifests and lock file and computes the unit graph. At first the graph comes from the pinned Cargo's `--unit-graph` output, stored by the digest of its inputs. A native resolver for locked graphs then replaces it, with Cargo as oracle. Changing dependencies always goes to Cargo. Output goes to `target/` in Cargo's layout, under a separate fingerprint directory, so `cargo` and `frc` do not invalidate each other.

**Drop-in mode** (`RUSTC=frc-rustc cargo build`). Cargo starts a process per crate. Each one connects to a session and registers its crate. When the outline is sealed it reports the `.rmeta` artifact, and Cargo starts the dependents, as it does with `rustc`. **The process exits only when every body of its crate has a verdict** and, in a build, its required instances are evaluated (§15.5). An earlier exit 0 would tell Cargo that the crate is good. Cargo would record that, and a type error found later would never be reported again. The final link step also waits for the program to be written.

Processes that wait hold one of Cargo's job tokens each, and with `-j 8` eight waiting crates would stop Cargo from starting a ninth. So a waiting process hands its token back and takes one again before it exits. `rustc` must not do this, because its own work could starve `[OBSERVED: rustc_data_structures/src/jobserver.rs]`. Here the session does the work with its own workers, so the wait never needs a token.

Cargo's own overhead remains, so this mode is for compatibility and its speed is reported separately.

**Honoured:** features, profiles and overrides, `[patch]`, workspaces, `build.rs`, environment variables, `RUSTFLAGS` that frc knows, `.cargo/config.toml`, `links`, target-specific dependencies, artifact names, `--message-format=json`, `--timings`.

**Unknown flags** never get ignored. The build uses R0 and says which flag caused it.

### 20.3 Tests

`frc test` builds the same harness as `rustc --test`, one executable per target, but all of them in one session. A workspace with 80 test executables normally links the same dependencies 80 times. Suture lays out shared code once per session and copies it.

`frc test --affected` runs only tests whose reachable code changed. It is never the default, because reachability does not cover data files and the environment.

### 20.4 Diagnostics

When a crate fails, frc prints its own message at once: code, primary location, one line. Then it asks the pinned `rustc` to check that crate and prints the official rendering. If the two disagree about *whether* there is an error, that is an internal error, with a bundle to report.

As our own renderer matches the official text for an error code over the test suite, that code no longer needs the second step. Agents that want only the fast form pass `--diagnostics=terse`.

### 20.5 Exit codes

| Code | Meaning |
|---|---|
| 0 | Everything was checked, and the outputs are written |
| 1 | The program is wrong, or a test failed |
| 2 | Wrong command line or configuration |
| 3 | The environment: missing tool, no disk, no permission |
| 4 | Internal error in frc |
| 5 | Cancelled |

Where Cargo's codes differ (101), `cargo frc` returns Cargo's.

### 20.6 Lints are part of the answer

Warnings look optional and are not. `#![deny(warnings)]`, `-D warnings` in `RUSTFLAGS` and per-lint `deny` turn them into errors, and agents act on their text. The rules:

- A workspace crate stays in shadow until every lint that is at `warn` or higher *for that crate* is implemented and qualified. The lint levels are known after parsing attributes, so this is decided per crate.
- Registry and git dependencies are compiled with `--cap-lints allow`, or `warn` under `-vv`. Lints cannot make them fail. **Path dependencies are not capped,** also when they lie outside the workspace, and count as workspace crates here.
- `rustc_lint` and `rustc_passes` come to about 31,000 lines (§3.5). Order of work: `unused_*` and dead code first, since they fire most, then the lints at `deny` by default.
- In shadow, warnings come from `rustc`'s run and are printed when it finishes.

### 20.7 Cargo behaviour that is easy to miss

- **Feature unification** depends on which packages are selected. `frc build -p a` and `frc build` can build different variants of one dependency. The unit graph decides, not the manifest.
- **`CARGO_*`, `DEP_*` and `OUT_DIR`** are visible to macros and `env!`. Each is an observed input of the crates that read it.
- **Build scripts call `rustc`.** `autocfg`, `rustversion`, `anyhow` and others run `$RUSTC --version` or compile a small probe. Each run costs a process start and sits on the chain. frc passes a small client as `RUSTC`. It answers version and `--print` queries at once, and hands probe compilations to the running session. Answers must equal the pinned compiler's, probes for unstable features included.
- **`cargo check` and `cargo build` artifacts** are separate in Cargo and shared in frc. `target/` keeps Cargo's names for final outputs.
- **Exit status and message order** under `--message-format=json` are an interface that editors and agents parse.

### 20.8 What this section does not claim

`frc` does not replace `cargo publish`, `cargo update`, `cargo doc`, workspaces with custom subcommands, or registry management. It calls Cargo for all of them.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **MAR.06** (G2) Answer `$RUSTC` probes from build scripts | A small client passed as `RUSTC` that answers version and print queries at once and forwards probe compilations to the session. | For every probe made by the corpora's build scripts, status and output equal the pinned `rustc`'s. | Pass the real `rustc`. |
| **CTX.09** (G3) Lint framework and the unused, dead-code and style lints | Lint levels from attributes, flags and Cargo tables, `expect`, `forbid`, future-incompatibility reports, and the unused, dead-code, naming and unreachable-code lints. | On corpus workspaces, the set of warnings (lint, location) equals rustc's. | Local crates stay at R2. |
| **CTX.13** (G3) Remaining lints that are on by default | All lints of `rustc_lint` and `rustc_passes` whose default level is `warn` or `deny`, in the order of how often they fire on the corpora. | Every lint in the pinned compiler is listed as implemented, delegated to R2, or off by default. The list is generated from rustc, so a new lint cannot be missed. | Crates with an active missing lint stay at R2, and the summary names the lint. |
| **CLI.01** (G1) Unit graph from Cargo, stored | Reader for `--unit-graph`, storage by digest of manifests, lock file, configuration and environment, and detection of everything that should invalidate it. | For 50 workspaces the set of units, flags, features and environment equals what Cargo passes to rustc. | Call Cargo on every build. |
| **CLI.03** (G2) `frc test` and `frc run` | Harness generation, one session for all test targets, doc tests through the pinned tools, argument passing, working directory and environment as in Cargo, `--affected`. | Test names, order, output and exit codes equal `cargo test` on corpus M. | Run `cargo test` with frc as `RUSTC`. |
| **CLI.04** (G2) Drop-in mode: `RUSTC=frc-rustc` | `rustc`-compatible command line, a session shared between processes, early `.rmeta` message when an outline is sealed, exit only after every verdict of the crate, job tokens handed back while waiting, metadata and dependency files that Cargo expects, using RABS types for command lines. | `cargo build`, `cargo test` and `cargo check` work with only `RUSTC` set, on corpus M. | Native mode only. |
| **CLI.05** (G2) Diagnostics: short form at once, official text from Igor | Own message with code, place and one line, official rendering from the pinned `rustc`, JSON in rustc's format, warnings replayed from the store, `--diagnostics=terse`. | For the rejecting part of `tests/ui` in scope, error code and primary line agree with rustc. | Official text only. |
| **CLI.06** (G3) `frc watch` | Resident session with file events on asupersync, debounce, cancellation of an outdated build, limited idle memory, the same results as one-shot mode. | For 500 recorded edits, output equals a one-shot build after each. | One-shot mode. |
| **CLI.07** (G2) Cargo details: fingerprints, messages, environment | Variables for `env!` and build scripts, artifact messages, dependency files, coexistence of `cargo` and `frc` in one `target/`, `trim-paths`, custom profiles. | JSON messages equal Cargo's in kind, order and fields on corpus M, apart from listed exceptions. | Document the difference and use R0. |
| **CLI.08** (G3) Native unit graph for locked workspaces | Feature resolution, profile and target selection for an existing lock file, compared with Cargo. Anything that would change the lock file still goes to Cargo. | For all corpora and 1,000 generated workspaces, the graph equals Cargo's. | Keep the stored graph from Cargo. |
| **CLI.09** (G1) `frc doctor` | Checks of toolchain pin, sandbox, linker, start files, disk space, huge pages, store health and permissions, each with an exact command to fix it. | Each check has a test in which it fails, and its advice is correct on a clean machine. | Plain error messages. |
| **CLI.10** (G2) `frc check` and `frc build` with frc's own front end | The session that runs Scalpel, Marionette, Cortex, Custody and lowering over the whole graph. At R2 it runs beside Igor: `frc check` shows frc's answer as provisional, the exit code waits for `rustc`, and `frc build` ships `rustc`'s bodies. At R3 it runs alone. A crate reaches R3 only through `registries/features.toml`. Tests may load a ledger of their own, and a program built that way is marked as unqualified and is not written to `target/`. | Corpus M runs at R2 with every stage compared, and every difference is fixed or has a divergence row that only rejects more. | R1 stays the default, and frc's front end is released only as a faster provisional answer in `frc check`. |
| **AGT.03** (G1) Report bundles for internal errors | A bundle with versions, flags, the smallest set of inputs, both answers, stage and seed, and a command that replays it. Source is included only after asking. Nothing is sent. | Replaying a bundle on a second machine shows the same failure. | Print the location of the trace. |

---

## 21. Agent Interface and Observability

- `--json` on every command: one envelope with status, artifacts, diagnostics, timings, reuse and rung per crate. `--format toon` gives the same in fewer tokens.
- `frc mcp` exposes `check`, `build`, `test`, `why` and `store` through fastmcp_rust.
- Each build appends one record to the history, a plain append-only file in the store directory. `frc why --history` answers questions such as "which crate's outline grew this week".
- `frc top` shows lanes, the chain and reuse live.
- `--trace <file>` writes the complete task record in the Chrome trace format.
- Errors say what to do next. A fallback names the feature class, its bead, and the time it cost.

Nothing is sent anywhere. There is no telemetry.

**Work items**

| Task | Deliverable | Accepted when (first criterion) | If it fails |
|---|---|---|---|
| **AGT.01** (G1) JSON envelope, exit codes, `frc why` | One envelope for all commands, stable exit codes, and `frc why` for time, reuse and rung. | Negative: the schema is versioned, and a change without a new version fails a check. | None needed. |
| **AGT.02** (G3) MCP server and `frc top` | `check`, `build`, `test`, `why` and `store` as tools through fastmcp_rust on asupersync, progress and cancellation, and a live view of lanes, chain and reuse. | Negative: cancelling a request stops its build and leaves nothing running. | The command line with `--json`. |

---

# Part VI — Engineering

## 22. Inquest: Verification

### 22.1 What has to be shown

A fast compiler that is sometimes wrong is worth nothing. Two errors matter most, and they need different evidence:

- **Wrong acceptance.** frc accepts a program `rustc` rejects. A borrow error that slips through is a memory-safety hole in someone else's program.
- **Miscompilation.** The program is legal and the machine code does something else.

A wrong rejection is a nuisance, because Igor gives the final verdict on rejected crates (§20.4). A stale reuse is one of the first two in disguise.

### 22.2 The ladder

A stronger rung never excuses a weaker one, and results are never promoted from one rung to another. Every check has three outcomes: passed, failed, **did not run**. Only the first is green.

| Rung | What runs | What it can show |
|---|---|---|
| **V0 Static** | Lints, unsafe ledger, registry checks, dependency edges | Rules of the workspace hold |
| **V1 Unit and property** | Each crate alone | Local contracts |
| **V2 Stage differential** | Each stage against Igor's export for the same crate: tokens, resolutions, types, adjustments, chosen methods, closure captures, drop order, borrow verdict, layouts, constants, instances | The first stage at which frc and `rustc` differ |
| **V3 Schedules and crashes** | asupersync's lab is the main tool: sessions, processes, cancellation, seals and store publication under seeded schedules, with crash injection. The compute lane's few atomic operations are model-checked with `loom`, the way asupersync's own `loom-tests` feature checks its scheduler. Whole builds also run under a seeded permutation of task order. | Determinism, no deadlock, no lost task, no torn store |
| **V4 Conformance** | The `rustc` `tests/ui` suite, run-pass suites, the standard library's own tests | Breadth of the language, including programs that must fail |
| **V5 Corpora** | Popular crates: build, run their tests, compare with `rustc`'s build of the same commit | Real programs |
| **V6 Generated programs** | Grammar and type-directed generators, mutation of accepted programs, back-end fuzzing | What nobody thought to write |
| **V7 Proof** | Exhaustive small-width checks of rewrite rules, the Custody filter theorem, the store's publication model | Statements over all inputs, within stated bounds |
| **V8 Self-use** | frc builds frc, then the suite | Daily exposure |

**V2 says nothing about the back end at R1.** There Igor supplies the front end, so comparing with Igor is circular. R1 rests on V5 and on running frc's output against LLVM's output for the same MIR (`INQ.11`).

**Every oracle must catch a seeded defect** before it counts. The seeded defects live beside the oracle and run with it.

### 22.3 Pass lists and denominators

`tests/ui` contains tests for unstable features, internal attributes and exact error text. Each test is assigned to feature classes (Appendix A). Reports always show passed, failed, not run and out of scope, against the full total. A regression is a gate failure. Lists are never edited to make a gate pass.

### 22.4 Promotion of a feature class

`absent → shadowed → qualified`. To reach *qualified*, a class needs all of:

1. Every `tests/ui` test of the class agrees with `rustc` on acceptance, and on the error code for rejections.
2. No unexplained V2 difference on the corpora for bodies that use the class, and corpus programs built with `--front-end=frc` pass their own tests.
3. At least 1,000 mutated or generated rejecting programs for the class, with full agreement. For Custody classes, 100,000.
4. A shadow period: 30 consecutive days, or 1 million distinct bodies, without a wrong acceptance or a difference in meaning.
5. The seeded defects for the class are all caught.
6. Interactions are covered. A crate reaches R3 only if every pair of classes that occurs together in one of its bodies has been compared in at least 100 other bodies without a difference. Errors like to hide where two features meet.

**What agreement means at R2.** An equal verdict does not show equal meaning. Both front ends can accept a program and still choose different methods, captures or drop orders. So at R2 the program is built from `rustc`'s bodies, exported by Igor. frc's front end runs beside it, and its results are compared stage by stage (V2). They serve as evidence and as early diagnostics, and nothing built from them is shipped. This costs little, because R2 waits for `rustc` in any case. The same holds for macros and build scripts: an unqualified host program could hand both front ends the same wrong input, and they would agree on it. Test builds may use `--front-end=frc`, and their summary says *unqualified*.

**Lints decide acceptance.** Under `#![deny(warnings)]` or `-D warnings`, a lint that frc does not implement makes it accept a program `rustc` rejects. So a local crate cannot reach R3 until F-47 is qualified for every lint that is on at its lint level. *Local* means every crate from a path, inside the workspace or not: Cargo caps lints only for registry and git packages `[OBSERVED: cargo src/compiler/mod.rs, src/compiler/unit.rs, 2026-12-27]`. Dependencies can get there earlier, because Cargo passes `--cap-lints allow` for them.

The counts in items 3 and 4 are `[TARGET]` and may be raised, not lowered. Any wrong acceptance or miscompile returns the class to *shadowed* at once and restarts its shadow period.

### 22.5 Checking the back ends

- **Linker before generator:** a test-only front, `frc-ld`, takes the command line that `rustc` gives its linker. With it, Suture links whole corpora from `rustc`'s own objects, and their tests run, before frc generates any code (`SUT.03`). A failure there is the linker's. A later failure with frc's own code is most likely the generator's.
- **Encoders:** every generated encoding is decoded by an independent disassembler and compared. The pinned toolchain's `llvm-objdump` serves in tests only.
- **Register allocation:** a checker replays each function symbolically and verifies that every use reads the value that was assigned. Always on in tests, sampled in release builds of frc.
- **Differential execution:** the same Sinew runs through the interpreter (§13), Reflex and Brawn. Results and side effects must match.
- **ABI:** generated C and Rust signatures are called in both directions against the platform compiler, using the `abi-cafe` suite and our own generator.
- **Target features:** the IR verifier rejects inlining unless the callee's target features are a subset of the caller's. Otherwise a vector instruction can escape its run-time check and crash on an older CPU.
- **Bisection:** one program can mix functions compiled by frc and by `rustc`, chosen by number, so a miscompiled function among 20,000 is found in about 15 builds. Each optimizer pass can also be stopped after its *n*-th change.
- **Undefined behaviour:** generated programs avoid it, checked by Miri on a sample. Otherwise a difference proves nothing.

### 22.6 Checking reuse

`FRC-INV-02` says that equal observed facts give equal results. Three tests attack it:

1. **Unobserved mutation.** Change something in the crate graph that a task did not record, rerun the task, and require the same bytes.
2. **Edit replay.** Walk real commit histories. After each commit, compare the incremental result with a build from an empty store.
3. **Audit in production** (§8.6).

### 22.7 Reproducing `rustc` where it is wrong

`rustc` has known soundness bugs. frc follows the pinned `rustc` in what it accepts, including those, unless a row in `registries/divergences.toml` says otherwise. A divergence may only reject more. Each one names the upstream issue.

### 22.8 Bootstrapping

frc is built by the pinned `rustc`, giving compiler A. A builds frc, giving B. B builds frc, giving C. B and C must be byte-identical. A and B must produce identical output on the corpora. This runs from G3 on.

### 22.9 Failure modes

| Failure | Response |
|---|---|
| A wrong acceptance is found in a released version | Demote the class, publish the affected versions and the pattern, ship a check that finds affected bodies in local stores |
| Igor and frc disagree, and `rustc` looks wrong | Follow `rustc`. File upstream. Record it. |
| An oracle finds nothing for months | Reseed defects. If they are not caught, everything since the last catch is unverified. |

---

## 23. Performance

### 23.1 Rules for an admissible number

1. **The incumbent runs live:** `cargo` with the newest nightly, on the same machine, in the same run, interleaved with frc.
2. **Two incumbents.** *Default* is `cargo build` as shipped. Since `nightly-2026-11-14` that includes the parallel front end with 2 threads `[REPORTED: Rust blog, 2026-11-16]`. *Tuned* is the fastest correct configuration we can find for that lane, for example `--jobs-frontend=8`, the Cranelift back end for dev and the fastest available linker. The same post reports mean leaf-crate gains at 8 threads of 44% for check, 36% for debug and 28% for optimized builds, so the tuned arm is a much stronger opponent. Results are published against both. A headline names which one it used.
3. **Same work:** same source commit, features, target, profile, debug-information level and codegen CPU. The resulting program must pass its own tests.
4. **At least six ABBA blocks,** a stopping rule fixed in advance, a median ratio with a confidence interval.
5. **An A/A control.** Each arm against itself must give a ratio whose interval lies within 2% of 1. Otherwise the run is void.
6. **Recorded facts:** machine, load, governor, observed thread count, peak memory, store state, digests of both compilers reported by the binaries themselves.
7. **Store state is part of the lane.** An empty store is created for each cold run and proven empty.
8. **Everything in the corpus is reported,** including programs where frc loses or falls back to Igor. The mean is geometric over all of them.
9. **Our own before and after** is maintenance and is never reported as a win.

### 23.2 Lanes

**Corpora.** S: single crates and small tools. M: 50 to 150 crates. L: 300 or more crates or over 500,000 lines. Commits and lock files are fixed in `registries/corpora.toml`: ripgrep, fd and hyperfine for S, eza and just for M, nushell and asupersync for L.

**The held-out set** is used only at gates, so that nobody can tune for it. It is not listed anywhere. Each gate draws it: the candidates are the programs in Homebrew's public index that need Rust to build, have a `Cargo.lock`, are not in the corpora and do not belong to the suite. They are ordered by the SHA-256 digest of the frc commit under test followed by the program's name. The first five that `cargo` builds with the pinned nightly on both tier 1 machines are the set. The report names every program passed over, with `cargo`'s error. *Rejected:* a secret list published as a digest. Agents share disks and transcripts, so it would not stay secret.

| Lane | What is timed | Target against default `[TARGET]` |
|---|---|---|
| **P1 cold release** | Empty store, `build --release`, corpus L | ≥ 45×, stretch 50 to 100× |
| **P2 cold dev** | Empty store, `build`, corpus L | ≥ 40×, stretch 50× |
| **P3 cold check** | Empty store, `check`, corpus L | ≥ 30×, stretch 40× |
| **P4 body edit** | One function body changed in a middle crate, dev, runnable output. Reported separately for plain functions and for functions under an attribute macro, where the macro must run again | ≥ 50×, and an absolute bound per corpus: 30 ms on S, 60 ms on M, 100 ms on L. The bounds are provisional until `BAS.03` measures what `cargo` needs. |
| **P5 signature edit** | A public signature changed in a crate with many dependents | ≥ 30× |
| **P6 second checkout** | Store filled by another worktree of the same repository | ≥ 100× |
| **P7 test build** | All test executables of a workspace | ≥ 50× |
| **P8 run time** | Speed of release programs against LLVM `-O3` | ≤ 1.10 geometric mean, ≤ 1.35 worst |
| **P9 size and memory** | Output size, peak memory of the build | ≤ 1.15× size, ≤ 1× the summed peak of `cargo` |
| **P10 scaling** | P1 and P2 at 1, 2, 4 … all cores | efficiency ≥ 0.55 at 64 cores |

**Foreign work.** Some builds spend much of their time in a C compiler started by a build script, for example on SQLite. No Rust compiler can remove that from a cold build. So each project's report gives its *foreign floor*: the critical chain with all Rust work set to zero, counting only programs that frc cannot replace. Small build scripts matter too. Many only ask `rustc` what it supports, and on a small project a few such process starts can use up the whole 50× budget. frc must answer these probes itself, and they then no longer count as foreign. P1 to P3 are reported both as total time and with foreign compilers subtracted from both sides, always together. The targets of P1, P2, P3 and P7 apply to projects whose floor is at most 1/100 of `cargo`'s wall time. The geometric mean over **all** projects is always published beside it, and no headline omits the condition.

**Outside estimates.** Two independent reviewers of this design, both different models from the authors, doubt the cold targets `[REPORTED: reviews, 2026-12-26 and 2026-12-27]`. The first estimates, against an idle machine with a tuned nightly, 15 to 30× for a cold release build of a pure-Rust project such as ripgrep, 10 to 25× for a cold dev build, and 1.4 to 12× for projects with much C code or many procedural macros. The second would fund an experiment on 50× for selected Rust-heavy programs but would not promise 50× for complex Cargo projects, and finds cold dev harder than cold release. Both consider 50× realistic for body edits. These are estimates, as is our own model in §0.5. The spikes and the lanes decide, and G0 may lower the targets. K7 met its threshold for type checking of bodies, which is 17 to 28% of a `check` build (§0.8). That is no evidence for P3 as a whole.

**The cold targets came down on 2026-12-28.** P1 to P3 were 50×, 50× and 40×. K8 said in advance that a factor below 7 lowers them, and it found 5.7 to 6.6. §0.8 has the sum behind the new numbers. K10 missed its threshold of 5.7 by 2% later that day. With its factor in the same sum the rounded targets do not change. The chain (R-01) keeps the budget of a 50× build, because that budget does not depend on K8.

**The standard-library image.** `rustc` ships `std` prebuilt, and so does frc (DEC-16). Ours also holds machine code for common generic instances, which `rustc`'s does not. That goes further than `rustc`, so P1 and P2 are also published with those instances disabled. Lanes that use prebuilt images of other crates are separate and labelled.

### 23.3 Budget gates

Every unit cost in the §0.5 model is a gate on its own, measured per core on corpus L: lexing 1 GB/s, full parsing 5 M lines/s, checking 0.4 M lines/s, borrow checking 1.2 M lines/s, dev code generation 60 µs per instance, release 1.2 ms per function, final write 50 ms per 100 MB on 36 cores. A subsystem that misses its number by more than 2× triggers a redesign decision, recorded in `docs/NEGATIVE_EVIDENCE.md`.

The model itself is checked. If measured unit costs are met and total time is not, the model is wrong and is corrected first.

### 23.4 Quiet hosts

Both development machines normally run heavy agent loads. A timing run needs a host that its owner has cleared for it (`OQ-14`). Other processes must use under 5% of all cores before the start and during every timed run. The harness measures their share as the CPU time that the whole host spent during a run without the CPU time of the build itself. A load average would not do: it lags behind, and it counts our own build. An experiment that loses quiet ends, and that is reported as *did not run*. Exploration may use CPU time and instruction counts on a busy host. Such numbers guide work and support no claim.

### 23.5 Order of attack

Profile the whole build. Take the largest term in W, C or 1/η. Work on that. Our worst ratio is a better guide than our best.

---

## 24. Advanced Techniques, Selected and Rejected

Drawn from the graveyard corpus and the artifact catalogue. The score is (impact × confidence × reuse) / (effort × friction), each from 1 to 5. **These scores are judgements made before any profile exists.** Each is revisited when `BAS.03` lands. Nothing is built until a profile shows the cost it addresses.

### 24.1 Selected

| Technique | Where | Score | Fallback if it fails |
|---|---|---|---|
| Work and span accounting with Graham's bound | Spark (§6.7) | 2·5·4 / 1·1 = 40 | none needed, reporting only |
| Discrimination index over impl heads | Cortex (§11.2) | 4·4·3 / 2·1 = 24 | linear scan of the trait's impls |
| Anytime-valid audit of reuse | Morgue (§8.6) | 3·4·4 / 2·1 = 24 | fixed-size audit |
| Union-find with rollback | Cortex (§11.3) | 3·5·3 / 2·1 = 22.5 | snapshot by copy |
| One compilation per class of equal bodies | Sinew (§15.4) | 3·5·3 / 2·1 = 22.5 | compile each instance |
| Optimize generics before instantiation | Sinew (§15.3) | 5·4·4 / 4·1 = 20 | instantiate first |
| Observation traces | Morgue (§8) | 5·4·5 / 4·2 = 12.5 | hash all inputs that could be read |
| Minimal perfect hash for the store's base index | Morgue (§8.5) | 2·4·3 / 2·1 = 12 | open addressing |
| Macro matchers as automata | Scalpel (§9.4) | 3·4·2 / 3·1 = 8 | try arms in order |
| Bounded acyclic e-graph | Brawn (§17.3) | 4·4·3 / 4·2 = 6 | ordinary value numbering |
| Offline search for rewrite rules | Brawn (§17.4) | 2·3·3 / 4·2 = 2.25 | hand-written rules |

### 24.2 Two that need their mathematics stated

**The audit bound.** Suppose each reused object is wrong with unknown probability *p*, and the audit picks objects uniformly at random. To test the hypothesis *p ≥ p₀*, start with evidence 1 and multiply by 1/(1 − p₀) for each clean sample. Under the hypothesis this is a non-negative supermartingale, so by Ville's inequality it reaches 1/α with probability at most α, however often one looks. With α = 0.05, about 3.0 million clean samples are needed to support *p* < 10⁻⁶. One mismatch ends the test and the build. The bound speaks about the objects actually sampled from, and about nothing else.

**The scheduling bound.** Any greedy schedule finishes within W/p + (1 − 1/p)·C, and none can beat max(W/p, C). Spark reports both with the measured time. If the measured time is near the lower bound, only a smaller W or C can help.

### 24.3 Rejected for now

| Technique | Why |
|---|---|
| Equality saturation in normal builds | Unbounded time. Kept for `frc anneal`. |
| Sharing instances with equal observations | K2: comparing finished bodies finds more, with less machinery (§15.4). Reopen if `SNW.05` finds that lowering the merged instances costs much. |
| Conformal prediction of task costs | Score 1.0. Largest-first with token counts is probably enough. Reopen if η stays under 0.5. |
| Self-adjusting computation for the whole compiler | Tracks every read. DEC-06 records once per task. |
| Learned index structures | A perfect hash is already one or two cache misses. |
| `io_uring` for reading sources | Score 1.3. Reads come from the page cache. Reopen on evidence from a cold cache. |
| GPU lexing or parsing | Lexing is under 1% of the model's work. |
| Erasure coding of store objects | Objects can be recomputed. |

---

## 25. Workspace, Dependencies, Provenance

### 25.1 Crates

| Crate | Contents |
|---|---|
| `frc-base` | Handles, the interner, stable hashing, spans, errors |
| `frc-spark` | Task pool, seals, sessions |
| `frc-morgue` | Store, traces, audit |
| `frc-scalpel` | Lexer, parser, expansion, names |
| `frc-marionette`, `frc-marionette-host` | Macro and build-script host, client and server |
| `frc-cortex` | Types, traits, inference, patterns, layout |
| `frc-custody` | Borrow checking |
| `frc-sinew` | IR, interpreter, instantiation |
| `frc-reflex`, `frc-brawn`, `frc-isa` | Code generators and encoders |
| `frc-suture` | Executable formats and layout |
| `frc-cargo` | Manifests, unit graph, `rustc` command line |
| `frc-cli` | The `frc` executable |
| `frc-igor` | The rustc bridge, built separately with `rustc-dev` |
| `frc-export` | The format of Igor's exports: records, reader, writer, checks and a text form |
| `frc-inquest` | Oracles and generators. The benchmark harness is a script, `scripts/baseline/compare_builds.py`: it runs one build at a time, and what a process used is known only to `wait4`, which the standard library of Rust does not offer. |

No ordinary crate may depend on `frc-igor`. They share only the data format that `frc-export` declares.

### 25.2 Boundary crates

`unsafe` is allowed only here. Each crate has a row in `registries/unsafe.toml`, and each site a `// SAFETY:` note next to it, which clippy demands. `frc-unsafe-sync` (work-stealing deques, until they move to asupersync under UCR-01), `frc-unsafe-arena` (typed arenas), `frc-unsafe-map` (mapped files), `frc-unsafe-simd` (scanning kernels), `frc-unsafe-exec` (executable pages), `frc-unsafe-sys` (shared memory, sandbox set-up, core topology). Each has a safe or scalar substitute for tests, and Miri runs on every path it supports.

### 25.3 Dependencies

Allowed: `core`, `alloc`, `std`, suite crates at the commits in `constellation.lock`, and registered ports. Any other crate needs a row in `registries/deps.toml` with a reason and an exit plan. Tokio is never admitted.

`scripts/registry_check.py` compares the manifests and lock files with these two registries, and every dated nightly with the pin. A registry exists from the day something reads it, so `divergences.toml` and `features.toml` come with the task that needs them first.

Two rows are proposed from the start. `loom` is for tests only; asupersync already uses it. `ra-ap-rustc_next_trait_solver` and its companion crates are pinned snapshots of `rustc`'s trait solver on crates.io, under MIT or Apache-2.0, for shadow mode while our port matures. Its exit is `CTX.02` reaching *qualified*.

### 25.4 Provenance and licences

`rustc` is available under MIT or Apache-2.0. ftlc is MIT. Ported files keep their notices and get a row in `registries/provenance.toml`: upstream path, commit, licence, what changed. `NOTICE` is generated from that registry. The file itself names the upstream file and the commit, and `scripts/registry_check.py` refuses a file that names one without having a row, a row without a file, a licence that we may not use, and a `NOTICE` that does not agree. It finds only what a file says about itself: whether a file that names nothing follows somebody's code is a question for reviews. Until `OQ-01` has an answer, the default of §28 holds. Our own work carries the FrankenOS licence, MIT with a rider. How the rider and the ported files are presented together is for the owner (`OQ-01`).

### 25.5 Moving the pin

One task: change the toolchain, rebuild Igor, run V2 and V4, port what changed, rebuild the standard-library image. All feature classes touched by a difference go back to *shadowed*. Planned monthly. `rustc`'s own changes since the last pin are read first.

### 25.6 Checks and releases

`scripts/check.py` exports a commit, or what is staged, and runs every lane there with the three outcomes of §22.2. Releases are built with `dsr`. GitHub Actions are never used (DEC-20).

### 25.7 asupersync first

**Rule (owner, 2026-12-27): wherever there is a choice and it is a logical one, frc uses asupersync.** An exception needs a row in `registries/deps.toml` with the reason and a measurement.

| Need | What frc uses |
|---|---|
| Sessions, ownership of work, shutdown | Regions. Closing a session region proves nothing is left running. |
| Cancellation, deadlines, core and memory limits | `Cx`, checkpoints and budgets |
| Build scripts, macro hosts, Igor, the system linker | asupersync child processes owned by the session |
| Reading and watching files, timers, channels | asupersync I/O, time and channels |
| `frc watch`, `frc mcp`, sharing between machines | asupersync services, fastmcp_rust, ATP |
| Compile tasks on every core | The compute lane below, inside `Cx::scoped_cpu` |
| Schedule exploration and replay | The lab runtime |

**The compute lane.** asupersync has scoped CPU threads with cancellation, budgets and runtime-wide admission (`src/cx/scoped_cpu.rs`) `[OBSERVED]`. It has no pool for a million small tasks. Its own benchmark puts spawning and joining one task at 4.4 to 10.7 µs `[REPORTED]`, which would add 7 to 18% to a 60 µs dev instance. So Spark's task pool is designed as an addition to asupersync, on top of `Cx::scoped_cpu`, and is offered upstream as **UCR-01**. Until it is accepted, the same code lives in `frc-spark` and runs inside one `Cx::scoped_cpu` call per session. Compile code sees only the asupersync types, so the move changes no caller.

If upstream declines, the code stays in `frc-spark` with the same interface. Nothing else depends on the answer.

---

## 26. Gates and Task Graph

### 26.1 How to read this

A gate is passed when all its criteria are, with evidence on the committed tree. Sizes: S up to a few days of one agent, M one to two weeks, L several weeks, XL to be split before it starts. They are estimates of relative effort only.

### 26.2 Gates

**G0, Numbers.** The plan's assumptions are tested before the compiler is built.
1. Baselines exist for all lanes on both machines under §23.1.
2. The ten spikes of §26.3 have results, and each affected bet is confirmed, changed or dropped.
3. `scripts/check.py` runs, and the registries have readers.

**G1, Complete.** Every program builds.
1. Any Cargo project that builds with the pinned nightly builds with `frc`, at R0 or R1.
2. R1 programs in corpora S and M pass their own tests on both tier 1 targets.
3. Output is identical at every thread count.
4. Ratios are recorded and not gated. R1 speeds up only code generation and linking, and until `CLI.11` only in dev builds (§5.4). Its ceiling on a project is the build's cost divided by the cost of `check`. `BAS.03` measures that ratio, and any text announcing G1 must quote it.

**G2, Own front end.** frc checks real crates itself, in shadow.
1. Outline, inference and borrow checking run on corpus M with no unexplained V2 difference.
2. The outline of corpus L seals within 200 ms on 64 cores, excluding procedural macros.
3. Bodies are reused across checkouts. Edit replay finds no stale result.

**G3, Trusted.** The common language is qualified.
1. `core`, `alloc` and `std` build at R3.
2. At least 90% of bodies in corpus L are in crates at R3. Local crates, which means all crates from a path, count only once the lint class F-47 is qualified for them (§22.4).
3. Lanes P2, P3, P4 and P7 meet their targets.
4. The bootstrap of §22.8 is byte-identical.

**G4, Optimized.** Lanes P1, P8, P9 and P10 meet their targets. Release output is recommended for real use. Version 1.0.

**G5, Fleet.** Sharing between machines, `frc anneal`, `frc watch` at scale, Reflex in other suite projects, FrankenOS as a target.

### 26.3 Spikes

| Spike | Question | Threshold | If it fails |
|---|---|---|---|
| **K1 critical chain** | From `rustc` self-profiles of corpus L: how much time is outline, bodies, back end, link, macros? What is the longest chain of outlines, as `rustc` runs them? | `rustc`'s own outline chain ≤ 1/25 of `cargo` wall time. A 50× build has 1/50 in total, so ours must then come in at ≤ 1/100 (R-01). Separately: the foreign floor of each project, the longest single body and function, and the largest call cycle | Redesign the outline split, then reconsider B1. **Missed, see below.** |
| **K2 independence** | How many bodies keep the *may-declare* bit? How many are input to an attribute macro, and so wait on that macro before S1? How much instance work repeats exactly, and how much more could be shared? | ≤ 5% of bodies flagged, attribute macros counted separately. Sharing by observation saves ≥ 10% of instance CPU time **beyond** exact duplicates (R-04). Exact duplicates are removed in any case and do not count here. | Expand flagged bodies early, or drop sharing by observation. **Answered, see below.** |
| **K3 interner** | Replay a recorded type trace at 1 to 64 workers. `rustc` has no hook in its interner, so the trace is made from Igor's exports: all types of all recorded bodies, and all types of generic bodies again for each instance. It has no inference types, which never reach the shared table | ≥ 40× at 64 | Per-crate tables with translation |
| **K4 writing** | Lay out, copy, hash and sign 100 MB on both systems | ≤ 50 ms on 36 cores | Smaller pages of work, `pwrite`, or in-place patching only |
| **K5 emission** | Emit machine code for 10,000 real MIR bodies through a minimal Reflex | ≥ 8× LLVM `-O0` per core (R-03) | Cranelift as an interim generator while Reflex is redesigned. **Met on x86-64 at 10.8×, see below.** For AArch64 the code is right in every program that ran under qemu, and its speed is not measured. |
| **K6 trait goals** | Replay about 10,000 real trait goals through the solver snapshot and through our fast table. What share does the table answer, and what does the rest cost? | Together within the inference budget of §23.3 | Redesign the tables around the solver before `CTX.02` starts. **Missed, see below.** |
| **K7 front-end cost** | Check real bodies from `regex-automata`, `serde_core` and one async crate with a minimal version of our design, with outlines supplied by Igor. How much CPU time does it need next to `rustc` for the same bodies, and what does the missing part probably cost? | ≥ 7× less CPU time than `rustc`, the factor §0.8 needs, on bodies where both reach the same types | Lower the cold targets P1 to P3 at G0. The edit and reuse lanes stay. **Met for type checking of bodies, on a busy host: 9.2× on ripgrep. It said 8 to 12× before the prototype refused wrong bodies, see §0.8.** |
| **K8 borrow checking** | 72 to 77% of `rustc`'s borrow checking collects region constraints. How cheap does that become with slots and plans (§12.10)? Which share of bodies does tier 1 accept, and which tier 2? | ≥ 7× less CPU time than `rustc`'s `mir_borrowck` for the same bodies, with the cost of new plans included. No loan that `rustc` keeps alive at a point may be missing there | Take `rustc`'s cost for this part into the budget, and lower the cold targets P1 to P3 at G0. **Missed at 5.7 to 6.6×, see below.** |
| **K9 names** | What does it cost to read a crate's files as far as its items, with every body skipped in one step? Scalpel's lexer and item skeletons run on each file that `rustc` loads, in Igor, next to `rustc`'s own lexer and parser in the same process | ≥ 28× less CPU time than `rustc`'s `parse_crate` and `expand_crate` for the same crates, in the first round and in the fastest, on every project of K1, and only if tokens and items equal `rustc`'s on every file that `rustc` accepts. That is a quarter of what a factor of 7 leaves. The rest is for macro calls at module level and for imports | Names have to be closed by module from the start (§5.3, §9.10). **Missed, see below.** |
| **K10 items and bodies** (`CTX.19`) | What do the parts cost that no spike has measured? First, from written types to signatures, and the checks of items: well-formedness, `impl` items against their trait, overlap. Second, from a type-checked body to MIR, with patterns checked. Cortex's tables and solver do both for real crates, with names resolved by Igor | ≥ 5.7× less CPU time than the queries of `rustc` that do the same, for both parts together, and only for items and bodies where the results are equal. That is what the targets of §23.2 assume for this part (§0.8) | The targets P1 to P3 come down again, with the measured factor in the table of §0.8. **Missed by 2%, see below.** The rounded targets stay as they are |

K1 and K2 need only `rustc` and its exports, so they start first.

**K2 is answered** `[OBSERVED]`. The scripts are `count_declaring_bodies.py` and `count_shared_code.py` in `scripts/baseline/`, and the corpora are those of `registries/corpora.toml`.

*Bodies that may declare something.* The rule of §9.5, applied to every function body as written in all crates of a `cargo check` build, and then compared with what `rustc` made of it:

| Project | Crates | Bodies | May declare: bodies / tokens | Input to an attribute macro: bodies | Declare something visible outside | Judged clear, and wrong | Equal to an earlier body up to names: bodies / tokens, after expansion |
|---|---|---|---|---|---|---|---|
| ripgrep | 51 | 9,842 | 0.47 / 2.59% | 0.15% | 0 | 0 | 54.9 / 32.0% |
| fd | 67 | 12,810 | 0.80 / 3.62% | 0 | 0 | 0 | 58.0 / 33.7% |
| hyperfine | 111 | 11,322 | 1.64 / 7.39% | 0 | 0.05% | 0 | 68.8 / 41.1% |
| eza | 123 | 21,125 | 1.93 / 7.54% | 0 | 0 | 0 | 64.1 / 37.1% |
| just | 121 | 19,313 | 1.60 / 7.03% | 0 | 0 | 0 | 61.4 / 31.5% |
| nushell | 716 | 132,015 | 1.58 / 5.53% | 0.08% | under 0.01% | 0 | 64.0 / 32.8% |
| asupersync | 153 | 61,178 | 0.66 / 2.68% | 0.08% | 0 | 0 | 56.9 / 29.8% |

The threshold of 5% of bodies holds everywhere. Flagged bodies are longer than others, so by tokens the share reaches 7.5%. Twelve bodies in hyperfine could not be compared, because a macro outside of any body produces them. A crate that Cargo builds twice is counted once.

*Repeated generated code.* The IR that `rustc` hands to LLVM, weighed by instructions. Dependencies and the project are counted, build scripts and procedural macros are not. The last three columns are shares of what is left after exact repeats:

| Build | Functions | Instructions | Exact repeats | Same generic function, equal code | Any equal code (§15.4) | One body for many layouts as well (§15.9), upper bound |
|---|---|---|---|---|---|---|
| ripgrep, release | 24,895 | 1.01 M | 16.8% | 6.8% | 8.8% | 19.2% |
| fd, release | 27,199 | 1.08 M | 19.0% | 5.0% | 7.3% | 16.5% |
| hyperfine, release | 14,049 | 0.54 M | 16.6% | 4.8% | 9.1% | 17.7% |
| eza, release | 27,487 | 1.17 M | 15.5% | 6.0% | 18.9% | 24.2% |
| just, release | 46,386 | 2.48 M | 22.2% | 10.2% | 11.9% | 28.3% |
| nushell, release | 507,405 | 22.59 M | 25.9% | 7.8% | 12.1% | 23.9% |
| asupersync, release | 252,311 | 12.80 M | 1.8% | 15.5% | 19.8% | 37.2% |
| ripgrep, dev | 31,785 | 0.75 M | 8.2% | 10.0% | 12.9% | 26.4% |
| just, dev | 61,915 | 1.69 M | 7.6% | 17.1% | 19.8% | 35.5% |
| nushell, dev | 614,049 | 16.10 M | 9.4% | 12.9% | 18.2% | 30.6% |

Leaving out the members of call cycles costs at most 2.3 points (just, dev).

*What the counts are worth.* Tokens and instructions are not CPU time. In seven crates we removed the repeats that lie within the crate and measured the instructions that LLVM retired. It saved between 0.3 and 1.0 times the share of IR that was gone, 0.58 on average. The front-end shares have no such check yet. `CTX.15` makes it.

**K1 misses its threshold, and the seals have changed because of it** `[OBSERVED, busy host]`. `attribute_work.py` builds a project twice, once as usual and once with a self-profile of every `rustc` process, and adds up the chains along Cargo's graph. Seconds of CPU time on the chain. The first column has everything that Cargo waits for, the next three leave out build scripts and procedural macros:

| Build | Chain as Cargo runs it | Until the outline is done | Until signatures and impls are done | Until names are done | Half of a 50× budget |
|---|---|---|---|---|---|
| ripgrep, check | 12.7 | 3.8 | 1.65 | 0.84 | 0.13 |
| ripgrep, dev | 12.9 | 3.8 | 1.43 | 0.53 | 0.13 |
| ripgrep, release | 22.3 | 4.7 | 1.74 | 1.16 | 0.22 |
| eza, release | 34.7 | 6.8 | 2.18 | 1.10 | 0.35 |
| just, release | 31.9 | 4.9 | 1.76 | 0.88 | 0.32 |
| nushell, check | 113.7 | 27.8 | 11.83 | 6.95 | 1.14 |
| nushell, dev | 145.3 | 35.0 | 14.04 | 5.71 | 1.45 |
| asupersync, check | 913.1 | 289.6 | 122.7 | 54.4 | 9.13 |

*Why a busy host is enough for this answer.* The seconds are too long, but all columns of a row come from the same records and are too long together. `rustc`'s outline chain is 15 to 32% of the chain that Cargo waits for, and a build cannot be shorter than its chain. To meet the threshold of 4%, Cargo would have to need 4 to 8 times as long as its own chain on a machine with 64 cores. The last column assumes the hardest case, in which it needs only its chain. nushell in release did not finish within two hours. asupersync ran under the highest load, so its row compares with the others by shares only. Its release build did not run, because the disk was too full. `BAS.03` stays open until it has run on a quiet host.

*What it says about B1.* The bet holds, but it does not carry the target alone. If dependents wait for outlines and not for checked crates, the chain is 3 to 6 times shorter. If they wait for signatures and impls, 7 to 18 times. If they wait for names, 15 to 36 times. The rest has to come from cheaper work and from more than one core per crate. For names, the hardest case leaves a factor of 3 to 7 to find.

*What changes.*

1. **Signatures leave the seal** (§5.3). They are computed on demand, and only impl headers are complete at S2. S2 no longer waits for S2 of other crates.
2. **S1 closes by module** (§9.10). nu-protocol, rustix and nu-command hold 64% of nushell's chain, and one crate holds 98% of asupersync's. So cores inside of a crate matter more than further tricks between crates.
3. **Names need no bodies.** The largest part of the time until names are done, 40 to 85%, is `expand_crate`, in which `rustc` also parses and expands every function body. Scalpel leaves bodies for later (§9.5). The parser alone gains little by that, a fifth to a quarter of the time for tokens and tree (§9.3). The rest has to come from the macros in bodies, which `SCL.03` and `SCL.04` will show.

*Procedural macros and C code.* With build scripts and macros the outline chain of just grows from 4.9 to 16.9 s, and it runs through `proc-macro2`, `syn` and `serde_derive`. At least 71% of it is macros, so R-06 is real for a cold build without a store. In eza (18.0 s) and nushell (51.7 s) the chain runs through C libraries, of which 9.2 s and 47.1 s are the C compiler.

**K5 meets its threshold on x86-64** `[OBSERVED, busy host]`. `compare_generators.py` builds ripgrep and its libraries in the dev profile (panic = abort, no unwind tables, no debug information) with LLVM `-O0` and with Cranelift, and generates the same crates with Reflex from Igor's exports. Three blocks of six builds, 31,693 functions in 37 crates. For LLVM and Cranelift only the activities of code generation count, scaled to the CPU time of their process. For Reflex the whole process counts, including start, reading the export and writing the object file:

| Generator | CPU time, median (range) | Per function | Next to Reflex | First half of the runs against the second |
|---|---|---|---|---|
| LLVM `-O0` | 18.15 s (12.40 to 19.46) | 573 µs | 10.8× | 1.04 |
| Cranelift | 13.58 s (11.91 to 19.43) | 429 µs | 8.1× | 1.07 |
| Reflex | 1.68 s (1.46 to 1.91) | 53 µs | 1 | 1.12 |

Even LLVM's fastest run against Reflex's slowest gives 6.5×, and the medians differ by far more than any generator differs from itself. The exact factor waits for a quiet host.

*What Reflex's time is spent on.* In the best of five runs, generating code takes 5.3 µs per function and decoding the export about twice that. The rest is process start, layout and output. frc will have the bodies in memory, so the decoding does not come back.

*The code is right, and it is larger and slower.* A `rg` whose functions all come from Reflex passes 386 of ripgrep's 386 integration tests. For the 22,301 library functions that all three generators made, Reflex needs 5.20 MB, LLVM 4.37 MB and Cranelift 4.49 MB. Searches run 1 to 3 times as long as with `rustc`'s dev code. So a second look at code quality is due before `RFX.02` is done, not after.

*What is missing.* Reflex skipped 14 functions and counts them: six take vectors of an unusual size as arguments, six are processor intrinsics such as byte shuffles, two are inline assembly. Unwinding, unwind tables and debug information were off for all three generators, but a normal dev build has them, and the numbers above do not say what they cost.

*Since then.* `RFX.05` has added vector arguments, unwinding, and debug information with files, lines and inlined functions, and Reflex now works inside of `cargo build`. In builds of ripgrep, just and eza with their tests, 328,662 functions, line tables raise the time per function from 95 to 107 µs. That includes Igor's export, it was one run of each on a busy host, and it says nothing about what LLVM pays for the same.

**K6 misses its budget, and the tables have changed because of it** `[OBSERVED, busy host]`. The plan was to replay dumped goals through a snapshot of the solver. It was simpler and better to ask inside of `rustc`: the pinned nightly already uses the new solver for everything, and Igor's phase `goals` sees each root goal of type checking after its evaluation. It asks the prototype of the table the same question and compares. `compare_goals.py` reads the records:

| | ripgrep and libraries | nushell and libraries |
|---|---|---|
| Crates / lines / bodies | 51 / 444,116 / 23,117 | 716 / 4,669,066 / 409,861 |
| Decided goals (per body) | 491,913 (21) | 10,674,279 (26) |
| of these well-formed / trait / projection | 49 / 45 / 4% | 50 / 44 / 4% |
| Trait goals that the table answers | 96.9% | 95.9% |
| Its answers that differ from `rustc`'s, of all distinct ones | 0 of 27,433 | 0 of 611,770 |
| All decided goals: table / repeats of a closed goal / rest | 44 / 50 / 6% | 42 / 51 / 6% |
| `rustc`'s solver, per body: first evaluations + cached answers | 45 + 11 = 57 µs | 77 + 15 = 92 µs |
| The rest of `rustc`'s type checking, per body | 174 µs | 212 µs |
| Solver per line. The budget for all of inference is 2,500 ns | 2,954 ns | 8,047 ns |

*Verdict: missed.* The table answers nearly all trait goals and saves only 28 and 18% of the solver's time, because the dear goals are others: the dearest hundredth takes 34 to 45% of the price of first evaluations. So even with a table that costs nothing, `rustc`'s solver needs 41 µs per body in ripgrep and 75 µs in nushell. The model allows 75 µs for all of inference. That would leave 34 and 0 µs for the rest, on which `rustc` spends 174 and 212. Counted per line, ripgrep (2,120 ns) stays just below the budget and nushell (6,568 ns) is 2.6 times above it. The lines here are source lines, and nushell has more derived code per line. A quiet host will give shorter times. It will not turn 0 µs into room for a type checker. All of this is about `rustc`'s solver with a table in front of it. K7 below shows what a solver on other data structures needs.

*What the redesign leaves* `[MODEL]`. Without the trait goals that the table answers, well-formedness and auto traits, 47 to 50% of the price of first evaluations remains. At `rustc`'s cost per goal that is 23 and 36 µs per body, and answers by id add 1 to 2 µs. The 35 µs of §11.9 come from there. `CTX.03` is accepted only if it stays below.

*What was not measured.* Two kinds of evaluations do not pass the place where Igor listens: the last check of a method candidate, and some normalizations. Their first evaluations are in the totals, their cached answers are not, which makes the solver's part too small. The clock around each cached answer makes it slightly too large. The first version of this table counted that clock in full, which added 4 to 5 µs per body to the solver. The numbers here are corrected. A goal is recorded after its evaluation. If that evaluation made a type known, the table was asked an easier question than `rustc`, and nobody has counted how often. With `rustc`'s own fast paths switched off, ripgrep has 721,684 decided goals, and the table answers 33,841 distinct ones without a difference. The control is a table that calls every shared reference `Send`. The comparison reports it.

*What changed.* Sharing by observation is replaced by the merge of equal bodies (§15.4), one body for many layouts comes second and has to prove itself (§15.9), and checking repeated bodies once is new (§11.8, `CTX.15`).

**K9 misses its threshold, and it is the lexer that misses it** `[OBSERVED, busy host]`. Each project was built three times with `cargo check -j 1`, and `compare_names.py` takes the smallest time of each compilation on both sides. The first round is what a process pays that reads every file once. The fastest of the later rounds finds the caches warm:

| Project | Source | `rustc` | Scalpel, first round | Fastest round | Lexing alone, first / fastest |
|---|---|---|---|---|---|
| ripgrep | 13.9 MB | 1,472 ms | 73 ms, **20.1×** | 54 ms, **27.3×** | 0.25 / 0.36 GB/s |
| just | 20.8 MB | 3,921 ms | 131 ms, 30.0× | 91 ms, 43.2× | 0.24 / 0.34 GB/s |
| eza | 24.9 MB | 4,045 ms | 135 ms, 30.0× | 107 ms, 37.9× | 0.28 / 0.35 GB/s |
| nushell | 157.8 MB | 25,494 ms | 907 ms, 28.1× | 682 ms, 37.4× | 0.26 / 0.34 GB/s |
| asupersync | 60.0 MB | 9,867 ms | 392 ms, **25.2×** | 307 ms, 32.2× | 0.23 / 0.28 GB/s |

*Verdict: missed*, by ripgrep in both rounds and by asupersync in the first. The other condition holds as far as it was tested: in 12,899 of 12,930 files tokens and items equal `rustc`'s, and no file was read differently. `rustc`'s parser rejects 2 files. The remaining 29 were made by build scripts and were gone when the comparison ran, so nothing was compared there.

*Where the time goes.* 66 to 75% is lexing, 22 to 29% is reading the files, and finding the items is 3 to 8%. Skipping bodies therefore works, and nothing is left to gain there. A lexer that kept its budget of 1 GB/s (§9.7) would bring every project to 45× or more in both rounds `[MODEL]`. The prototype is 3 to 4 times slower than that. It looks at eight bytes at a time and has no SIMD kernels. Whether these are enough is open: a token has 6 to 7 bytes on average and costs 16 to 25 ns in the fastest round, and 1 GB/s leaves 6 to 7 ns for it.

*What follows.* K1 has already closed S1 by module (§9.10), so this part of the consequence is in the design. It is now a condition for `SCL.04` and not an improvement for later. By §23.3 a miss of more than 2× also asks for a decision about the lexer: `SCL.01` is accepted only at its budget, measured with this comparison, and starts with the cost per token.

*What it does not show.* Expansion of macros at module level and imports are in `rustc`'s time and not in ours. 15 to 19% of the files call macros where items stand, and these calls are 2 to 5% of the bytes. `rustc`'s time includes the bodies that it parses and expands, and Scalpel has to pay for them later, when somebody asks for them.

**K8 misses its threshold, and the cold targets come down because of it** `[OBSERVED, busy host]`. Custody (`crates/frc-custody`) and `rustc`'s `mir_borrowck` check the same bodies in one process, Igor's phase `borrows`. `rustc` goes first and finds empty caches. Then both are repeated, and the fastest time counts:

| | ripgrep and libraries | asupersync and libraries |
|---|---|---|
| Crates / functions / bodies compared | 40 / 16,780 / 17,797 | 131 / 126,895 / 142,251 |
| Functions left out | 25 | 2,854 |
| Loans, all with the same ends as in `rustc` | 27,369 | 335,202 |
| Bodies without a conflict to look for / accepted by classes / by directions / by flow | 12,724 / 3,506 / 1,567 / 0 | 97,912 / 28,385 / 15,954 / 0 |
| `rustc`, empty caches, per body | 168.6 µs | 279.3 µs |
| Custody: checking / signatures / plans and other facts about types, per body | 8.7 / 7.2 / 13.3 µs | 12.4 / 9.6 / 20.5 µs |
| **`rustc` / Custody, empty caches** | **5.8×** | **6.6×** |
| Full caches on both sides, so checking alone | 8.7× | 9.7× |

*Verdict: missed.* The threshold was 7. Four more runs on ripgrep gave 5.7 to 5.8, and one on asupersync under three times the load gave 6.6. So here the load changes the times and hardly the factor, unlike in K7 (§0.8). Someone other than the author repeated both projects and found 5.7 and 6.4. These factors take the fastest of five rounds for Custody and the first for `rustc`. With Custody's first round they are 5.6 and 6.4. The model of §0.5 allows 25 µs per body for borrow checking, and Custody needs 29 and 42.

*The answers are right.* Neither checker accepts what the other rejects. For each loan the points where it ends are the same. In the 913 files of `tests/ui/borrowck` and `tests/ui/nll` that were compared, both accept 2,121 functions and reject 1,235, for conflicts, moves, regions and mutability. Another 223 were left out, most of them with hidden types. Every fact that is read off the types was also asked from `rustc`'s solver, with no difference. For 5 calls only the solver had no answer. A plan without its last pair is the planted fault, and both comparisons report it.

*What was left out,* on both sides: 2,339 coroutines, 215 functions with a hidden type of their own signature, 108 inline constants, 94 constants that `rustc` had already used up, 75 functions with inline assembly, and 48 others. So nothing here is about `async` bodies. Custody has the rules for coroutines since then. With them 143,985 of 146,703 functions are compared, and none differs. Left out are 2,437 functions that define a hidden type, which every `async fn` does, and 281 others. The times above are from before.

*What the factor leaves out.* Custody gets its bodies from `rustc`'s MIR. That conversion takes 31 to 47 µs per body and is not counted, because frc's own bodies will have this form from the start (K10 measures that). Facts that have nothing to do with regions, such as what a projection stands for, are not counted either: type checking already knows them. They would cost 5.9 µs per body, and with them the factors are 4.8 and 5.8. `rustc` also prepares messages and the lint for unused `mut` in its time. Of `rustc`'s first time on ripgrep, 3% goes into signatures and metadata of other crates that nobody had asked for before. Without that the factor is 5.4 where it was 5.6 in the same run.

*What follows.* P1 to P3 come down to 45×, 40× and 30× (§23.2), by the sum in §0.8. Most of the time is now in signatures and plans. Type checking has signatures in the same form and has already chosen the `impl` behind each plan, so `CTX.15` hands both over (§12.10). How much that saves is for `CUS.01` to measure, and until then it changes no target.

**K10 misses its threshold by 2 to 5%, and the targets stay where they are** `[OBSERVED, busy host]`. Igor's phases `items` and `built` run both halves next to `rustc` in the same process. `rustc` goes first and finds empty caches, and so do Cortex and Custody. Each project was built several times (8, 5 and 2 rounds), and the smallest time of each crate counts, on both sides alike:

| | ripgrep and libraries | just and libraries | asupersync and libraries |
|---|---|---|---|
| Items / the same as in `rustc` | 33,591 / 33,577 | 91,136 / 91,033 | 266,710 / 264,216 |
| Bodies / the same as in `rustc` | 24,178 / 23,120 | 59,533 / 53,899 | 175,884 / 162,088 |
| Items and bodies that differ | 0 | 0 | 0 |
| Items: `rustc` / Cortex | 944 / 187 ms, 5.1× | 2,712 / 542 ms, 5.0× | 13,331 / 1,673 ms, 8.0× |
| Bodies: `rustc` / Custody | 1,737 / 294 ms, 5.9× | 4,141 / 681 ms, 6.1× | 22,807 / 3,503 ms, 6.5× |
| **Both halves** | **5.6×** | **5.6×** | **7.0×** |

*Verdict: missed* on two of three projects. The threshold was 5.7 for both halves together. Three more runs on ripgrep gave 5.5 to 5.6, and 5.8 to 5.9 if Custody goes first. The load of the host was 15 to 40 on 64 cores.

*These factors are a little too good, and so is K8's.* Two things about how Igor was built had an influence, and the host had as well. The shipped `rustc` program brings jemalloc along, while Igor runs the same compiler with the allocator of glibc. And all spikes ran without link-time optimization, which the release profile of this repository has. So ripgrep was repeated with each combination, one run after the other on a quieter host with a load of 12 to 25. There `rustc` needed 877 ms for the items, and not 944:

| ripgrep and libraries | as published | glibc | jemalloc | LTO, glibc | **LTO, jemalloc** |
|---|---|---|---|---|---|
| Types of bodies (K7, threshold 7), wrong ones accepted | 10.5 to 15.9× | 10.6, 10.8× | 10.3, 10.2× | 11.0, 11.1× | 10.4 to 10.7× |
| Types of bodies, wrong ones refused | | | | | **9.1, 9.4, 9.2×** |
| Borrows (K8, threshold 7) | 5.8× | 5.5, 5.5× | 5.3, 5.3× | 5.8, 5.8× | **5.5, 5.5×** |
| Items and bodies (K10, threshold 5.7) | 5.6× | 5.4, 5.4× | 5.2× | 5.7× | **5.45×** |

The last column is what both sides would ship with, so it counts. No verdict changes. In the table of §0.8 no value falls by more than 1.2, and the rounded targets stay. The other projects were not repeated for borrows, items and MIR. Measurements inside of Igor use jemalloc and the release profile from now on.

*The answers are right* where they were compared. For items that means the signature, the generics, every clause and every bound, all with their lifetimes, and the verdict on whether the item is well formed, has what its trait asks for, and overlaps with nothing. Someone other than the author repeated ripgrep for each half, with the same result. For bodies it means blocks, actions, drops and types up to numbering, the same findings about patterns, and the same constants moved out. The bodies of eza and nushell agree as well, which makes 783,110 with 726,342 the same. Planted faults are noticed: a wrong type, a wrong lifetime, a missing drop, a wrong edge, a move for a copy and others.

*Where Cortex and `rustc` disagree* is in `tests/ui`, which is full of wrong programs. Of 120,976 items, 92,820 have the same verdict, 27,933 were left out, most of them for unstable features, 150 are refused only by Cortex, and 73 are accepted only by Cortex. A refusal costs time, because `rustc` then decides. An acceptance would be a bug in a compiler. Most of the 73 are errors that other stages have to find: syntax, undeclared lifetimes, unstable features, attributes, computed constants. 17 belong to these checks. They are about types that turn out to be wrong only when an associated type is replaced, and about goals that `rustc` calls ambiguous. Until each of them is explained or closed, Cortex may not accept an item without `rustc`. Reading the list one by one, and planting errors like those in it, has shown six mistakes that no ordinary program had shown. The worst is not even in `tests/ui`: with `trait A: Iterator where Self::Item: Copy {}`, Cortex did not ask for `T::Item: Copy` where a program says `T: A`. So agreement on programs that compile, however many, says little about what a checker lets through.

*Errors planted into real crates* are the test for that. A script changes one thing in the items of one of the 93 crates of just: it deletes a bound, a `where` clause, a derive, an `impl` or a function, or swaps a lifetime, a parameter or a type. Then `rustc` and Cortex both check the crate. The first runs found a seventh mistake, again one that nothing else had shown: Cortex never looked at the lifetimes of a type that has no parameters and no lifetimes itself, and so accepted `impl ReadsAll for str` where the trait asks for `for<'x> &'x Self: Reads`. Since then 39,839 changes ran against the repaired version. `rustc` rejected 30,867 of these crates, many of them for an error in a body, which this comparison does not see. Wherever `rustc` rejected items, Cortex also refused or left out at least one of the same items, with one exception. That one has a type error in the constant that an array length is computed from, which is a matter of checking bodies. In 39 crates Cortex accepted further items that `rustc` rejects, as a consequence of an error that both had found. Of the 8,329 changed crates that `rustc` accepts, Cortex refused none. The times in the table are from before these fixes, which did not change them.

*Errors planted into bodies* came next, after K7's checker for bodies had turned out to accept wrong ones (§0.8). 60,000 changes in the functions of ripgrep, just and their libraries swap a method, a field, a variable, an operator, a type or two arguments, drop or add an argument, and drop a `&`, a `*`, a `!`, a `?`, a cast, a conversion or a turbofish. The last 20,000 ran against the repaired checker: `rustc` rejected 14,736 of these crates and accepted 5,181. In each rejected one Cortex refused or left out one of the same bodies, except where the error is about the sizes that `transmute` compares (E0512), about a range pattern the wrong way round (E0030), about an attribute, or follows from a broken import. Those need layouts, the check of patterns, the lowering of syntax and names, which are other parts. In the accepted ones it refused nothing. In `tests/ui` 125 wrong bodies still get through. Most need lifetimes under a `for<'a>`, which Custody has to compare, or what a closure captures (`CTX.08`, `CTX.14`), and some define a hidden type.

*What ends `rustc` early was invisible to all of this.* `rustc` stops at the first type of infinite size and at the first item that needs itself, before there is anything to compare. In 1,392 tests of `tests/ui` it stops for some such reason. Most are errors of syntax and names. Since 29 December Igor can let Cortex judge first, and there it had no check for a type inside of itself (`struct A { a: Option<A> }`), accepted `T: Two<A = T::B>` where `rustc` finds a cycle, and ran out of stack on an `impl` whose clause mentions its own associated type. All three are repaired. Four tests are left, where a constant or a discriminant needs its own value, which is for the evaluator of constants to find (`CEV.01`). Any comparison with `rustc` has this blind spot, and `CTX.01` has to look into it for each new check.

*What was left out,* on both sides: 2,597 items with a hidden type (`impl Trait` and `async fn`), 14 for other reasons, and of the bodies 48,599 constants inside of types, 5,908 coroutines, 2,063 constants that `rustc` had already used up and 198 with inline assembly, in all five projects together. Custody builds coroutines since `7fef5cd`. With them 731,446 of the 783,110 bodies are the same, and none differs. The times are from the version before that. The comparison above did not look at written types that no action refers to, such as in `let _: &'static str`. Custody's bodies lacked these, and its borrow checker accepted three wrong programs of `tests/ui` with them. That was found by letting it check the bodies that Custody builds, instead of `rustc`'s. Now it gives the same verdicts and the same ends of loans for both, on ripgrep, asupersync and five folders of `tests/ui`, and the comparison covers the written types too.

*What the factor leaves out.* Facts about other crates count on neither side. Loading them through `rustc` costs more than all the work of the prototypes, and with it the bodies alone are at 2.7 to 3.9×. In frc they come from its own check of these crates (§5.3), and `CTX.01` has to show what that costs. The tables of a new crate cost 0.12 to 0.16 ms before the clock starts. On the other side, `rustc` answers questions of the prototype in between and takes the processor's caches with it: the same item checks, repeated with empty tables but without these answers, need at least 12% less time. `rustc`'s time also holds the preparation of messages, and some lints.

*Where the time goes.* The profile of the item half is flat. Lifetimes take 40%, and no single function has more than 3% of its own. `hybrid-array` was the exception. It has 550 implementations of one trait for arrays of 550 lengths, and each goal looked at all of them. That one crate took half of the time for just. An index by one more argument (`crates/frc-cortex/src/facts.rs`) made it eight times faster, and the items of just went from 2.5× to 5.0×. The solver of `CTX.03` needs such an index from the start.

*What follows.* The spike asked for the measured factor in the table of §0.8, and the rounded targets come out the same. They hold as long as the part that is still unmeasured, a quarter of a `check` build, becomes 4.5 times cheaper. K7, K8 and K10 together now cover 54 to 63% of the work of a `check` build, each on real crates and next to `rustc`'s own answers. With this, `CTX.01` can start.

### 26.4 Tasks

**How gates use tasks.** A gate waits for every task in its column of the table, whether or not another task names it as a dependency. A task can be cut only by a recorded decision that also changes the plan. The front end (`CTX.01`) does not start before the spikes that could cancel or reshape it. The bridge, the back end and the store are useful in any outcome and do not wait.

| ID | Task | Depends on | Gate | Size |
|---|---|---|---|---|
| GOV.01 | Workspace, toolchain pin, lints, ignore rules, licence | — | G0 | S |
| GOV.02 | Registries and registry-check, each with a named reader | GOV.01 | G0 | M |
| GOV.03 | scripts/check.py with three outcomes on an exported tree | GOV.01 | G0 | S |
| GOV.04 | Provenance registry and NOTICE generator | GOV.02 | G0 | S |
| GOV.05 | Pin-move procedure and script | IGR.02, INQ.03 | G2 | M |
| GOV.06 | Owner decision on licences: ported files, and code inside users' programs | — | G1 | S |
| GOV.07 | Measure suite hashing and allocation against external crates | GOV.02, MEM.01 | G1 | S |
| BAS.01 | Corpora S, M, L with fixed commits, and how the held-out set is drawn | — | G0 | S |
| BAS.02 | Benchmark harness under the section 23.1 rules, with A/A control | BAS.01 | G0 | M |
| BAS.03 | K1: attribute incumbent time and replace the plan's assumed unit costs | BAS.02 | G0 | M |
| BAS.04 | K2: independence of bodies and amount of duplicated work | IGR.01, BAS.01 | G0 | M |
| BAS.05 | Quiet hosts: the check, and a host to use | BAS.02 | G0 | S |
| BAS.06 | Gate run of all lanes on the held-out set | BAS.02, BAS.05, CLI.02 | G1 | M |
| BAS.07 | Edit corpus and the edit lanes P4, P5, P6 | BAS.06, INQ.06, SUT.04 | G3 | M |
| BAS.08 | Run-time, size and memory lanes P8 and P9 | BAS.06, CLI.11 | G3 | M |
| BAS.09 | Scaling lane P10 and the unit-cost gates | BAS.06, SPK.05 | G2 | M |
| SPK.01 | Compute lane: deques, join, par_map, topology | GOV.01 | G0 | M |
| SPK.02 | Seals, parked tasks, watchdog | SPK.01 | G1 | M |
| SPK.03 | Session on asupersync: regions, cancellation, child processes | SPK.02 | G1 | M |
| SPK.04 | Lab port: seeded schedules and exploration | SPK.02 | G1 | L |
| SPK.05 | Critical-chain report | SPK.02 | G1 | S |
| SPK.06 | Core and memory limits shared between sessions | SPK.03, CLI.02 | G2 | M |
| SPK.07 | Offer the compute lane to asupersync (UCR-01) | SPK.04 | G2 | M |
| SPK.08 | Speculative body checks before S2 (DEC-21) | SPK.05, MRG.03, CTX.15 | G3 | M |
| MEM.01 | Arena boundary crate | GOV.01 | G0 | M |
| MEM.02 | Spike K3: interner that scales | MEM.01, SPK.01 | G0 | M |
| MEM.03 | Stable identity and span-free hashing | MEM.02 | G1 | M |
| MEM.04 | Layered handle spaces for several mapped images | MEM.02, MRG.01 | G2 | S |
| MRG.01 | Store: object format, segments, mapped index | MEM.03 | G1 | L |
| MRG.02 | Publication protocol, model and crash injection | MRG.01 | G1 | M |
| MRG.03 | Observation traces, absences included | MRG.01, MRG.07, SPK.02, MRG.02 | G2 | L |
| MRG.04 | Audit sampling and mismatch bound | MRG.03 | G2 | S |
| MRG.05 | Limits, eviction and build history | MRG.01 | G2 | M |
| MRG.06 | Sharing objects between machines | MRG.04, CLI.02 | G5 | L |
| MRG.07 | Obs capability: no ambient reads (DEC-22) | MEM.03 | G1 | M |
| MRG.08 | Validation ladder and reverse index (DEC-23) | MRG.03 | G2 | M |
| IGR.01 | Igor: export expanded items, generic MIR, layouts, instances | GOV.01 | G0 | L |
| IGR.02 | Igor: export every stage for comparison | IGR.01 | G2 | L |
| IGR.03 | MIR to Sinew import with validation | IGR.01, SNW.01, IGR.05, CEV.01 | G1 | L |
| IGR.04 | Standard-library image from Igor's export | IGR.03, MRG.01, SNW.06 | G1 | M |
| IGR.05 | Export format: specification and hostile-input validator | IGR.01 | G1 | M |
| IGR.06 | Verdict service for shadow mode | IGR.01, MRG.01 | G1 | M |
| SCL.01 | Lexer with bracket links and SIMD kernels | MEM.03 | G1 | M |
| SCL.02 | Parser: item skeletons, then bodies | SCL.01 | G1 | L |
| SCL.03 | `macro_rules!` with hygiene | SCL.02 | G2 | L |
| SCL.04 | Module scopes, imports and globs as a parked worklist | SCL.03, SPK.02, MRG.07 | G2 | L |
| SCL.05 | May-declare analysis | SCL.03, BAS.04 | G2 | M |
| SCL.06 | Built-in macros, derives and `format_args!` | SCL.04 | G2 | L |
| SCL.07 | Path resolution inside bodies | SCL.04 | G2 | M |
| SCL.08 | Attributes, `cfg`, editions and attribute-macro ordering | SCL.04 | G2 | M |
| SCL.09 | Spike K9: read real files as far as their items | IGR.01 | G0 | M |
| MAR.01 | Macro host process and `proc_macro` server | SPK.03 | G2 | L |
| MAR.02 | Sandbox and purity observation | MAR.01 | G2 | M |
| MAR.03 | Expansion reuse | MAR.02, MRG.03 | G2 | M |
| MAR.04 | Build scripts: execution, directives, reuse | MAR.02, MRG.01 | G2 | M |
| MAR.05 | Compile macros with Reflex, reachable part first | MAR.01, RFX.03, CLI.10 | G2 | M |
| MAR.06 | Answer `$RUSTC` probes from build scripts | MAR.04, CLI.02 | G2 | M |
| MAR.07 | Run C compilers beside the build instead of in front of it | MAR.04, SUT.03 | G3 | L |
| CTX.01 | Type tables and rustc's `Interner` interface | MEM.02, IGR.02, CTX.11, CTX.10, BAS.03, CUS.08, CTX.19 | G2 | L |
| CTX.02 | Port of the shared trait solver | CTX.01, CTX.11, GOV.04 | G2 | L |
| CTX.03 | Impl index, fast answers, shared answer cache | CTX.02, MRG.03, SPK.02 | G2 | L |
| CTX.04 | Signatures, generics, variances, inferred bounds | CTX.01, SCL.04, INQ.03 | G2 | L |
| CTX.05 | Coherence and well-formedness | CTX.03, CTX.04 | G2 | L |
| CTX.06 | Body inference: expressions, coercion, operators, fallback | CTX.03, CTX.04, CTX.12, SCL.07 | G2 | L |
| CTX.07 | Pattern checking and exhaustiveness | CTX.01 | G2 | M |
| CTX.08 | Closures: kinds, signatures and precise captures | CTX.06 | G3 | L |
| CTX.09 | Lint framework and the unused, dead-code and style lints | CTX.06, CTX.17 | G3 | L |
| CTX.10 | Spike K7: check real bodies with a minimal front end | IGR.01, CTX.11 | G0 | L |
| CTX.11 | Spike K6: replay real trait goals | IGR.01 | G0 | M |
| CTX.12 | Method lookup and autoderef | CTX.03, CTX.04 | G2 | L |
| CTX.13 | Remaining lints that are on by default | CTX.09 | G3 | L |
| CTX.14 | Opaque types, coroutines and async | CTX.08 | G3 | L |
| CTX.15 | The body task: from tokens to verdict, trace and generic body | CTX.06, CTX.07, CUS.02, CUS.05, CUS.06, CUS.07, SNW.02, MRG.03, SCL.05, SCL.06, SCL.08, CTX.05, CTX.18 | G2 | L |
| CTX.17 | Privacy, stability and item-level passes | CTX.04 | G2 | M |
| CTX.18 | Layout and argument conventions | CTX.01, CEV.02 | G2 | M |
| CTX.19 | Spike K10: signatures, item checks and building bodies | IGR.01 | G0 | L |
| CEV.01 | Sinew interpreter | SNW.01 | G1 | L |
| CEV.02 | Constants, statics and promotion with rustc's rules | CEV.01, CTX.01, SNW.02 | G2 | L |
| CUS.01 | Acceptance tiers 0 to 2, measured on Igor's MIR | IGR.03, CUS.08 | G1 | M |
| CUS.02 | Tier 3: port of Polonius alpha | CUS.01, CTX.06 | G2 | L |
| CUS.03 | Proof that the tiers are sound | CUS.01, CUS.02 | G3 | L |
| CUS.04 | Corpus of programs that must be rejected | CUS.01 | G2 | M |
| CUS.05 | Moves, initialization, mutability | CUS.01 | G2 | M |
| CUS.06 | Universal regions, type tests, closure requirements | CUS.02, CTX.02 | G2 | L |
| CUS.07 | Unsafety checker and rules for const bodies | CTX.06 | G2 | S |
| CUS.08 | Spike K8: borrow-check real bodies with slots and plans | IGR.01 | G0 | L |
| SNW.01 | IR definition, builder, verifier, text form | MEM.01 | G1 | M |
| SNW.02 | Lowering from checked bodies, drop elaboration | SNW.01, CTX.06, CTX.07, CEV.01 | G2 | L |
| SNW.03 | Parallel instance discovery | SNW.01, SPK.02 | G1 | M |
| SNW.04 | Optimization of generic bodies | SNW.03 | G2 | L |
| SNW.05 | Equal bodies are compiled once | SNW.04, MRG.03, SNW.08 | G3 | L |
| SNW.06 | Intrinsics and language items | SNW.01, CEV.01 | G1 | L |
| SNW.07 | One body for many layouts | SNW.05, BAS.04 | G3 | M |
| SNW.08 | Required instances and errors after instantiation | SNW.03, CEV.02, CLI.10 | G2 | M |
| ISA.01 | Encoder tables for x86-64 and AArch64, checked by a disassembler | GOV.01 | G0 | L |
| ISA.02 | Assemblers for asm!, global_asm! and naked functions | ISA.01 | G2 | L |
| ISA.03 | Tables for core::arch and portable SIMD | ISA.01 | G2 | L |
| RFX.01 | Spike K5: minimal emitter over real MIR | ISA.01, IGR.01 | G0 | M |
| RFX.02 | Reflex: shared one-pass core and the x86-64 target | RFX.01, SNW.03 | G1 | L |
| RFX.03 | Load code into the running process through frc-unsafe-exec | RFX.02, RFX.04 | G2 | M |
| RFX.04 | Reflex: the AArch64 target for Linux and macOS | RFX.02 | G1 | L |
| RFX.05 | Reflex inside of cargo build, through Igor | IGR.01 | G1 | L |
| BRN.01 | Summaries and deterministic inlining by dependency counters | SNW.04, BRN.09 | G3 | L |
| BRN.02 | Rewrite rules as checked data, with a bounded acyclic e-graph | SNW.01, BRN.09 | G3 | L |
| BRN.03 | Memory passes: alias versions, aggregates and known tags | BRN.02 | G3 | L |
| BRN.04 | Loops: invariant motion, unswitching, induction variables, unrolling | BRN.03, BRN.10 | G4 | L |
| BRN.05 | Instruction selection and register allocation, with a checker | ISA.01, BRN.02 | G3 | L |
| BRN.06 | Reuse of optimized functions after inlining | BRN.01, MRG.03, CLI.11 | G3 | M |
| BRN.07 | frc anneal: spend idle time on the hottest functions | BRN.08, MRG.04 | G5 | L |
| BRN.08 | Vectorizer for counted loops and slice chains | BRN.04, ISA.03 | G4 | L |
| BRN.09 | Pass driver: gates that prove themselves, budgets and fuel | SNW.01 | G3 | M |
| BRN.10 | Removal of bounds, overflow and tag checks, with proofs | BRN.02 | G3 | L |
| BRN.11 | Closed-world facts for lto = "fat" | BRN.01, BRN.06 | G4 | M |
| BRN.12 | Sampled profiles for inlining and layout | BRN.01, BRN.05, CLI.11 | G5 | M |
| SUT.01 | Spike K4: lay out, write and sign 100 MB in parallel | SPK.01 | G0 | M |
| SUT.02 | ELF executables for Linux | SUT.01, ISA.01 | G1 | L |
| SUT.03 | Foreign objects, archives and shared libraries as input | SUT.02, SUT.06 | G1 | L |
| SUT.04 | Patch the previous dev executable after an edit | SUT.02, SUT.06, MRG.03 | G3 | L |
| SUT.05 | Shared and static libraries: cdylib and staticlib | SUT.03, CLI.02 | G3 | M |
| SUT.06 | Mach-O executables for macOS, signed | SUT.01, ISA.01 | G1 | L |
| SUT.07 | Decide when to use the system linker, and hand over cleanly | SUT.03 | G1 | M |
| SUT.08 | Symbol names equal to rustc's | SUT.02, SUT.06, IGR.03 | G1 | S |
| SUT.09 | Many executables from one layout of the shared part | SUT.02, SUT.06, CLI.03 | G3 | M |
| RTM.01 | Unwind tables and personality on both systems | RFX.02, RFX.04, SUT.02, SUT.06, RTM.03, INQ.13 | G1 | L |
| RTM.02 | Debug information and debugger sessions | RFX.02, RFX.04, SUT.02, SUT.06, RTM.03, INQ.13 | G1 | L |
| RTM.03 | Start-up, thread-locals, allocator and the output licence check | SUT.03 | G1 | M |
| RTM.04 | Backtraces and panic text | RTM.01, RTM.02, SUT.08 | G1 | S |
| CLI.01 | Unit graph from Cargo, stored | GOV.01 | G1 | M |
| CLI.02 | `frc build` at R0 and R1, with a truthful summary | CLI.01, IGR.03, IGR.04, IGR.06, RFX.02, RFX.04, SUT.07, SUT.08, RTM.01, MRG.01, SPK.03, RTM.03 | G1 | L |
| CLI.03 | `frc test` and `frc run` | CLI.02 | G2 | M |
| CLI.04 | Drop-in mode: `RUSTC=frc-rustc` | CLI.10 | G2 | M |
| CLI.05 | Diagnostics: short form at once, official text from Igor | CLI.02, CTX.06, IGR.06 | G2 | L |
| CLI.06 | `frc watch` | CLI.03, SUT.04, MRG.08 | G3 | M |
| CLI.07 | Cargo details: fingerprints, messages, environment | CLI.02, MAR.04 | G2 | M |
| CLI.08 | Native unit graph for locked workspaces | CLI.01, CLI.07 | G3 | L |
| CLI.09 | `frc doctor` | CLI.02 | G1 | S |
| CLI.10 | `frc check` and `frc build` with frc's own front end | CLI.02, CTX.15, INQ.03, MAR.04 | G2 | L |
| CLI.11 | `frc build --release` through Brawn | CLI.02, BRN.01, BRN.03, BRN.05 | G3 | L |
| AGT.01 | JSON envelope, exit codes, `frc why` | CLI.02, SPK.05 | G1 | M |
| AGT.02 | MCP server and `frc top` | AGT.01 | G3 | M |
| AGT.03 | Report bundles for internal errors | AGT.01 | G1 | S |
| INQ.01 | Oracle framework with seeded defects | GOV.03 | G1 | M |
| INQ.02 | Determinism across threads and seeds | INQ.01, SPK.04, CLI.02 | G1 | M |
| INQ.03 | Stage differential against Igor | INQ.01, IGR.02 | G2 | L |
| INQ.04 | rustc tests/ui runner with feature classes and denominators | INQ.01, CLI.02 | G2 | L |
| INQ.05 | Program generators and back-end fuzzing | INQ.01, CEV.01, RFX.02 | G2 | L |
| INQ.06 | Edit replay and unobserved mutation | INQ.01, MRG.08, CLI.10 | G2 | M |
| INQ.07 | Promotion ledger and rung decision | INQ.03, INQ.04, INQ.05, CUS.04, CTX.13, SNW.08, CLI.10 | G3 | M |
| INQ.08 | Bootstrap check | INQ.07, SNW.05, CTX.08, CTX.14 | G3 | M |
| INQ.09 | Model checks of the compute lane's atomics; seeded task-order permutation | INQ.01, SPK.02, MEM.02 | G1 | M |
| INQ.10 | Corpus runs: build, run each project's own tests, compare with rustc | INQ.01, BAS.01, CLI.02, RTM.04 | G1 | M |
| INQ.11 | Execution differential: frc's code against LLVM's for the same MIR | INQ.01, IGR.03, RFX.02, RFX.04 | G1 | L |
| INQ.12 | Miscompile bisection: mix frc and rustc functions in one program | INQ.11, SUT.03 | G1 | M |
| INQ.13 | First light: one program from source to running executable | IGR.03, SNW.03, SNW.06, RFX.02, SUT.02 | G1 | M |
| REL.01 | dsr release lanes, installer and standard-library images | CLI.02, IGR.04, GOV.06, CLI.09, AGT.03 | G1 | M |
| REL.02 | Version 1.0 qualification | INQ.08, INQ.10, BRN.08, BRN.11, BAS.07, BAS.08, BAS.09, CUS.03, CLI.05, MRG.05, INQ.02 | G4 | L |

### 26.5 Rules for the graph

- Code and its tests are one task.
- Every task names a check that a plausible wrong implementation would fail.
- A task's tests use only what the task itself and the tasks before it provide. A check that needs a whole build belongs to a task that comes after the first whole build. Otherwise the task can never be closed honestly.
- XL tasks are split before they start.
- Tasks of size L are split into pieces of a few days each. The pieces are child beads in `.beads/` and are not listed here. A piece waits for its parent's dependencies. If only one piece needs more, for example a whole build, that dependency is on the piece, so the others can start early. A task is closed last, on its own acceptance list.
- One agent owns the structure of the bead graph at any time.

---

## 27. Risks and Kill Criteria

| # | Risk | Early signal | Response | Kill or change |
|---|---|---|---|---|
| **R-01** | The outline chain is too long (B1). K1 confirms it for `rustc`'s split. The first redesign is in §5.3 and §9.10 | `SCL.02`, `SPK.05` | Speculate on imports | Our measured chain over 1/100 of `cargo` wall time after two redesigns: publish a lower cold target |
| **R-02** | Stale reuse (B2) | Edit replay, audit | Fix the missing observation, add its class to the mutation test | Any mismatch once the observation model is complete: that object class is no longer reused |
| **R-03** | Our code generators are too slow or too weak (B3) | K5, lane P8 | Second campaign on the worst programs | Reflex under 8×, or Brawn over 1.25×: offer LLVM through R0 for release, visibly |
| **R-04** | Optimizing generic code once saves little (B4). K2 replaced the other half of the bet, sharing by observation, with a simpler merge of equal bodies (§15.4) | `SNW.04` | Clean up each instance on its own | Instantiated bodies less than 30% smaller by instruction count: the generic passes are removed |
| **R-05** | Patching rarely applies (B5) | Edit corpus | More slack | Under 90%: full layout each time, under 100 ms |
| **R-06** | Procedural macros dominate the cold chain. In just they are at least 71% of it (K1) | `MAR.05` | The four measures of §10.2 | If still over 40% of the chain at G3: native derives (`OQ-07`) |
| **R-07** | The borrow filter accepts too few bodies | `CUS.01` | Refine with block-level liveness | Under 60%: full algorithm for everything, and a new budget |
| **R-08** | Porting inference takes far longer than planned | Classes stuck in *shadowed* | Order classes by how many bodies they unlock | None. R1 keeps every program building. |
| **R-09** | `rustc` moves faster than we port | Pin move takes over a week | Smaller, more frequent moves | Stay one stable release behind, and say so |
| **R-10** | Wrong acceptance in the field | Shadow disagreement | §22.9 | Two in one quarter: all classes back to *shadowed* until the cause is understood |
| **R-11** | `rustc` itself becomes much faster | Incumbent trend in the lanes | Live incumbent in every claim | Restate targets |
| **R-12** | Agent-written code satisfies tests and not intent | Oracles that never fire | Seeded defects, held-out corpus, independent review of closed beads | Fewer agents until review keeps up |
| **R-13** | The scope is that of a compiler team | No gate criterion turns green in a quarter | Each gate is useful alone | Stop at a gate. G1 plus Reflex and Suture is already a tool. |

---

## 28. Open Questions

| # | Question | Default until decided | Who |
|---|---|---|---|
| **OQ-01** | How are the licence rider and ported MIT/Apache files presented together? | Rider on our files only, upstream notices kept, listed in `NOTICE` | owner |
| **OQ-02** | Follow nightly monthly, or the stable release? | Nightly, monthly | owner |
| **OQ-03** | Use hyperthreads? | No | lane P10 |
| **OQ-04** | Store size limit | 20 GB | owner |
| **OQ-05** | Which projects form corpus L and the held-out set? | As chosen in `BAS.01`: L is nushell and asupersync, and each gate draws its held-out set by the rule of §23.2. At least a third of all projects come from outside the suite. | owner |
| **OQ-06** | Macros with global state across calls | One host, source order | `MAR.01` |
| **OQ-07** | Native versions of popular derives | No | after G3 |
| **OQ-08** | Names of shared instances in debuggers | First instance's name | `RTM.02` |
| **OQ-09** | A language server on Cortex | Not in 1.0 | owner |
| **OQ-10** | Publish the crates on crates.io? | Not before G3 | owner |
| **OQ-11** | Follow known soundness bugs in `rustc` exactly? | Yes, unless a divergence row says otherwise | owner |
| **OQ-12** | Which licence covers our own code that ends up inside users' programs: start code, stack probes, memory routines? Under the rider, every program built with frc would carry it. | No rider-licensed code in any output. Until decided, use only upstream `compiler_builtins`, `std` and platform libc routines. | owner, before the first release |
| **OQ-13** | May frc use an external BLAKE3 or allocator crate if the suite's own is measured slower? | Suite code or `std` only. `GOV.07` measures the difference. | owner |
| **OQ-14** | Which hosts can be reserved for full-core timing, and when? | None reserved. Timings are indicative and support no claim. | owner |
| **OQ-15** | Could signed verdicts for published crates replace local checking of their unused bodies? | No. Every body is checked locally or has a verdict from the local store (C3). | owner, after G3 |
| **OQ-16** | May the optimizer rely on more alias facts than the pinned `rustc` gives LLVM, for example on local reborrows? | No. Exactly the same facts, for the same parameters. | owner, after G4, with Miri results |

---

## 29. Review Process

This document is a first draft. It becomes the basis for beads after:

1. **Independent review** by at least two other model families that have not seen each other's comments.
2. **Cross-review** by the two founding agents, each on the other's sections.
3. **At least four rounds,** ending when a round produces only wording changes.
4. **Between rounds:** pick the least clear task and ask a fresh reader whether they could start it. Check that the task graph has no cycle and no unknown name. Check five decisions for a stated reason.

**Where reviewers should push hardest:** the three seals and the may-declare analysis (§5.3, §9.5), completeness of observed facts (§8.3), the filter's soundness argument (§12.2), the unit costs in §0.5, and the claim that inference can be ported decision by decision (§11.3).

---

# Appendices

## Appendix A: Language Feature Classes

| | | | |
|---|---|---|---|
| F-01 items and modules | F-13 pattern matching | F-25 unions | F-37 `asm!` and naked functions |
| F-02 primitive arithmetic | F-14 closures | F-26 raw pointers | F-38 SIMD and `core::arch` |
| F-03 structs, enums, tuples | F-15 function pointers and items | F-27 `extern` blocks and ABIs | F-39 thread-locals |
| F-04 references and borrows | F-16 iterators and `for` | F-28 `repr` and layout attributes | F-40 linkage attributes |
| F-05 generics | F-17 trait objects | F-29 statics and `static mut` | F-41 `macro_rules!` |
| F-06 traits and impls | F-18 trait upcasting | F-30 panics and unwinding | F-42 procedural macros |
| F-07 associated types | F-19 `impl Trait` | F-31 async | F-43 built-in derives |
| F-08 associated constants | F-20 generic associated types | F-32 generators and `gen` | F-44 `format_args!` |
| F-09 method lookup, autoderef | F-21 higher-ranked bounds | F-33 `const fn` | F-45 test harness |
| F-10 operator overloading | F-22 const generics | F-34 constant patterns | F-46 edition differences |
| F-11 drops and destructors | F-23 variance and subtyping | F-35 inline constants | F-47 lints |
| F-12 two-phase borrows | F-24 slices and unsized types | F-36 `unsafe` checking | F-48 library-only unstable features |

F-48 is split per feature gate when work on it starts.

## Appendix B: Invariant Registry

| ID | Statement | Checked by | From |
|---|---|---|---|
| FRC-INV-01 | If frc exits 0, the pinned `rustc` accepts the program | V2, V4, V6 | G1 |
| FRC-INV-02 | Equal observed facts give an equal result | §22.6 | G2 |
| FRC-INV-03 | Output depends only on declared inputs, including any annealing epoch and profile | `INQ.02` | G1 |
| FRC-INV-04 | In-memory handles never affect output, hashes or order | seeded handle permutation in the lab | G1 |
| FRC-INV-05 | Moving code changes no hash except those of the line and location tables (§7.4) | comment-insertion test | G1 |
| FRC-INV-06 | A body judged not to declare anything visible outside does not | comparison with Igor | G2 |
| FRC-INV-07 | A fast path may accept or defer, never reject | API type without a reject value, V2 | G2 |
| FRC-INV-08 | Exit 0 requires a verdict for every body, reachable or not. In drop-in mode this holds for each `rustc` process and its crate (§20.2) | counting check at session end, and before each drop-in process exits | G1 |
| FRC-INV-09 | A dependency cycle is reported as an error, never as a hang | lab, watchdog | G1 |
| FRC-INV-10 | When a session ends, nothing it started is running | lab, process census of own children | G1 |
| FRC-INV-11 | Output bytes are equal at every thread count and schedule, for equal observed inputs. A build script can read `NUM_JOBS`, which is such an input. | `INQ.02` | G1 |
| FRC-INV-12 | Errors found after instantiation are the ones `rustc` reports | V4 | G3 |
| FRC-INV-13 | Two instances share code only if every recorded answer is equal | verify mode compiles both | G3 |
| FRC-INV-14 | No rewrite rule without a recorded check | build of the rule table | G3 |
| FRC-INV-15 | A patched executable behaves as the canonical one | edit replay | G3 |
| FRC-INV-16 | After a crash the store holds only complete objects | TLA+ model, crash injection | G1 |
| FRC-INV-17 | Every fallback appears in the build summary | injected fallbacks | G1 |
| FRC-INV-18 | `unsafe` occurs only in registered boundary crates, with a reason at every site | compiler, clippy, `registry_check.py` | G0 |
| FRC-INV-19 | Type layouts equal those of the pinned `rustc` | V2 over the corpora | G1 |
| FRC-INV-20 | Entries written by one compiler build are never read by another | digest in every key | G1 |
| FRC-INV-21 | A loan live in tier 3 is live in tier 2, and one live in tier 2 is live in tier 1 (§12.7) | live sets compared on the corpora from G2, proof in `CUS.03` | G3 |
| FRC-INV-22 | An inlined callee's target features are a subset of its caller's | IR verifier (§22.5) | G3 |
| FRC-INV-23 | No code under the rider licence is in an output (§19.7) | licence check of every object in an output | G1 |
| FRC-INV-24 | Edition, `cfg`, lint level and profile settings never leak between crates (§5.7) | two-crate tests, `INQ.03` | G2 |
| FRC-INV-25 | A run-time check is removed only if its condition is proved without assuming that wrapping arithmetic does not wrap | proof checker of `BRN.10`, V5 with inputs near the integer limits | G3 |
| FRC-INV-26 | Nothing built from an unqualified front end is shipped or run by the build, macros and build scripts included (§22.4) | rung recorded on every body, check at session end | G2 |

## Appendix C: Morgue Object Header

Little-endian, 64-byte aligned, versioned from the first byte.

| Offset | Size | Field |
|---|---|---|
| 0 | 4 | magic |
| 4 | 2 | format version |
| 6 | 2 | object kind |
| 8 | 16 | candidate key |
| 24 | 16 | hash of payload and trace |
| 40 | 8 | payload length |
| 48 | 4 | number of observed facts |
| 52 | 4 | offset of the trace from the header |
| 56 | 8 | reserved, zero |

Each observed fact is a kind (2 bytes), flags including *absent* (2), reserved (4), subject (16) and answer digest (16): 40 bytes. The compiler digest is part of the segment header, so a segment belongs to one compiler build.

## Appendix D: Glossary

**Body:** the code of one function, constant or closure group. **Outline:** names, macros and signatures of a crate. **Seal:** the point after which a set of facts cannot change. **Instance:** a function with concrete type arguments. **Rung:** how much of a crate's compilation frc does itself. **Observed fact:** something a task read from outside itself, recorded with its answer. **Specimen:** a mapped image of a whole compiled crate. **Shadowed:** done by frc, with `rustc`'s verdict still required.

## Appendix E: Sources

- FTLC source, version 0.4.26: https://github.com/rysana-os/ftlc
- Daniel Lemire, "A C++ compiler that is 40 times faster than GCC": https://lemire.me/blog/2026/12/26/a-c-compiler-that-is-40-times-faster-than-gcc/
- Nicholas Nethercote, December 2026 compiler performance: https://nnethercote.github.io/2026/12/22/how-to-speed-up-the-rust-compiler-in-december-2026.html
- Next-generation trait solver on nightly: https://blog.rust-lang.org/2026/08/21/enabling-next-solver-on-nightly/
- Sharing the trait solver with rust-analyzer: https://rustc-dev-guide.rust-lang.org/solve/sharing-crates-with-rust-analyzer.html
- Parallel front end tracking issue: https://github.com/rust-lang/rust/issues/113349
- TPDE: https://arxiv.org/abs/2505.22610
- FrankenOS plan, for structure and doctrine: https://github.com/Dicklesworthstone/frankenos

## Appendix F: Size Estimates

For the back end, scaled from ftlc's line counts `[OBSERVED]` to the needs of Rust. The right-hand column is a judgement, not a measurement.

| Part | ftlc today, lines | Rust, both targets, lines `[MODEL]` |
|---|---|---|
| Register allocation, liveness, spills, unwind edges | 3,712 | 5,000 to 6,000 |
| x86-64 code generation and encoding | 12,094, with inline assembler, instruction tables and Windows ABI | 10,000 to 12,000 |
| AArch64 code generation and encoding, at x86-64 quality | 2,880 | 9,000 to 11,000 |
| SIMD intrinsic tables, mostly generated | in the rows above | 4,000 to 8,000 |
| `asm!` and `global_asm!` | in the rows above | 6,000 to 9,000 |
| Platform and internal calling conventions | 806, with code generation preparation | 2,000 to 3,000 |
| Unwind tables and personality | in the next row | 2,000 to 3,000 |
| Debug information | 1,444, with all object formats | 4,000 to 6,000 |
| Linker, input and output, ELF and Mach-O | in the row above | 10,000 to 15,000 |
| Code reuse keys and checkers | not counted separately | 2,000 to 3,000 |
| **Total** | **20,936** | **54,000 to 76,000** |

The mid-level optimizer is not included. ftlc spends about 43,000 lines on its optimizer `[OBSERVED]`. The semantic core of the front end replaces about 457,000 lines of `rustc` (§3.5). How many lines that takes is the second question that spike K7 answers.
