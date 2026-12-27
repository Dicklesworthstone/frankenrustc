# Changelog

All notable changes to frankenrustc are recorded here, newest first. The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Versions will follow [Semantic Versioning](https://semver.org/) once there is something to release.

Speed claims appear here only when they were measured against `cargo` with the then-current nightly `rustc`, in the same run on the same machine.

## [Unreleased]

The project is at the design stage. There is no compiler yet.

### Added

- The [comprehensive plan](./COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md): goals, architecture, verification, performance rules, gates, risks and open questions.
- The task graph in `.beads/`, derived from the plan.
- [Rules for contributors and agents](./AGENTS.md), including the rule to use asupersync wherever it is a logical choice.
- [Scripts](./scripts/baseline/) that record what `cargo` and `rustc` do today, and the first counts taken with them (plan §0.7). There is no valid timing yet.
- `rust-toolchain.toml`, pinned to `nightly-2026-12-26`.
- README, licence and ignore rules.
