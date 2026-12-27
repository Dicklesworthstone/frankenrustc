#!/usr/bin/env bash
# SUPERSEDED. Do not use. Every timing this script produced is void: its rustc wrapper
# lost cargo's jobserver. Use measure_cargo.py in this directory.
#
# Planning baseline: what cargo + the latest nightly rustc cost on THIS host.
#
# Usage: cargo_baseline.sh <empty-output-dir>
#
# The run is local on purpose: it measures this machine, so it asks the rch
# cargo shim to stand aside the documented way: `force_local = true` in the
# .rch/config.toml of the throwaway clones it makes, plus the wrapper switch.
# It writes only inside the output directory, which must exist and be empty.
#
# Output is planning evidence. It is not an admissible benchmark row (plan
# section 30.1): no quiet-host check, no repetitions, no A/A control.
set -u

out=${1:?usage: cargo_baseline.sh <empty-output-dir>}
out=$(cd "$out" && pwd) || exit 2
if [ -n "$(ls -A "$out")" ]; then
  echo "refusing: $out is not empty" >&2
  exit 2
fi
cd "$out" || exit 2

export RCH_CARGO_WRAPPER_BYPASS=1
export CARGO_INCREMENTAL=0
export CARGO_BUILD_JOBS="${FRC_BASELINE_JOBS:-16}"
export CARGO_TERM_COLOR=never
tc=${FRC_BASELINE_TOOLCHAIN:-nightly}
timefmt='wall=%e user=%U sys=%S maxrss_kb=%M'

log() { echo "$(date +%H:%M:%S) $*" >>"$out/progress.log"; }

fetch() { # name url [clone args...]
  local name=$1 url=$2
  shift 2
  git clone -q --depth 1 "$@" "$url" "$out/$name" 2>>"$out/fetch.err" || log "clone $name FAILED"
  mkdir -p "$out/$name/.rch"
  printf '[general]\nforce_local = true\n' >>"$out/$name/.rch/config.toml"
  (cd "$out/$name" && git rev-parse HEAD >>"$out/$name.rev" &&
    cargo "+$tc" fetch -q --locked 2>>"$out/fetch.err") || log "fetch $name FAILED"
}

run() { # label source-dir cargo-args...
  local label=$1 src=$2
  shift 2
  export CARGO_TARGET_DIR="$out/target-$label"
  uptime >>"$out/$label.load"
  (cd "$out/$src" && /usr/bin/time -a -o "$out/$label.time" -f "$timefmt" \
    cargo "+$tc" "$@" --locked --timings) >>"$out/$label.out" 2>&1
  echo "exit=$?" >>"$out/$label.time"
  cat "$CARGO_TARGET_DIR/cargo-timings/cargo-timing.html" >>"$out/$label.html" 2>/dev/null
  log "$label $(tr '\n' ' ' <"$out/$label.time")"
}

rustc "+$tc" -vV >>"$out/toolchain.txt"
nproc >>"$out/toolchain.txt"
fetch rg https://github.com/BurntSushi/ripgrep --branch 15.1.0
fetch ra https://github.com/rust-lang/rust-analyzer
(cd "$out/rg" && cargo "+$tc" -V) >>"$out/toolchain.txt" 2>&1
log "sources ready"

run rg-check rg check
run rg-dev rg build
run rg-release rg build --release
run ra-check ra check --bin rust-analyzer
run ra-dev ra build --bin rust-analyzer
run ra-release ra build --release --bin rust-analyzer

# Pass-level split of one large crate in both profiles.
passes() { # label target-label extra-args...
  local label=$1 target=$2
  shift 2
  touch "$out/ra/crates/hir-ty/src/lib.rs"
  (cd "$out/ra" && CARGO_TARGET_DIR="$out/target-$target" \
    cargo "+$tc" rustc --locked "$@" -p hir-ty --lib -- -Ztime-passes) >>"$out/$label.passes" 2>&1
  log "$label passes exit=$?"
}
passes hirty-dev ra-dev
passes hirty-release ra-release --release

# One-function edit in a mid-graph crate, incremental compilation on.
export CARGO_INCREMENTAL=1
export CARGO_TARGET_DIR="$out/target-ra-inc"
(cd "$out/ra" && cargo "+$tc" build --locked --bin rust-analyzer) >>"$out/ra-inc-seed.out" 2>&1
printf '\n#[allow(dead_code)]\nfn frc_probe_edit() -> u32 { 41 }\n' >>"$out/ra/crates/hir-ty/src/lib.rs"
run ra-inc ra build --bin rust-analyzer

du -sh "$out"/target-* >>"$out/sizes.txt" 2>/dev/null
log ALLDONE
