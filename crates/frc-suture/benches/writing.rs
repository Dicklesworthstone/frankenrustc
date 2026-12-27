//! Spike K4: 100,000 functions with relocations, about 100 MB, laid out, written, hashed and signed:
//! `cargo bench -p frc-suture`.
//!
//! The target is 50 ms on 36 cores. Every round runs every variant once, every second round in reverse order, and the
//! tables show medians. `write again` is the same code as `write`: a difference smaller than the one between these two
//! means nothing. The last program of each variant is run, and has to end with the right code.
//!
//! The files go to the folder in `FRC_BENCH_DIR`, or into the target folder.

// The tests use the parts of this module that the bench does not.
#[allow(dead_code)]
#[path = "../tests/chain/mod.rs"]
mod chain;

use chain::{Built, Program, Random, System, run, with_workers};
use frc_suture::{Costs, Edit, Signature, Way, patch};
use frc_unsafe_sys::page_faults;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

const FUNCTIONS: usize = 100_000;
const MEAN: usize = 1000;
const ROUNDS: usize = 10;

struct Variant {
    name: &'static str,
    way: Way,
    /// macOS needs them. On Linux this shows what they would cost.
    hashes: bool,
}

const VARIANTS: [Variant; 5] = [
    Variant { name: "write", way: Way::Write, hashes: true },
    Variant { name: "write again", way: Way::Write, hashes: true },
    Variant { name: "map", way: Way::Map, hashes: true },
    Variant { name: "write, no hashes", way: Way::Write, hashes: false },
    Variant { name: "map, no hashes", way: Way::Map, hashes: false },
];

struct Round {
    layout: Duration,
    costs: Costs,
    total: Duration,
    faults: u64,
}

fn rounds(system: System, program: &Program, folder: &Path, workers: Option<usize>, count: usize) -> Vec<Vec<Round>> {
    let pieces = program.pieces();
    // macOS does not start a program without a signature, and a run checks each variant.
    let variants: Vec<&Variant> = VARIANTS.iter().filter(|one| one.hashes || system != System::MacA64).collect();
    let mut results: Vec<Vec<Round>> = variants.iter().map(|_| Vec::new()).collect();
    for round in 0..count {
        for n in 0..variants.len() {
            let at = if round % 2 == 0 { n } else { variants.len() - 1 - n };
            let path = folder.join(format!("chain-{at}"));
            results[at].push(with_workers(workers, |w| {
                let (start, faults) = (Instant::now(), page_faults().unwrap());
                let mut built = Built::new(w, system, &pieces);
                let layout = start.elapsed();
                if variants[at].hashes && built.signature.is_none() {
                    built.signature = Some(Signature { identity: "chain", at: built.len, text: built.len });
                }
                let costs = built.write(w, &path, &pieces, variants[at].way).unwrap();
                Round { layout, costs, total: start.elapsed(), faults: page_faults().unwrap() - faults }
            }));
        }
    }
    println!(
        "\n{} workers\n{:<18}{:>9}{:>9}{:>9}{:>9}{:>9}{:>9}{:>12}{:>9}{:>9}{:>10}",
        workers.map_or("all".into(), |count| count.to_string()),
        "median, ms",
        "layout",
        "create",
        "units",
        "sign",
        "publish",
        "total",
        "| CPU: fill",
        "hash",
        "write",
        "faults"
    );
    for (at, (variant, rounds)) in variants.iter().zip(&results).enumerate() {
        let ms = |of: &dyn Fn(&Round) -> Duration| median(rounds.iter().map(|round| of(round).as_secs_f64() * 1e3));
        println!(
            "{:<18}{:>9.2}{:>9.2}{:>9.2}{:>9.2}{:>9.2}{:>9.2}{:>12.1}{:>9.1}{:>9.1}{:>10}",
            variant.name,
            ms(&|round| round.layout),
            ms(&|round| round.costs.create),
            ms(&|round| round.costs.units),
            ms(&|round| round.costs.sign),
            ms(&|round| round.costs.publish),
            ms(&|round| round.total),
            ms(&|round| round.costs.work[0]),
            ms(&|round| round.costs.work[1]),
            ms(&|round| round.costs.work[2]),
            median(rounds.iter().map(|round| round.faults as f64)),
        );
        let status = run(&folder.join(format!("chain-{at}")));
        assert_eq!(status.code(), Some(program.exit_code()), "{}: {status}", variant.name);
    }
    results
}

fn median(values: impl Iterator<Item = f64>) -> f64 {
    let mut values: Vec<f64> = values.collect();
    values.sort_by(f64::total_cmp);
    (values[(values.len() - 1) / 2] + values[values.len() / 2]) / 2.0
}

fn main() {
    let system = System::here().expect("Suture writes programs for Linux and for macOS on AArch64");
    let folder = std::env::var_os("FRC_BENCH_DIR").map_or(env!("CARGO_TARGET_TMPDIR").into(), PathBuf::from);
    let mut program = Program::new(system, FUNCTIONS, MEAN, 1);
    let bytes: usize = program.code.iter().map(Vec::len).sum();
    println!("{FUNCTIONS} functions, {:.1} MB, {ROUNDS} rounds, in {}", bytes as f64 / 1e6, folder.display());
    let results = rounds(system, &program, &folder, None, ROUNDS);
    let best = results.iter().map(|rounds| median(rounds.iter().map(|round| round.total.as_secs_f64() * 1e3)));
    println!("fastest way: {:.1} ms, target 50 ms", best.fold(f64::INFINITY, f64::min));
    rounds(system, &program, &folder, Some(1), 2);

    // One function changes, in the last file of the first variant.
    let path = folder.join("chain-0");
    let built = with_workers(None, |w| {
        let pieces = program.pieces();
        let built = Built::new(w, system, &pieces);
        built.write(w, &path, &pieces, Way::Write).unwrap();
        built
    });
    let mut random = Random(2);
    let times = (0..50).map(|_| {
        let (piece, number) = (1 + random.below(FUNCTIONS), random.below(4096) as u32);
        program.numbers[piece] = number;
        let edit = Edit { at: built.place(piece), bytes: &system.add(number) };
        let start = Instant::now();
        patch(&path, &path, &[edit], built.signature.as_ref()).unwrap();
        let time = start.elapsed().as_secs_f64() * 1e3;
        assert_eq!(run(&path).code(), Some(program.exit_code()));
        time
    });
    println!("\none function patched in a clone, and published: {:.2} ms, median of 50", median(times));
}
