//! The lane beside rayon, in one process: `cargo bench -p frc-spark`.
//!
//! Each round runs every variant once, and every second round in reverse order. The table shows the median of the rounds.
//! `lane again` is the same code as `lane`: the difference between these two is what the machine adds, and any smaller
//! difference means nothing. A busy machine makes all numbers indicative at best.

use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_spark::{Config, Topology, Worker, join, par_map, session};
use std::hint::black_box;
use std::time::{Duration, Instant};

const ROUNDS: usize = 12;
const JOIN_DEPTH: u32 = 18;
const ITEMS: usize = 1_000_000;

/// Work of a few nanoseconds that the compiler cannot remove.
fn mix(mut n: u64, rounds: u32) -> u64 {
    for _ in 0..rounds {
        n = (n ^ (n >> 31)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    n
}

fn lane_joins(w: &Worker, depth: u32) {
    if depth > 0 {
        join(w, |w| lane_joins(w, depth - 1), |w| lane_joins(w, depth - 1));
    }
}

fn rayon_joins(depth: u32) {
    if depth > 0 {
        rayon::join(|| rayon_joins(depth - 1), || rayon_joins(depth - 1));
    }
}

/// The time of each measurement, in the order of [`NAMES`].
type Times = [Duration; 4];

const NAMES: [(&str, f64); 4] = [
    ("empty join, per join", ((1_u64 << JOIN_DEPTH) - 1) as f64),
    ("10^6 items of about 1 ns, per item", ITEMS as f64),
    ("10^6 items of about 200 ns, per item", ITEMS as f64),
    ("1,000 maps of 100 short items, per map", 1_000.0),
];

/// How often [`mix`] turns in an item of about 200 ns.
const LONG: u32 = 200;

fn timed(work: impl FnOnce()) -> Duration {
    let start = Instant::now();
    work();
    start.elapsed()
}

fn lane(w: &Worker, items: &[u64]) -> Times {
    [
        timed(|| lane_joins(w, JOIN_DEPTH)),
        timed(|| drop(black_box(par_map(w, items, |_| 1, |_, n| mix(*n, 1))))),
        timed(|| drop(black_box(par_map(w, items, |_| 200, |_, n| mix(*n, LONG))))),
        timed(|| {
            for chunk in items.chunks(100).take(1_000) {
                black_box(par_map(w, chunk, |_| 1, |_, n| mix(*n, 1)));
            }
        }),
    ]
}

fn rayon(items: &[u64]) -> Times {
    use rayon::prelude::*;
    [
        timed(|| rayon_joins(JOIN_DEPTH)),
        timed(|| drop(black_box(items.par_iter().map(|n| mix(*n, 1)).collect::<Vec<_>>()))),
        timed(|| drop(black_box(items.par_iter().map(|n| mix(*n, LONG)).collect::<Vec<_>>()))),
        timed(|| {
            for chunk in items.chunks(100).take(1_000) {
                black_box(chunk.par_iter().map(|n| mix(*n, 1)).collect::<Vec<_>>());
            }
        }),
    ]
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

fn main() {
    let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false).build().unwrap();
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    let cores = Topology::detect().choose(None).len();
    let items: Vec<u64> = (0..ITEMS as u64).collect();
    let load = std::fs::read_to_string("/proc/loadavg").unwrap_or_else(|_| "unknown".into());
    println!("{cores} cores, load before the start: {}", load.trim());

    let mut team = 1;
    loop {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(team).build().unwrap();
        let in_lane = |unpinned| {
            let config = Config { workers: Some(team), unpinned };
            session(&cx, &config, |w| lane(w, &items)).expect("nobody cancels").0
        };
        let variants: [(&str, &dyn Fn() -> Times); 4] = [
            ("lane", &|| in_lane(false)),
            ("lane again", &|| in_lane(false)),
            ("lane, unpinned", &|| in_lane(true)),
            ("rayon", &|| pool.install(|| rayon(&items))),
        ];
        let mut times = [const { Vec::new() }; 4];
        for round in 0..ROUNDS {
            for step in 0..variants.len() {
                let variant = if round % 2 == 0 { step } else { variants.len() - 1 - step };
                times[variant].push(variants[variant].1());
            }
        }
        println!("\n{team} workers, nanoseconds");
        println!("{:<42}{}", "", variants.map(|(name, _)| format!("{name:>16}")).concat());
        for (row, (name, count)) in NAMES.into_iter().enumerate() {
            let cell = |times: &Vec<Times>| {
                format!("{:>16.2}", median(times.iter().map(|times| times[row].as_nanos() as f64 / count).collect()))
            };
            println!("{name:<42}{}", times.each_ref().map(cell).concat());
        }
        if team == cores {
            break;
        }
        team = (team * 4).min(cores);
    }

    let empty: Vec<f64> = (0..50)
        .map(|_| timed(|| drop(session(&cx, &Config::default(), |_| ()).expect("nobody cancels"))).as_nanos() as f64)
        .collect();
    println!("\nan empty session: {:.0} ns", median(empty));
}
