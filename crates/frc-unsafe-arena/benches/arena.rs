//! Ten million small nodes in an arena, in a vector and in boxes: `cargo bench -p frc-unsafe-arena`.
//!
//! For every variant: the time and the page faults to make the nodes, and the time to look them up in random order. Each
//! round runs every variant once, every second round in reverse order. The table shows the median of the rounds. `vector
//! again` is the same code as `vector`: any difference smaller than the one between these two means nothing.

use frc_unsafe_arena::{CHUNK, Pool, chunked, plain};
use frc_unsafe_sys::page_faults;
use std::sync::Arc;
use std::time::Instant;

const NODES: usize = 10_000_000;
const ROUNDS: usize = 6;

type Node = [u64; 3];

/// Nanoseconds per node to make it, page faults per 1,000 nodes, and nanoseconds per look-up.
type Costs = [f64; 3];

type Variant<'a> = (&'a str, Box<dyn Fn(&[u32]) -> Costs + 'a>);

/// Makes all nodes with `make`, and looks them up with `get` in the order of `order`.
fn measure<S, H>(mut store: S, order: &[u32], make: impl Fn(&mut S, u64) -> H, get: impl Fn(&S, &H) -> u64) -> Costs {
    // The table of handles is written once before the clock starts, so it costs no page faults later.
    let mut handles = Vec::new();
    handles.resize_with(NODES, || None);
    let (faults, start) = (page_faults().unwrap(), Instant::now());
    for (handle, n) in handles.iter_mut().zip(0..) {
        *handle = Some(make(&mut store, n));
    }
    let made = start.elapsed();
    let faults = page_faults().unwrap() - faults;
    // Shuffled beforehand, so that this measures the look-up and not the walk through `order`.
    let shuffled: Vec<H> = order.iter().map(|at| handles[*at as usize].take().unwrap()).collect();
    let start = Instant::now();
    let sum = shuffled.iter().fold(0_u64, |sum, handle| sum.wrapping_add(get(&store, handle)));
    let looked_up = start.elapsed();
    let nodes = NODES as u64;
    assert_eq!(sum, nodes * (nodes - 1) / 2);
    [
        made.as_nanos() as f64 / NODES as f64,
        faults as f64 * 1000.0 / NODES as f64,
        looked_up.as_nanos() as f64 / NODES as f64,
    ]
}

fn node(n: u64) -> Node {
    [n, 1, 2]
}

fn in_vector(order: &[u32]) -> Costs {
    let make = |store: &mut Vec<Node>, n| {
        store.push(node(n));
        store.len() as u32 - 1
    };
    measure(Vec::new(), order, make, |store, at| store[*at as usize][0])
}

fn in_boxes(order: &[u32]) -> Costs {
    measure((), order, |(), n| Box::new(node(n)), |(), node| node[0])
}

fn in_plain(order: &[u32]) -> Costs {
    let store = plain::Arena::new(&Pool::new());
    measure(store, order, |store, n| store.push(node(n)), |store, id| store[*id][0])
}

fn in_chunks(order: &[u32], pool: &Arc<Pool>) -> Costs {
    measure(chunked::Arena::new(pool), order, |store, n| store.push(node(n)), |store, id| store[*id][0])
}

fn main() {
    let mut order: Vec<u32> = (0..NODES as u32).collect();
    let mut random = 1_u64;
    for at in (1..NODES).rev() {
        random = random.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        order.swap(at, ((random >> 32) as usize) % (at + 1));
    }
    let used = Pool::new();
    in_chunks(&order, &used);
    let variants: [Variant<'_>; 7] = [
        ("vector", Box::new(in_vector)),
        ("vector again", Box::new(in_vector)),
        ("arena without unsafe code", Box::new(in_plain)),
        ("arena, new memory", Box::new(|order| in_chunks(order, &Pool::new()))),
        (
            "arena, touched ahead",
            Box::new(|order| {
                let pool = Pool::new();
                pool.prefault((NODES * size_of::<Node>()).div_ceil(CHUNK) + 1);
                in_chunks(order, &pool)
            }),
        ),
        ("arena, used memory", Box::new(|order| in_chunks(order, &used))),
        ("boxes", Box::new(in_boxes)),
    ];
    let mut results: [Vec<Costs>; 7] = Default::default();
    for round in 0..ROUNDS {
        for n in 0..variants.len() {
            let at = if round % 2 == 0 { n } else { variants.len() - 1 - n };
            results[at].push(variants[at].1(&order));
        }
    }
    println!("{NODES} nodes of {} bytes, median of {ROUNDS} rounds", size_of::<Node>());
    println!("{:<28}{:>14}{:>22}{:>16}", "", "ns to make", "faults per 1,000", "ns to look up");
    for ((name, _), rounds) in variants.iter().zip(&results) {
        let median = |cost: usize| {
            let mut values: Vec<f64> = rounds.iter().map(|costs| costs[cost]).collect();
            values.sort_by(f64::total_cmp);
            (values[(ROUNDS - 1) / 2] + values[ROUNDS / 2]) / 2.0
        };
        println!("{name:<28}{:>14.2}{:>22.3}{:>16.2}", median(0), median(1), median(2));
    }
}
