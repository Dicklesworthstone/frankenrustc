//! Hash maps, whose groups are searched with vector instructions.

use std::collections::{HashMap, HashSet};

fn main() {
    let mut map = HashMap::new();
    for (i, w) in "the quick brown fox jumps over the lazy dog the end".split(' ').enumerate() {
        map.entry(w.to_string()).or_insert_with(Vec::new).push(i);
    }
    let mut all: Vec<_> = map.iter().collect();
    all.sort();
    println!("{all:?}");
    let set: HashSet<u64> = (0..5000).map(|n| n * n % 1009).collect();
    let mut numbers: Vec<_> = set.into_iter().collect();
    numbers.sort_unstable();
    println!("{} {:?}", numbers.len(), &numbers[..20]);
    map.retain(|k, _| k.len() == 3);
    println!("{} {:?}", map.len(), map.remove("fox"));
}
