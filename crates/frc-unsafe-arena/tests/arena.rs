//! Both arenas against plain vectors, across borders of chunks, from several threads, and with wrong handles.
//!
//! Small enough for Miri: `MIRIFLAGS=-Zmiri-strict-provenance cargo miri test -p frc-unsafe-arena`.

use frc_unsafe_arena::{CHUNK, Id, Pool, Slice};
use std::fmt::Debug;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
use std::thread;

const STEPS: usize = if cfg!(miri) { 150 } else { 2_000 };
const SEEDS: u64 = if cfg!(miri) { 2 } else { 12 };

/// SplitMix64, by Sebastiano Vigna, in the public domain.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        mix(self.0)
    }

    fn below(&mut self, end: usize) -> usize {
        (self.next() % end as u64) as usize
    }
}

fn mix(n: u64) -> u64 {
    let n = (n ^ (n >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let n = (n ^ (n >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    n ^ (n >> 31)
}

/// How many values fill more than two chunks.
fn over_two_chunks<T>() -> usize {
    CHUNK / size_of::<T>() * 5 / 2
}

macro_rules! arena_tests {
    ($kind:ident) => {
        mod $kind {
            use super::*;
            use frc_unsafe_arena::$kind::Arena;

            /// Does the same random things to an arena and to vectors, and compares what can be read.
            fn compare<T: Copy + PartialEq + Debug>(seed: u64, make: fn(u64) -> T) {
                let mut random = Random(seed);
                let pool = Pool::new();
                let mut arena = Arena::new(&pool);
                let mut ones: Vec<(Id<T>, T)> = Vec::new();
                let mut lists: Vec<(Slice<T>, Vec<T>)> = Vec::new();
                let longest = CHUNK / size_of::<T>();
                for step in 0..STEPS {
                    let what = random.below(1000);
                    match what {
                        0..600 => {
                            let value = make(random.next());
                            ones.push((arena.push(value), value));
                        }
                        600..850 => {
                            let most = if random.below(60) == 0 { longest } else { longest.min(20) };
                            let values: Vec<T> = (0..random.below(most + 1)).map(|_| make(random.next())).collect();
                            lists.push((arena.push_slice(&values), values));
                        }
                        850..920 if !ones.is_empty() => {
                            let at = random.below(ones.len());
                            ones[at].1 = make(random.next());
                            arena[ones[at].0] = ones[at].1;
                        }
                        920..985 if !lists.is_empty() => {
                            let at = random.below(lists.len());
                            let (slice, values) = &mut lists[at];
                            if let Some(last) = values.last_mut() {
                                *last = make(random.next());
                                *arena[*slice].last_mut().unwrap() = *last;
                            }
                        }
                        985..997 => {
                            let mut writer = arena.share();
                            let reader = writer.reader();
                            let value = make(random.next());
                            ones.push((writer.push(value), value));
                            let values = [value; 3];
                            lists.push((writer.push_slice(&values), values.to_vec()));
                            for (id, value) in ones.iter().rev().take(20) {
                                assert!(reader[*id] == *value && writer[*id] == *value, "seed {seed}, step {step}");
                            }
                            for (slice, values) in lists.iter().rev().take(20) {
                                assert!(reader[*slice] == **values, "seed {seed}, step {step}, {slice:?}");
                            }
                            let Err(writer) = writer.into_arena() else { panic!("a reader is left") };
                            drop(reader);
                            arena = writer.into_arena().unwrap_or_else(|_| panic!("no reader is left"));
                        }
                        997.. => {
                            arena.reset();
                            assert!(arena.id(0).is_none());
                            ones.clear();
                            lists.clear();
                        }
                        _ => {}
                    }
                }
                for (id, value) in &ones {
                    assert!(arena[*id] == *value, "seed {seed}, {id:?}: {:?}, not {value:?}", arena[*id]);
                    assert_eq!(arena.id(id.index()), Some(*id));
                }
                for (slice, values) in &lists {
                    assert!(arena[*slice] == **values, "seed {seed}, {slice:?} is wrong");
                    assert_eq!((slice.len(), slice.is_empty()), (values.len(), values.is_empty()));
                }
            }

            #[test]
            fn random_use_matches_vectors() {
                for seed in 0..SEEDS {
                    compare::<u8>(seed, |n| n as u8);
                    compare::<u32>(seed, |n| n as u32);
                    // These sizes do not divide a chunk.
                    compare::<[u64; 3]>(seed, |n| [n, !n, n / 3]);
                    compare::<[u8; 100]>(seed, |n| [n as u8; 100]);
                }
            }

            #[test]
            fn values_stay_where_they_are() {
                let mut arena = Arena::new(&Pool::new());
                let before = arena.push([1_u64, 2, 3]);
                let mut writer = arena.share();
                let reader = writer.reader();
                let first = &reader[before];
                let last = (0..over_two_chunks::<[u64; 3]>() as u64).map(|n| writer.push([n; 3])).last().unwrap();
                assert!(*first == [1, 2, 3] && std::ptr::eq(first, &reader[before]));
                assert_eq!(reader[last], [last.index() as u64 - 1; 3]);
            }

            #[test]
            fn readers_see_whole_values_while_the_writer_adds() {
                let count = if cfg!(miri) { 300 } else { 400_000 };
                let value = |n: u32| [mix(n.into()); 3];
                let mut writer = Arena::new(&Pool::new()).share();
                // Relaxed, so that only the arena itself makes the values visible to the readers.
                let added = AtomicU32::new(0);
                let checked = AtomicUsize::new(0);
                thread::scope(|s| {
                    for seed in 0..3 {
                        let (reader, added, checked) = (writer.reader(), &added, &checked);
                        s.spawn(move || {
                            let mut random = Random(seed);
                            while added.load(Ordering::Relaxed) < count {
                                let newest = added.load(Ordering::Relaxed);
                                for index in [newest, random.below(newest as usize + 1) as u32] {
                                    if let Some(id) = reader.id(index) {
                                        assert_eq!(reader[id], value(index), "element {index}");
                                        checked.fetch_add(1, Ordering::Relaxed);
                                    }
                                }
                                thread::yield_now();
                            }
                        });
                    }
                    while checked.load(Ordering::Relaxed) == 0 {
                        // The first value, so that every run of this test has something to check.
                        if added.load(Ordering::Relaxed) == 0 {
                            writer.push(value(0));
                            added.store(1, Ordering::Relaxed);
                        }
                        thread::yield_now();
                    }
                    for index in 1..count {
                        assert_eq!(writer.push(value(index)).index(), index);
                        added.store(index + 1, Ordering::Relaxed);
                    }
                });
            }

            #[test]
            fn every_value_is_dropped_once() {
                struct Counted<'a>(&'a AtomicUsize);
                impl Drop for Counted<'_> {
                    fn drop(&mut self) {
                        self.0.fetch_add(1, Ordering::Relaxed);
                    }
                }
                let dropped = AtomicUsize::new(0);
                let many = over_two_chunks::<Counted<'_>>();
                let mut arena = Arena::new(&Pool::new());
                for _ in 0..many {
                    arena.push(Counted(&dropped));
                }
                arena.reset();
                assert_eq!(dropped.swap(0, Ordering::Relaxed), many);
                arena.push(Counted(&dropped));
                let mut writer = arena.share();
                writer.push(Counted(&dropped));
                let reader = writer.reader();
                drop(writer);
                assert_eq!(dropped.load(Ordering::Relaxed), 0);
                drop(reader);
                assert_eq!(dropped.load(Ordering::Relaxed), 2);
            }

            /// Uses the handles of one arena on another that has values at the same places.
            fn mix_up(use_it: impl FnOnce(&mut Arena<u32>, Id<u32>, Slice<u32>)) -> String {
                let pool = Pool::new();
                let (mut one, mut other) = (Arena::new(&pool), Arena::new(&pool));
                for arena in [&mut one, &mut other] {
                    arena.push(7);
                    arena.push_slice(&[8, 9]);
                }
                let (id, slice) = (one.push(1), one.push_slice(&[2, 3]));
                other.push(4);
                other.push_slice(&[5, 6]);
                match catch_unwind(AssertUnwindSafe(|| use_it(&mut other, id, slice))) {
                    Ok(()) => "accepted".into(),
                    Err(payload) => match payload.downcast::<String>() {
                        Ok(message) => *message,
                        Err(payload) => payload.downcast_ref::<&str>().unwrap().to_string(),
                    },
                }
            }

            #[cfg(debug_assertions)]
            #[test]
            fn a_wrong_handle_is_refused() {
                let refused = [
                    mix_up(|arena, id, _| drop(arena[id].to_string())),
                    mix_up(|arena, id, _| arena[id] = 0),
                    mix_up(|arena, _, slice| drop(arena[slice].to_vec())),
                    mix_up(|arena, _, slice| arena[slice][0] = 0),
                    mix_up(|arena, _, _| {
                        let old = arena.push(1);
                        arena.reset();
                        arena.push_slice(&[1; 20]);
                        arena[old] = 0;
                    }),
                ];
                for message in refused {
                    assert!(message.contains("another arena"), "{message}");
                }
            }

            #[cfg(not(debug_assertions))]
            #[test]
            fn a_wrong_handle_reaches_a_value_or_nothing() {
                assert_eq!(mix_up(|arena, id, slice| assert!(arena[id] == 4 && arena[slice] == [5, 6])), "accepted");
                let beyond = mix_up(|arena, id, _| {
                    arena.reset();
                    drop(arena[id].to_string());
                });
                assert_ne!(beyond, "accepted");
                let beyond = mix_up(|arena, _, slice| {
                    arena.reset();
                    arena.push_slice(&[1; 4]);
                    drop(arena[slice].to_vec());
                });
                assert_ne!(beyond, "accepted");
            }
        }
    };
}

arena_tests!(chunked);
arena_tests!(plain);

/// The handle of a value in another arena may lie in the gap that a slice leaves at the end of a chunk.
#[cfg(not(debug_assertions))]
#[test]
fn a_gap_before_a_slice_has_values() {
    use frc_unsafe_arena::chunked::Arena;
    let pool = Pool::new();
    let (mut one, mut other) = (Arena::<u32>::new(&pool), Arena::<u32>::new(&pool));
    other.push(1);
    let slice = other.push_slice(&vec![2; Arena::<u32>::LONGEST_SLICE]);
    let ids: Vec<_> = (0..Arena::<u32>::LONGEST_SLICE).map(|_| one.push(0)).collect();
    assert!(ids[1..].iter().all(|id| other[*id] == 2));
    assert_eq!(other[slice].len(), Arena::<u32>::LONGEST_SLICE);
}

#[test]
fn a_slice_fits_into_one_chunk_or_is_refused() {
    use frc_unsafe_arena::chunked::Arena;
    let mut arena = Arena::new(&Pool::new());
    arena.push(1_u32);
    let values: Vec<u32> = (0..=Arena::<u32>::LONGEST_SLICE as u32).collect();
    let whole = arena.push_slice(&values[1..]);
    assert_eq!(arena[whole], values[1..]);
    let payload = catch_unwind(AssertUnwindSafe(|| arena.push_slice(&values))).unwrap_err();
    assert!(payload.downcast_ref::<String>().unwrap().contains("longer than a chunk"));
}

#[test]
fn chunks_are_used_again() {
    use frc_unsafe_arena::chunked::Arena;
    let pool = Pool::new();
    assert_eq!(pool.reserved(), 0);
    let fill = |arena: &mut Arena<u64>| {
        for n in 0..over_two_chunks::<u64>() as u64 {
            arena.push(n);
        }
    };
    let mut arena = Arena::new(&pool);
    fill(&mut arena);
    let reserved = pool.reserved();
    assert!(reserved >= 3 * CHUNK && pool.warm_chunks() == 0);
    arena.reset();
    assert_eq!(pool.warm_chunks(), 2);
    fill(&mut arena);
    assert_eq!(pool.warm_chunks(), 0);
    drop(arena);
    assert_eq!(pool.warm_chunks(), 3);
    fill(&mut Arena::new(&pool));
    assert_eq!((pool.warm_chunks(), pool.reserved()), (3, reserved));
}

#[test]
fn a_helper_prepares_chunks_while_others_take_them() {
    use frc_unsafe_arena::chunked::Arena;
    let pool = Pool::new();
    pool.prefault(6);
    assert_eq!(pool.warm_chunks(), 6);
    let done = AtomicBool::new(false);
    thread::scope(|s| {
        s.spawn(|| {
            while !done.load(Ordering::Relaxed) {
                pool.prefault(2);
                thread::yield_now();
            }
        });
        let workers: Vec<_> = (0..3_u64)
            .map(|worker| {
                let pool = &pool;
                s.spawn(move || {
                    let mut arena = Arena::new(pool);
                    let ids: Vec<_> = (0..over_two_chunks::<u64>() as u64).map(|n| arena.push(n ^ worker)).collect();
                    assert!(ids.iter().zip(0..).all(|(id, n)| arena[*id] == n ^ worker));
                })
            })
            .collect();
        let results: Vec<_> = workers.into_iter().map(|worker| worker.join()).collect();
        done.store(true, Ordering::Relaxed);
        assert!(results.iter().all(Result::is_ok));
    });
    assert!(pool.warm_chunks() >= 2);
}

#[cfg(not(debug_assertions))]
#[test]
fn a_handle_has_four_bytes() {
    assert_eq!((size_of::<Id<String>>(), size_of::<Option<Id<String>>>(), size_of::<Slice<String>>()), (4, 4, 8));
}
