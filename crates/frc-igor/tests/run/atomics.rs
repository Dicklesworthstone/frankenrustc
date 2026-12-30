//! Threads that change the same memory at the same time, with every atomic operation on every size.
//!
//! Nothing that this prints depends on who is faster: it is what all threads saw together, or how often something was seen
//! that must not happen. The argument is how often each thread does everything, an even number, or 0 for as often as it
//! takes to notice a mistake.

use std::hint::spin_loop;
use std::sync::Barrier;
use std::sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, Release, SeqCst};
use std::sync::atomic::{
    AtomicI8, AtomicI16, AtomicI32, AtomicI64, AtomicPtr, AtomicU8, AtomicU16, AtomicU32, AtomicU64, AtomicUsize, fence,
};
use std::thread;

const THREADS: usize = 4;

/// Does this on all threads at the same time, and adds up what they return.
fn together(work: impl Fn(usize) -> usize + Sync) -> usize {
    let start = Barrier::new(THREADS);
    thread::scope(|scope| {
        let one = |n| {
            let (start, work) = (&start, &work);
            scope.spawn(move || {
                start.wait();
                work(n)
            })
        };
        let all: Vec<_> = (0..THREADS).map(one).collect();
        all.into_iter().map(|thread| thread.join().unwrap()).sum()
    })
}

macro_rules! numbers {
    ($($name:ident $atomic:ident $int:ident)+) => {$(
        fn $name(rounds: usize) {
            // Nobody may touch what is beside it.
            let all = [90, 0, 90].map($atomic::new);
            let at = &all[1];
            let half = rounds / 2;

            // No two of them may find the same number.
            let low = |n: $int| usize::from(n as u8);
            let added = together(|_| (0..half).map(|_| low(at.fetch_add(1, Relaxed))).sum());
            together(|_| {
                for _ in 0..half {
                    at.fetch_add(3, SeqCst);
                }
                0
            });
            print!("{} {added} {}", stringify!($int), at.load(Relaxed));
            let taken = together(|_| (0..half).map(|_| low(at.fetch_sub(1, AcqRel))).sum());
            together(|_| {
                for _ in 0..half {
                    at.fetch_sub(5, Relaxed);
                    at.fetch_add(2, Relaxed);
                }
                0
            });
            print!(", {taken} {}", at.swap(0, SeqCst));

            // Each has a bit that the others leave alone.
            let wrong = together(|n| {
                let bit = 1 << n;
                let is_wrong = |_: &usize| {
                    let was = [
                        at.fetch_or(bit, AcqRel),
                        at.fetch_and(!bit, Acquire),
                        at.fetch_xor(bit, Release),
                        at.fetch_xor(bit, SeqCst),
                    ];
                    at.fetch_or(bit, Relaxed);
                    let first = at.load(Relaxed);
                    at.fetch_and(!bit, Relaxed);
                    let second = at.load(Relaxed);
                    at.fetch_xor(bit, Relaxed);
                    let third = at.load(Relaxed);
                    at.fetch_xor(bit, Relaxed);
                    was.map(|was| was & bit) != [0, bit, 0, bit] || [first, second, third].map(|n| n & bit) != [bit, 0, bit]
                };
                (0..rounds).filter(is_wrong).count()
            });
            let zeros = together(|_| (0..rounds).filter(|_| at.fetch_nand(!0, AcqRel) == 0).count());
            print!(", bits {wrong} {zeros} {}", at.load(Relaxed));

            // Around the place where signed and unsigned numbers have another order.
            let middle: $int = if <$int>::MIN == 0 { 1 << (<$int>::BITS - 1) } else { 0 };
            let far = 100_i64 << (<$int>::BITS - 8).min(16);
            let place = |n: usize, round: usize| {
                let distance = (round * THREADS + n) as i64 - (rounds * THREADS / 2) as i64;
                distance.clamp(-far, far) as $int
            };
            at.store(middle.wrapping_sub(far as $int), Release);
            let wrong = together(|n| {
                let is_wrong = |round: &usize| {
                    let new = middle.wrapping_add(place(n, *round));
                    let before = at.fetch_max(new, AcqRel);
                    at.load(Relaxed) < new.max(before)
                };
                (0..rounds).filter(is_wrong).count()
            });
            print!(", max {wrong} {}", at.load(Relaxed));
            at.store(middle.wrapping_add(far as $int), SeqCst);
            let wrong = together(|n| {
                let is_wrong = |round: &usize| {
                    let new = middle.wrapping_sub(place(n, *round));
                    let before = at.fetch_min(new, Relaxed);
                    at.load(Relaxed) > new.min(before)
                };
                (0..rounds).filter(is_wrong).count()
            });
            print!(", min {wrong} {}", at.load(Relaxed));

            // Five things change hands, and none may get lost or be there twice.
            at.store(0, Relaxed);
            let held = together(|n| 1 << (0..rounds).fold(n as $int + 1, |held, _| at.swap(held, AcqRel)));
            print!(", swap {:#b}", held + (1 << at.swap(0, Relaxed)));

            let wrong = together(|n| {
                let mut wrong = 0;
                for round in 0..rounds {
                    let mut now = at.load(Acquire);
                    loop {
                        let new = now.wrapping_add(1);
                        let is_weak = (round + n) % 2 == 0;
                        let found = if is_weak {
                            at.compare_exchange_weak(now, new, SeqCst, Relaxed)
                        } else {
                            at.compare_exchange(now, new, AcqRel, Acquire)
                        };
                        match found {
                            Ok(before) => {
                                wrong += usize::from(before != now);
                                break;
                            }
                            Err(other) => {
                                wrong += usize::from(!is_weak && other == now);
                                now = other;
                            }
                        }
                    }
                }
                wrong
            });
            print!(", exchange {wrong} {}", at.load(SeqCst));

            // All bytes of a number come from the same thread.
            at.store(0, Relaxed);
            let torn = together(|n| {
                let own = <$int>::from_ne_bytes([n as u8 + 1; size_of::<$int>()]);
                let is_torn = |round: &usize| {
                    at.store(own, if round % 2 == 0 { Release } else { SeqCst });
                    let bytes = at.load(Acquire).to_ne_bytes();
                    bytes.iter().any(|byte| *byte != bytes[0])
                };
                (0..rounds).filter(is_torn).count()
            });
            println!(", torn {torn}, beside {} {}", all[0].load(Relaxed), all[2].load(Relaxed));
        }
    )+};
}

numbers! {
    u8s AtomicU8 u8
    u16s AtomicU16 u16
    u32s AtomicU32 u32
    u64s AtomicU64 u64
    i8s AtomicI8 i8
    i16s AtomicI16 i16
    i32s AtomicI32 i32
    i64s AtomicI64 i64
}

/// A stack that everybody pushes to and pops from.
fn pointers(rounds: usize) {
    struct Node(usize, *mut Node);
    let top = AtomicPtr::new(std::ptr::null_mut::<Node>());
    let sent: usize = together(|n| {
        for round in 0..rounds {
            let node = Box::into_raw(Box::new(Node(round * THREADS + n, top.load(Relaxed))));
            // SAFETY: nobody else knows this node before the exchange took place.
            while let Err(now) = top.compare_exchange_weak(unsafe { (*node).1 }, node, Release, Relaxed) {
                unsafe { (*node).1 = now };
            }
        }
        rounds
    });
    let got = together(|_| {
        // Whoever takes the top takes all.
        let (mut at, mut sum) = (top.swap(std::ptr::null_mut(), Acquire), 0);
        while !at.is_null() {
            // SAFETY: the whole list belongs to this thread now.
            let node = unsafe { Box::from_raw(at) };
            (at, sum) = (node.1, sum + node.0);
        }
        sum
    });
    println!("pointers {sent} {got} {}", top.load(SeqCst).is_null());
}

/// Alone in what a processor hands to another one.
#[repr(align(128))]
struct Alone(AtomicUsize);

/// Two threads tell each other something and then look whether the other one did. How often did both see nothing? A
/// processor may let that happen, unless it is told that everything has one order.
fn missed(rounds: usize, tell_and_look: fn(&AtomicUsize, &AtomicUsize, usize) -> usize) -> usize {
    let (told, ready) = ([0; 2].map(|n| Alone(AtomicUsize::new(n))), [0; 2].map(|n| Alone(AtomicUsize::new(n))));
    let one = |n: usize| {
        let look = |round: usize| {
            ready[n].0.store(round, SeqCst);
            let mut tries = 0;
            while ready[1 - n].0.load(Acquire) < round {
                tries += 1;
                if tries % 1000 == 0 { thread::yield_now() } else { spin_loop() }
            }
            tell_and_look(&told[n].0, &told[1 - n].0, round) < round
        };
        (1..=rounds).map(look).collect::<Vec<_>>()
    };
    let (first, second) = thread::scope(|scope| {
        let first = scope.spawn(|| one(0));
        (one(1), first.join().unwrap())
    });
    first.into_iter().zip(second).filter(|both| *both == (true, true)).count()
}

fn main() {
    let rounds: Option<usize> = std::env::args().nth(1).map(|n| n.parse().unwrap());
    let rounds = rounds.filter(|n| *n != 0).unwrap_or(2000);
    for size in [u8s, u16s, u32s, u64s, i8s, i16s, i32s, i64s, pointers] {
        size(rounds);
    }
    let by_store = |own: &AtomicUsize, other: &AtomicUsize, round| {
        own.store(round, SeqCst);
        other.load(SeqCst)
    };
    let by_swap = |own: &AtomicUsize, other: &AtomicUsize, round| {
        own.swap(round, SeqCst);
        other.load(SeqCst)
    };
    let by_fence = |own: &AtomicUsize, other: &AtomicUsize, round| {
        own.store(round, Relaxed);
        fence(SeqCst);
        other.load(Relaxed)
    };
    println!(
        "missed {} {} {}",
        missed(20 * rounds, by_store),
        missed(20 * rounds, by_swap),
        missed(20 * rounds, by_fence)
    );
}
