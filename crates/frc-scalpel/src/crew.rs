//! Work that several threads can do at once.
//!
//! Scalpel starts no threads. Who calls it brings a [`Crew`], usually the workers of `frc-spark`. What falls into parts is
//! always cut in the same way, and the results are put together in the order of the parts. So nothing that comes out
//! depends on how many workers there are, or on who did what.

use std::sync::{Mutex, PoisonError};

/// What a worker calls for the number of its next part.
pub type Next<'n> = dyn FnMut() -> Option<usize> + 'n;

pub trait Crew {
    /// Calls `work` on this thread, or on several at once, and returns when all of them are done. Each gets a function that
    /// hands out the numbers below `count`, each of them once to whoever asks first.
    fn share(&self, count: usize, work: &(dyn Fn(&mut Next<'_>) + Sync));
}

/// The thread itself does everything, in the order of the numbers.
pub struct Alone;

impl Crew for Alone {
    fn share(&self, count: usize, work: &(dyn Fn(&mut Next<'_>) + Sync)) {
        let mut numbers = 0..count;
        work(&mut || numbers.next());
    }
}

/// Lets each worker do some of the parts below `count`. `work` returns what it did, with the number of each part, and something
/// that belongs to all of it. The results are in the order of the numbers, each with the place in the second list of what
/// belongs to it. The order of that list means nothing.
pub fn gather<T: Send, S: Send>(
    crew: &dyn Crew,
    count: usize,
    work: impl Fn(&mut Next<'_>) -> (Vec<(usize, T)>, S) + Sync,
) -> (Vec<(usize, T)>, Vec<S>) {
    let done = Mutex::new((Vec::with_capacity(count), Vec::new()));
    let run = |next: &mut Next<'_>| {
        let (parts, own) = work(next);
        let mut done = done.lock().unwrap_or_else(PoisonError::into_inner);
        let worker = done.1.len();
        done.0.extend(parts.into_iter().map(|(at, part)| (at, (worker, part))));
        done.1.push(own);
    };
    // One part is not worth waking anybody.
    if count > 1 {
        crew.share(count, &run)
    } else {
        Alone.share(count, &run)
    }
    let (mut parts, own) = done.into_inner().unwrap_or_else(PoisonError::into_inner);
    parts.sort_unstable_by_key(|&(at, _)| at);
    let is_whole = parts.len() == count && parts.iter().enumerate().all(|(n, &(at, _))| at == n);
    assert!(is_whole, "a part is missing or was done twice");
    (parts.into_iter().map(|(_, part)| part).collect(), own)
}

/// The same for parts that have nothing to do with each other.
pub fn each<T: Send>(crew: &dyn Crew, count: usize, act: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let (parts, _) = gather(crew, count, |next| (std::iter::from_fn(next).map(|at| (at, act(at))).collect(), ()));
    parts.into_iter().map(|(_, part)| part).collect()
}

/// Hands the numbers out in any order to any number of workers, one worker after the other. What comes out must not depend on
/// that.
#[cfg(test)]
pub(crate) struct Shuffled(std::cell::Cell<u64>);

#[cfg(test)]
impl Shuffled {
    pub fn new(seed: u64) -> Shuffled {
        Shuffled(seed.into())
    }

    /// SplitMix64, so that a failure can be repeated from its seed.
    fn below(&self, limit: usize) -> usize {
        let mut word = self.0.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
        self.0.set(word);
        word = (word ^ word >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        word = (word ^ word >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((word ^ word >> 31) % limit as u64) as usize
    }
}

#[cfg(test)]
impl Crew for Shuffled {
    fn share(&self, count: usize, work: &(dyn Fn(&mut Next<'_>) + Sync)) {
        let mut left: Vec<usize> = (0..count).collect();
        while !left.is_empty() {
            let mut most = 1 + self.below(left.len());
            work(&mut || {
                most = most.checked_sub(1)?;
                Some(left.swap_remove(self.below(left.len())))
            });
        }
        // One comes too late.
        work(&mut || None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn results_are_in_the_order_of_the_numbers() {
        let expected: Vec<_> = (0..40).map(|n| n * n).collect();
        assert_eq!(each(&Alone, 40, |n| n * n), expected);
        assert!((0..1000).all(|seed| each(&Shuffled::new(seed), 40, |n| n * n) == expected));
        // Otherwise the schedules show nothing.
        let order = |seed| {
            let order = Mutex::new(Vec::new());
            each(&Shuffled::new(seed), 40, |n| order.lock().unwrap().push(n));
            order.into_inner().unwrap()
        };
        assert!(order(1) != order(2) && !order(1).is_sorted());
    }
}
