//! Who sleeps, who looks for work, and who has to be woken.
//!
//! Waking a thread costs microseconds, so publishing a task wakes somebody only if nobody is looking for work already.
//! That is safe because of what a worker does when it stops looking:
//!
//! - It found something and was the last one looking: it wakes another worker, which looks for the rest.
//! - It found nothing: it announces that it sleeps, and only then looks a last time.
//!
//! A worker that accepts only urgent tasks waits for something else at the same time. It may be woken for an urgent task
//! and then leave without it, because the other thing has happened too. If urgent tasks are left, it has to call
//! [`Sleep::published_urgent`] for them. Otherwise nobody would look, although others sleep.
//!
//! The publisher writes the task and then reads the counts. The worker writes the counts and then reads the queues. With
//! a full fence between write and read on both sides, at least one of them sees the other.

use crate::Padded;
use crate::primitives::{AtomicBool, AtomicU32, Condvar, Mutex, MutexGuard, Ordering, store_load_fence};

/// What a worker does when somebody wakes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Accepts {
    /// It runs any task.
    Everything,
    /// It waits for something urgent and runs only urgent tasks meanwhile.
    Urgent,
}

// The counts share one word, so that a publisher needs one read. Ten bits each.
const URGENT_ASLEEP: u32 = 1;
const ASLEEP: u32 = 1 << 10;
const SEARCHING: u32 = 1 << 20;

/// The most workers that one [`Sleep`] can manage.
pub const MAX_WORKERS: usize = 1023;

/// The sleeping workers of a team.
pub struct Sleep {
    counts: Padded<AtomicU32>,
    dormitory: Mutex<Dormitory>,
    beds: Box<[Padded<Bed>]>,
}

struct Dormitory {
    /// The last to lie down is the first to be woken, because its caches are warm. Workers without a thread are at the
    /// bottom, so a thread is started only when all others are busy.
    sleepers: Vec<(usize, Accepts)>,
    /// Which workers have a thread.
    started: Vec<bool>,
}

struct Bed {
    asleep: AtomicBool,
    woken: Mutex<bool>,
    wake: Condvar,
}

impl Sleep {
    /// A team in which worker 0 is at work and all others have no thread yet.
    pub fn new(workers: usize) -> Self {
        assert!((1..=MAX_WORKERS).contains(&workers), "{workers} workers");
        let bed = |worker| Bed { asleep: AtomicBool::new(worker != 0), woken: Mutex::new(false), wake: Condvar::new() };
        Sleep {
            counts: Padded(AtomicU32::new((workers as u32 - 1) * ASLEEP)),
            dormitory: Mutex::new(Dormitory {
                sleepers: (1..workers).rev().map(|worker| (worker, Accepts::Everything)).collect(),
                started: (0..workers).map(|worker| worker == 0).collect(),
            }),
            beds: (0..workers).map(|worker| Padded(bed(worker))).collect(),
        }
    }

    /// Call this after a task was published. Returns a worker for which the caller has to start a thread. That worker
    /// counts as searching already.
    #[inline]
    #[must_use = "a worker without a thread has to be started"]
    pub fn published(&self) -> Option<usize> {
        store_load_fence();
        let counts = self.counts.0.load(Ordering::Relaxed);
        if (ASLEEP..SEARCHING).contains(&counts) { self.wake_any() } else { None }
    }

    /// The same after an urgent task was published.
    #[inline]
    #[must_use = "a worker without a thread has to be started"]
    pub fn published_urgent(&self) -> Option<usize> {
        store_load_fence();
        let counts = self.counts.0.load(Ordering::Relaxed);
        if !counts.is_multiple_of(ASLEEP) && self.wake_urgent() {
            return None;
        }
        if (ASLEEP..SEARCHING).contains(&counts) { self.wake_any() } else { None }
    }

    /// Call this when a worker starts to look for work.
    #[inline]
    pub fn search(&self, accepts: Accepts) {
        if accepts == Accepts::Everything {
            self.counts.0.fetch_add(SEARCHING, Ordering::Relaxed);
        }
    }

    /// Call this when the search is over, whether or not it found a task. The result is that of [`Sleep::published`].
    #[inline]
    #[must_use = "a worker without a thread has to be started"]
    pub fn searched(&self, accepts: Accepts) -> Option<usize> {
        if accepts == Accepts::Urgent {
            return None;
        }
        let before = self.counts.0.fetch_sub(SEARCHING, Ordering::Relaxed);
        // Whoever published meanwhile has relied on this worker. It leaves, so another one has to look.
        if before / SEARCHING == 1 && before % SEARCHING >= ASLEEP { self.wake_any() } else { None }
    }

    /// Sleeps in the middle of a search, until somebody wakes this worker. `stay_up` has to look once more at everything
    /// that the worker waits for. The search goes on afterwards.
    pub fn sleep(&self, worker: usize, accepts: Accepts, stay_up: impl FnOnce() -> bool) {
        let bed = &self.beds[worker].0;
        {
            let mut dormitory = self.dormitory();
            dormitory.sleepers.push((worker, accepts));
            bed.asleep.store(true, Ordering::Relaxed);
            match accepts {
                Accepts::Everything => self.counts.0.fetch_sub(SEARCHING - ASLEEP, Ordering::Relaxed),
                Accepts::Urgent => self.counts.0.fetch_add(URGENT_ASLEEP, Ordering::Relaxed),
            };
        }
        store_load_fence();
        if stay_up() && self.get_up(&mut self.dormitory(), worker) {
            return;
        }
        // If the worker wanted to stay up but was not in the list any more, its wake-up is on the way.
        let mut woken = bed.woken.lock().unwrap_or_else(|e| e.into_inner());
        while !*woken {
            woken = bed.wake.wait(woken).unwrap_or_else(|e| e.into_inner());
        }
        *woken = false;
    }

    /// Wakes one particular worker if it sleeps. Call this after something changed that it waits for.
    #[inline]
    pub fn wake(&self, worker: usize) {
        store_load_fence();
        if self.beds[worker].0.asleep.load(Ordering::Relaxed) {
            self.wake_sleeper(worker);
        }
    }

    /// Wakes all workers that have a thread.
    pub fn wake_all(&self) {
        store_load_fence();
        for worker in 0..self.beds.len() {
            self.wake_sleeper(worker);
        }
    }

    #[cold]
    fn wake_sleeper(&self, worker: usize) {
        let mut dormitory = self.dormitory();
        let up = dormitory.started[worker] && self.get_up(&mut dormitory, worker);
        drop(dormitory);
        if up {
            self.shake(worker);
        }
    }

    #[cold]
    fn wake_any(&self) -> Option<usize> {
        let mut dormitory = self.dormitory();
        if self.counts.0.load(Ordering::Relaxed) >= SEARCHING {
            return None;
        }
        let &(worker, _) = dormitory.sleepers.iter().rfind(|(_, accepts)| *accepts == Accepts::Everything)?;
        self.get_up(&mut dormitory, worker);
        let started = std::mem::replace(&mut dormitory.started[worker], true);
        drop(dormitory);
        if started {
            self.shake(worker);
            None
        } else {
            Some(worker)
        }
    }

    #[cold]
    fn wake_urgent(&self) -> bool {
        let mut dormitory = self.dormitory();
        let sleeper = dormitory.sleepers.iter().rfind(|(_, accepts)| *accepts == Accepts::Urgent).copied();
        let Some((worker, _)) = sleeper else { return false };
        self.get_up(&mut dormitory, worker);
        drop(dormitory);
        self.shake(worker);
        true
    }

    /// Takes a worker off the list. Returns false if somebody else did.
    fn get_up(&self, dormitory: &mut Dormitory, worker: usize) -> bool {
        let Some(at) = dormitory.sleepers.iter().rposition(|(sleeper, _)| *sleeper == worker) else { return false };
        let (_, accepts) = dormitory.sleepers.remove(at);
        self.beds[worker].0.asleep.store(false, Ordering::Relaxed);
        match accepts {
            Accepts::Everything => self.counts.0.fetch_add(SEARCHING - ASLEEP, Ordering::Relaxed),
            Accepts::Urgent => self.counts.0.fetch_sub(URGENT_ASLEEP, Ordering::Relaxed),
        };
        true
    }

    fn shake(&self, worker: usize) {
        let bed = &self.beds[worker].0;
        *bed.woken.lock().unwrap_or_else(|e| e.into_inner()) = true;
        bed.wake.notify_one();
    }

    fn dormitory(&self) -> MutexGuard<'_, Dormitory> {
        self.dormitory.lock().unwrap_or_else(|e| e.into_inner())
    }
}
