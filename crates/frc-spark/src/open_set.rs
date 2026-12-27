//! `OpenSet`: work that is found while working.
//!
//! Discovering instances, expanding macros and checking bodies share one question: when can nothing more arrive? The
//! answer is the same for all three. Each item was found by an item before it, or came from a [`Producer`]. So the set is
//! complete when no item is waiting, none is running, and no producer is left.

use crate::lane::{Lane, Scope, scope};
use crate::{GRAIN, Worker};
use frc_unsafe_sync::Padded;
use std::collections::HashSet;
use std::hash::{BuildHasher, Hash, RandomState};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};

/// Items by key. Each key enters once, whoever finds it first.
///
/// The order in which items run depends on the schedule. Results have to be stored by key, never in order of arrival.
pub struct OpenSet<K, T> {
    /// The keys seen so far, spread over several locks by their hash.
    seen: Box<[Padded<Mutex<HashSet<K>>>]>,
    hasher: RandomState,
    outside: Mutex<Outside<T>>,
    /// Producers that may still add items, and one for the set itself. Zero means complete.
    producers: AtomicUsize,
}

/// What came from producers and was not taken yet.
struct Outside<T> {
    items: Vec<T>,
    /// The worker that drains the set, once there is one.
    drainer: Option<(Arc<Lane>, usize)>,
}

/// The number of locks. More than the workers of any machine we know, so that two rarely meet.
const SHARDS: usize = 256;

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|e| e.into_inner())
}

impl<K: Hash + Eq, T> Default for OpenSet<K, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Hash + Eq, T> OpenSet<K, T> {
    /// An empty set that is open.
    pub fn new() -> Self {
        OpenSet {
            seen: (0..SHARDS).map(|_| Padded(Mutex::new(HashSet::new()))).collect(),
            hasher: RandomState::new(),
            outside: Mutex::new(Outside { items: Vec::new(), drainer: None }),
            producers: AtomicUsize::new(1),
        }
    }

    /// Lets somebody else add items: another task, or a thread outside of the session. The set stays open until this
    /// producer and its clones are dropped. Returns `None` if the set is complete already. While an item runs, it is not.
    pub fn producer(&self) -> Option<Producer<'_, K, T>> {
        let more = |producers| if producers == 0 { None } else { Some(producers + 1) };
        self.producers.try_update(Ordering::Relaxed, Ordering::Relaxed, more).ok()?;
        Some(Producer { set: self })
    }

    /// Whether this key is new.
    fn is_first(&self, key: K) -> bool {
        let shard = self.hasher.hash_one(&key) as usize % SHARDS;
        lock(&self.seen[shard].0).insert(key)
    }

    /// Runs `f` once for each key, on all workers, until the set is complete. `f` can add further items. `cost` estimates
    /// the time for one item in nanoseconds.
    ///
    /// # Panics
    ///
    /// If the set was drained before.
    pub fn drain(
        &self,
        w: &Worker,
        cost: impl Fn(&T) -> u32 + Sync,
        f: impl Fn(&Worker, T, &mut Found<'_, K, T>) + Sync,
    ) where
        K: Send,
        T: Send,
    {
        {
            let mut outside = lock(&self.outside);
            assert!(outside.drainer.is_none(), "a set is drained once");
            outside.drainer = Some((Arc::clone(w.lane()), w.index()));
        }
        let drain = Drain { set: self, cost, f };
        let drain = &drain;
        scope(w, w.priority(), |tasks| {
            loop {
                let items = std::mem::take(&mut lock(&self.outside).items);
                if !items.is_empty() {
                    drain.work(tasks, w, items);
                } else if tasks.is_over() && self.close() {
                    break;
                }
                w.checkpoint();
                w.work_until(w.priority(), || {
                    !lock(&self.outside).items.is_empty()
                        || w.is_cancelled()
                        || (tasks.is_over() && self.producers.load(Ordering::Acquire) == 1)
                });
            }
        });
    }

    /// Completes the set if no producer is left and nothing has arrived, given that no item is running. The lock keeps a
    /// new producer from adding an item and leaving again between the two checks.
    fn close(&self) -> bool {
        let outside = lock(&self.outside);
        outside.items.is_empty() && self.producers.compare_exchange(1, 0, Ordering::Acquire, Ordering::Relaxed).is_ok()
    }

    fn wake_drainer(&self) {
        let drainer = lock(&self.outside).drainer.clone();
        if let Some((lane, worker)) = drainer {
            lane.wake(worker);
        }
    }
}

struct Drain<'a, K, T, Cost, F> {
    set: &'a OpenSet<K, T>,
    cost: Cost,
    f: F,
}

impl<K, T, Cost, F> Drain<'_, K, T, Cost, F>
where
    K: Hash + Eq + Send,
    T: Send,
    Cost: Fn(&T) -> u32 + Sync,
    F: Fn(&Worker, T, &mut Found<'_, K, T>) + Sync,
{
    /// Runs `items` and all they lead to. Gives half of the waiting ones away when somebody can use them, as `par_map`
    /// does.
    fn work<'scope>(&'scope self, tasks: Scope<'scope, '_>, w: &Worker, mut items: Vec<T>) {
        let mut spent = 0;
        while let Some(item) = items.pop() {
            spent += u64::from((self.cost)(&item)).max(1);
            if spent >= GRAIN {
                spent = 0;
                w.checkpoint();
                if !items.is_empty() && w.is_hungry() {
                    let rest = items.split_off(items.len() / 2);
                    tasks.spawn(w, move |w| self.work(tasks, w, rest));
                }
            }
            (self.f)(w, item, &mut Found { set: self.set, items: &mut items });
        }
    }
}

/// Adds the items that a running item has found.
pub struct Found<'a, K, T> {
    set: &'a OpenSet<K, T>,
    items: &'a mut Vec<T>,
}

impl<K: Hash + Eq, T> Found<'_, K, T> {
    /// Adds the item if its key is new. Returns whether it was.
    pub fn insert(&mut self, key: K, item: impl FnOnce() -> T) -> bool {
        let first = self.set.is_first(key);
        if first {
            self.items.push(item());
        }
        first
    }
}

/// Adds items from outside, and holds the set open.
pub struct Producer<'a, K: Hash + Eq, T> {
    set: &'a OpenSet<K, T>,
}

impl<K: Hash + Eq, T> Producer<'_, K, T> {
    /// Adds the item if its key is new. Returns whether it was.
    pub fn insert(&self, key: K, item: impl FnOnce() -> T) -> bool {
        let first = self.set.is_first(key);
        if first {
            let item = item();
            lock(&self.set.outside).items.push(item);
            self.set.wake_drainer();
        }
        first
    }
}

impl<K: Hash + Eq, T> Clone for Producer<'_, K, T> {
    fn clone(&self) -> Self {
        self.set.producers.fetch_add(1, Ordering::Relaxed);
        Producer { set: self.set }
    }
}

impl<K: Hash + Eq, T> Drop for Producer<'_, K, T> {
    fn drop(&mut self) {
        // Only the set itself is left.
        if self.set.producers.fetch_sub(1, Ordering::Release) == 2 {
            self.set.wake_drainer();
        }
    }
}
