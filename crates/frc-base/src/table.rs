//! A hash set of handles that grows and never forgets. Reading takes no lock.
//!
//! A slot holds 32 bits of the hash and a handle, or zero. Slots are only ever filled, so a hit is always right. A miss
//! may be out of date, and is looked up again under the lock of its shard before anything is added.

use crate::primitives::{AtomicU32, AtomicU64, Mutex, OnceLock, Ordering, publish};
use crate::store::zeros;
use std::num::NonZero;
use std::sync::PoisonError;

const SHARDS: usize = if cfg!(feature = "loom-tests") { 1 } else { 256 };
/// Slots of a shard at first. They double whenever three quarters are full.
const FIRST: usize = if cfg!(feature = "loom-tests") { 2 } else { 256 };
/// Enough for all handles, even if a single shard gets them.
const SIZES: usize = if cfg!(feature = "loom-tests") { 4 } else { 24 };

pub(crate) struct Table {
    shards: Box<[Shard]>,
}

/// Aligned to 128 bytes, so that two shards never share a cache line, nor a pair of lines that is fetched together.
#[repr(align(128))]
struct Shard {
    /// The slots in use are `slots[size]`. Older ones stay, because others may still read them.
    size: AtomicU32,
    slots: [OnceLock<Box<[AtomicU64]>>; SIZES],
    filled: Filled,
}

/// How many slots are filled. Apart from the rest, because every insertion writes here.
#[repr(align(128))]
struct Filled(Mutex<usize>);

/// Looks for a handle whose value is the wanted one. Otherwise returns the empty slot where it belongs.
#[inline]
fn find(slots: &[AtomicU64], tag: u32, is_same: &impl Fn(NonZero<u32>) -> bool) -> Result<NonZero<u32>, usize> {
    let mask = slots.len() - 1;
    let mut at = tag as usize & mask;
    loop {
        let slot = slots[at].load(Ordering::Acquire);
        let Some(handle) = NonZero::new(slot as u32) else { return Err(at) };
        if (slot >> 32) as u32 == tag && is_same(handle) {
            return Ok(handle);
        }
        at = (at + 1) & mask;
    }
}

fn slot(tag: u32, handle: NonZero<u32>) -> u64 {
    u64::from(tag) << 32 | u64::from(handle.get())
}

impl Table {
    pub fn new() -> Self {
        let shard = |_| Shard {
            size: AtomicU32::new(0),
            slots: std::array::from_fn(|_| OnceLock::new()),
            filled: Filled(Mutex::new(0)),
        };
        Table { shards: (0..SHARDS).map(shard).collect() }
    }

    #[inline]
    fn place(&self, hash: u64) -> (&Shard, u32) {
        (&self.shards[(hash >> 56) as usize % SHARDS], (hash >> 24) as u32)
    }

    /// The handle of a value. May miss one that another worker is adding now.
    #[inline]
    pub fn get(&self, hash: u64, is_same: impl Fn(NonZero<u32>) -> bool) -> Option<NonZero<u32>> {
        let (shard, tag) = self.place(hash);
        let slots = shard.slots[shard.size.load(Ordering::Acquire) as usize].get()?;
        find(slots, tag, &is_same).ok()
    }

    /// The handle of a value. If there is none, the one that `make` returns is added. `make` runs under a lock.
    ///
    /// Also returns whether it was added.
    pub fn get_or_add(
        &self,
        hash: u64,
        is_same: impl Fn(NonZero<u32>) -> bool,
        make: impl FnOnce() -> NonZero<u32>,
    ) -> (NonZero<u32>, bool) {
        if let Some(handle) = self.get(hash, &is_same) {
            return (handle, false);
        }
        let (shard, tag) = self.place(hash);
        // If `make` panics, nothing has been added yet.
        let mut filled = shard.filled.0.lock().unwrap_or_else(PoisonError::into_inner);
        let size = shard.size.load(Ordering::Relaxed);
        let slots = shard.slots[size as usize].get_or_init(|| zeros(FIRST));
        let empty = match find(slots, tag, &is_same) {
            Ok(handle) => return (handle, false),
            Err(empty) => empty,
        };
        let handle = make();
        if (*filled + 1) * 4 > slots.len() * 3 {
            let more = zeros(slots.len() * 2);
            let old = slots.iter().map(|old| old.load(Ordering::Relaxed)).filter(|&old| old != 0);
            for new in old.chain([slot(tag, handle)]) {
                // All handles differ, so this looks for an empty slot only.
                if let Err(empty) = find(&more, (new >> 32) as u32, &|_| false) {
                    more[empty].store(new, Ordering::Relaxed);
                }
            }
            assert!(shard.slots[size as usize + 1].set(more).is_ok(), "a shard grows under its lock");
            shard.size.store(size + 1, Ordering::Release);
        } else {
            slots[empty].store(slot(tag, handle), publish());
        }
        *filled += 1;
        (handle, true)
    }

    /// How many handles there are.
    pub fn len(&self) -> usize {
        self.shards.iter().map(|shard| *shard.filled.0.lock().unwrap_or_else(PoisonError::into_inner)).sum()
    }
}
