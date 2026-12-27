//! Where chunks come from and go back to.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::ptr::NonNull;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// The size of a chunk in bytes, and its alignment: one huge page. Small under Miri, where memory is dear.
pub const CHUNK: usize = if cfg!(miri) { 1 << 10 } else { 2 << 20 };

/// How many chunks are reserved at a time.
const CHUNKS: usize = if cfg!(miri) { 4 } else { 32 };

const RESERVATION: usize = CHUNK * CHUNKS;

fn reservation() -> Layout {
    Layout::from_size_align(RESERVATION, CHUNK).expect("the alignment is a power of two, and the size is moderate")
}

/// The smallest page that a supported system has.
const PAGE: usize = 4096;

/// A supply of chunks for any number of arenas and threads.
///
/// Memory stays with the pool until the pool and all its arenas are gone.
#[derive(Default)]
pub struct Pool {
    supply: Mutex<Supply>,
}

#[derive(Default)]
struct Supply {
    /// Free chunks that were in use before or were touched ahead. They cost no page faults.
    warm: Vec<Chunk>,
    /// Free chunks that nobody has touched.
    cold: Vec<Chunk>,
    /// The first chunk of every reservation.
    reservations: Vec<Chunk>,
}

/// The address of [`CHUNK`] bytes that belong to whoever has this value.
pub(crate) struct Chunk(pub NonNull<u8>);

// SAFETY: this is memory with one owner. Nothing about it depends on the thread.
unsafe impl Send for Chunk {}

impl Pool {
    /// An empty pool. It reserves memory when the first chunk is asked for.
    pub fn new() -> Arc<Pool> {
        Arc::default()
    }

    /// Makes sure that `chunks` free chunks have been touched, so that whoever takes them meets no page faults.
    ///
    /// This is work for a helper that has nothing better to do. Others can use the pool in the meantime.
    pub fn prefault(&self, chunks: usize) {
        while let Some(chunk) = self.untouched(chunks) {
            for at in (0..CHUNK).step_by(PAGE) {
                // SAFETY: `at` lies inside the chunk, which nobody else has. A volatile write is not optimized away.
                unsafe { chunk.0.add(at).write_volatile(0) };
            }
            self.give(chunk);
        }
    }

    /// Takes a chunk to touch, unless `enough` free ones are warm.
    fn untouched(&self, enough: usize) -> Option<Chunk> {
        let mut supply = self.supply();
        if supply.warm.len() >= enough { None } else { Some(supply.take_cold()) }
    }

    /// How many bytes the pool has reserved. Untouched pages of them occupy no memory.
    pub fn reserved(&self) -> usize {
        self.supply().reservations.len() * RESERVATION
    }

    /// How many free chunks cost no page faults.
    pub fn warm_chunks(&self) -> usize {
        self.supply().warm.len()
    }

    pub(crate) fn take(&self) -> Chunk {
        let mut supply = self.supply();
        supply.warm.pop().unwrap_or_else(|| supply.take_cold())
    }

    pub(crate) fn give(&self, chunk: Chunk) {
        self.supply().warm.push(chunk);
    }

    fn supply(&self) -> MutexGuard<'_, Supply> {
        // No operation leaves the lists half changed.
        self.supply.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Supply {
    fn take_cold(&mut self) -> Chunk {
        if self.cold.is_empty() {
            // SAFETY: the size is not zero.
            let start =
                NonNull::new(unsafe { alloc(reservation()) }).unwrap_or_else(|| handle_alloc_error(reservation()));
            advise(start);
            self.reservations.push(Chunk(start));
            // SAFETY: every offset lies inside the reservation.
            self.cold.extend((0..CHUNKS).rev().map(|n| Chunk(unsafe { start.add(n * CHUNK) })));
        }
        self.cold.pop().expect("a reservation has chunks")
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        // Every arena keeps its pool alive, so all chunks are back.
        let supply = self.supply.get_mut().unwrap_or_else(PoisonError::into_inner);
        for start in supply.reservations.drain(..) {
            // SAFETY: the memory was allocated with this layout, and nobody uses it any more.
            unsafe { dealloc(start.0.as_ptr(), reservation()) };
        }
    }
}

/// Asks for huge pages. This is a wish: a system without them ignores it, and nothing depends on the answer.
#[cfg(all(target_os = "linux", not(miri)))]
fn advise(start: NonNull<u8>) {
    use std::ffi::{c_int, c_void};
    const MADV_HUGEPAGE: c_int = 14;
    unsafe extern "C" {
        fn madvise(start: *mut c_void, len: usize, advice: c_int) -> c_int;
    }
    // SAFETY: the range is one allocation of ours, and this advice changes no contents.
    unsafe { madvise(start.as_ptr().cast(), RESERVATION, MADV_HUGEPAGE) };
}

#[cfg(not(all(target_os = "linux", not(miri))))]
fn advise(_start: NonNull<u8>) {}
