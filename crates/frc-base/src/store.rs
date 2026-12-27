//! Words that stay where they are. Any number of workers add words at the same time, and nobody takes a lock to read.
//!
//! All words are atomics, so there is no unsafe code here. A relaxed load is an ordinary load on x86-64 and AArch64.
//! Who writes words passes their place on by a release store or a lock, and that makes them visible to the reader.

use crate::primitives::{AtomicU32, AtomicU64, Ordering};
use std::sync::OnceLock;

/// Words in a chunk: 1 MiB.
const CHUNK: u32 = if cfg!(feature = "loom-tests") { 8 } else { 1 << 17 };
/// Enough for 2^31 words.
const CHUNKS: u32 = if cfg!(feature = "loom-tests") { 8 } else { 1 << 14 };
/// Words that a worker takes at a time, so that workers seldom meet at the counter and never write to the same line.
const BLOCK: u32 = if cfg!(feature = "loom-tests") { 2 } else { 1 << 10 };

pub(crate) struct Store {
    chunks: Box<[OnceLock<Box<[AtomicU64]>>]>,
    /// All words below are given away.
    next: AtomicU32,
}

/// Words of one store that a worker has taken and not used yet.
#[derive(Default)]
pub(crate) struct Block {
    next: u32,
    end: u32,
}

pub(crate) fn zeros(count: usize) -> Box<[AtomicU64]> {
    (0..count).map(|_| AtomicU64::new(0)).collect()
}

impl Store {
    pub fn new() -> Self {
        Store { chunks: (0..CHUNKS).map(|_| OnceLock::new()).collect(), next: AtomicU32::new(0) }
    }

    /// Writes at least one word, all beside each other, and returns the place of the first.
    ///
    /// Panics if there are more words than a chunk has, or if the store is full.
    pub fn push(&self, block: &mut Block, words: impl ExactSizeIterator<Item = u64>) -> u32 {
        let count = u32::try_from(words.len()).unwrap_or(u32::MAX);
        if block.end - block.next < count {
            *block = self.take(count);
        }
        let start = block.next;
        block.next += count;
        for (place, word) in self.words(start, count).iter().zip(words) {
            place.store(word, Ordering::Relaxed);
        }
        start
    }

    #[cold]
    fn take(&self, count: u32) -> Block {
        assert!(count <= CHUNK, "a list of {count} words is longer than a chunk");
        let size = count.next_multiple_of(BLOCK);
        let mut next = self.next.load(Ordering::Relaxed);
        let start = loop {
            // A block lies in one chunk.
            let start = if next % CHUNK + size > CHUNK { next.next_multiple_of(CHUNK) } else { next };
            assert!(start <= CHUNKS * CHUNK - size, "the store is full");
            match self.next.compare_exchange_weak(next, start + size, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => break start,
                Err(now) => next = now,
            }
        };
        self.open(start / CHUNK);
        // Filling a chunk with zeros takes about 100 µs. Whoever passes the middle of one prepares the next, so that
        // nobody waits for it.
        let within = start % CHUNK;
        if (within..within + size).contains(&(CHUNK / 2)) {
            self.open(start / CHUNK + 1);
        }
        Block { next: start, end: start + size }
    }

    fn open(&self, chunk: u32) {
        if let Some(chunk) = self.chunks.get(chunk as usize) {
            chunk.get_or_init(|| zeros(CHUNK as usize));
        }
    }

    /// Words that [`Store::push`] has written together. A wrong place gives other words or panics.
    #[inline]
    pub fn words(&self, start: u32, count: u32) -> &[AtomicU64] {
        let chunk = self.chunks[(start / CHUNK) as usize].get().expect("a place in this store");
        &chunk[(start % CHUNK) as usize..][..count as usize]
    }
}

#[cfg(all(test, not(feature = "loom-tests")))]
mod tests {
    use super::*;

    fn read(store: &Store, start: u32, count: u32) -> Vec<u64> {
        store.words(start, count).iter().map(|word| word.load(Ordering::Relaxed)).collect()
    }

    /// Lists of all lengths around the sizes of a block and of a chunk, by two workers in turn.
    #[test]
    fn lists_keep_their_words() {
        let store = Store::new();
        let mut blocks = [Block::default(), Block::default()];
        let lengths = [1, 2, BLOCK - 1, BLOCK, BLOCK + 1, 3, CHUNK / 2 + 1, CHUNK - 1, CHUNK, 1, CHUNK, 5];
        let mut lists = Vec::new();
        for (n, count) in lengths.into_iter().cycle().take(5 * lengths.len()).enumerate() {
            let words = (n as u64) << 32..((n as u64) << 32) + u64::from(count);
            let words: Vec<u64> = words.collect();
            lists.push((store.push(&mut blocks[n % 2], words.iter().copied()), words));
        }
        for (start, words) in &lists {
            assert!(read(&store, *start, words.len() as u32) == *words, "the list at {start}");
        }
        let mut places: Vec<_> = lists.iter().map(|(start, words)| (*start, *start + words.len() as u32)).collect();
        places.sort_unstable();
        assert!(places.is_sorted_by(|a, b| a.1 <= b.0), "two lists share words");
    }

    #[test]
    #[should_panic(expected = "longer than a chunk")]
    fn a_list_longer_than_a_chunk_is_refused() {
        Store::new().push(&mut Block::default(), (0..CHUNK as usize + 1).map(|n| n as u64));
    }

    #[test]
    #[should_panic(expected = "the store is full")]
    fn a_full_store_says_so() {
        let store = Store::new();
        store.next.store(CHUNKS * CHUNK, Ordering::Relaxed);
        store.push(&mut Block::default(), std::iter::once(1));
    }
}
