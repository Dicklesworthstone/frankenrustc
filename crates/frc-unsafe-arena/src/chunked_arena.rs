//! Arenas in chunks.
//!
//! The rules that the unsafe code relies on:
//!
//! 1. Every element with an index below `len` has a value, in a chunk that its entry of `chunks` points to.
//! 2. Only one thread at a time adds elements. It writes the element first and stores `len` afterwards with `Release`.
//!    Whoever reads an element has loaded `len` with `Acquire` before, and so sees the element and its chunk.
//! 3. An element below `len` changes, and `len` shrinks, only through `&mut Table`, when nobody has a reference.

use crate::handle::{Id, Mark, Slice};
use crate::pool::{CHUNK, Chunk, Pool};
use std::marker::PhantomData;
use std::ops::IndexMut;
use std::ptr::{self, NonNull};
use std::sync::Arc;
use std::sync::atomic::{AtomicPtr, AtomicU32, Ordering};

struct Table<T> {
    /// One entry for every chunk that an index can reach. Entries that were never used are null.
    chunks: Box<[AtomicPtr<T>]>,
    len: AtomicU32,
    mark: Mark,
    pool: Arc<Pool>,
    /// The table owns values. This decides whether threads may share it.
    owns: PhantomData<T>,
}

impl<T> Table<T> {
    /// How many elements fit into a chunk. The compiler turns the division by a power of two into a shift.
    const PER_CHUNK: u32 = {
        assert!(size_of::<T>() != 0, "values without a size need no arena");
        assert!(size_of::<T>() <= CHUNK && align_of::<T>() <= CHUNK, "the values are larger than a chunk");
        (CHUNK / size_of::<T>()) as u32
    };

    /// How many chunks 32-bit indices can reach. Miri's chunks are so small that it would be too many.
    const MOST_CHUNKS: u32 = if cfg!(miri) { 256 } else { u32::MAX.div_ceil(Self::PER_CHUNK) };

    fn new(pool: &Arc<Pool>) -> Self {
        let chunks = Box::new_zeroed_slice(Self::MOST_CHUNKS as usize);
        // SAFETY: zeros are a null pointer. Taken from the system as zeros, the unused entries occupy no memory.
        let chunks = unsafe { chunks.assume_init() }; // ubs:ignore[rust.unsafe-memory.assume-init]
        Table { chunks, len: AtomicU32::new(0), mark: Mark::new(), pool: Arc::clone(pool), owns: PhantomData }
    }

    /// The place of an element.
    ///
    /// # Safety
    ///
    /// The chunk of the element exists, and the caller knows it: it has seen a `len` above `index`, or it is the thread
    /// that adds elements.
    unsafe fn place(&self, index: u32) -> *mut T {
        let chunk = self.chunks[(index / Self::PER_CHUNK) as usize].load(Ordering::Relaxed);
        // SAFETY: the chunk exists and has `PER_CHUNK` elements.
        unsafe { chunk.add((index % Self::PER_CHUNK) as usize) }
    }

    /// Makes sure that the chunk of this element exists, which is the first one in its chunk.
    #[cold]
    fn open_chunk(&self, index: u32) {
        let entry = &self.chunks[(index / Self::PER_CHUNK) as usize];
        if entry.load(Ordering::Relaxed).is_null() {
            entry.store(self.pool.take().0.cast().as_ptr(), Ordering::Relaxed);
        }
    }

    /// # Safety
    ///
    /// No other thread adds elements at the same time.
    unsafe fn push(&self, value: T) -> Id<T> {
        let index = self.len.load(Ordering::Relaxed);
        let len = index.checked_add(1).expect("an arena is full");
        if index.is_multiple_of(Self::PER_CHUNK) {
            self.open_chunk(index);
        }
        // SAFETY: this thread adds elements, and the chunk exists: this element or an earlier one opened it. Nobody
        // reads an element at or above `len`.
        unsafe { self.place(index).write(value) };
        self.len.store(len, Ordering::Release);
        Id::new(index, self.mark)
    }

    /// # Safety
    ///
    /// No other thread adds elements at the same time.
    unsafe fn push_slice(&self, values: &[T]) -> Slice<T>
    where
        T: Copy,
    {
        let Some(&filler) = values.first() else { return Slice { first: Id::new(0, self.mark), len: 0 } };
        let count = u32::try_from(values.len()).unwrap_or(u32::MAX);
        assert!(count <= Self::PER_CHUNK, "a slice of {} elements is longer than a chunk", values.len());
        let mut index = self.len.load(Ordering::Relaxed);
        let rest = (Self::PER_CHUNK - index % Self::PER_CHUNK) % Self::PER_CHUNK;
        let gap = if count > rest { rest } else { 0 };
        let len = index.checked_add(gap).and_then(|start| start.checked_add(count)).expect("an arena is full");
        for _ in 0..gap {
            // Elements that nobody has a handle of still need a value, because a wrong handle may reach them.
            // SAFETY: as in `push`. The chunk exists, because the gap is the rest of a chunk in use.
            unsafe { self.place(index).write(filler) };
            index += 1;
        }
        if index.is_multiple_of(Self::PER_CHUNK) {
            self.open_chunk(index);
        }
        // SAFETY: as in `push`. All of the slice lies in this chunk. If `values` are in this arena, they are below `len`
        // and do not overlap with the new elements.
        unsafe { ptr::copy_nonoverlapping(values.as_ptr(), self.place(index), values.len()) };
        self.len.store(len, Ordering::Release);
        Slice { first: Id::new(index, self.mark), len: count }
    }

    /// The place of an element that has a value.
    #[track_caller]
    fn element(&self, id: Id<T>) -> *mut T {
        let index = id.index_in(self.mark);
        let len = self.len.load(Ordering::Acquire);
        assert!(index < len, "handle {index} in an arena of {len} elements");
        // SAFETY: `index` is below `len`.
        unsafe { self.place(index) }
    }

    /// The place of consecutive elements that have values, and how many there are.
    #[track_caller]
    fn elements(&self, slice: Slice<T>) -> (*mut T, usize) {
        let start = slice.first.index_in(self.mark);
        if slice.is_empty() {
            return (ptr::dangling_mut(), 0);
        }
        let len = self.len.load(Ordering::Acquire);
        let fits = slice.len <= Self::PER_CHUNK - start % Self::PER_CHUNK;
        assert!(fits && start < len && slice.len <= len - start, "handle {slice:?} in an arena of {len} elements");
        // SAFETY: `start` is below `len`.
        (unsafe { self.place(start) }, slice.len())
    }

    fn get(&self, id: Id<T>) -> &T {
        // SAFETY: the element has a value, and nobody changes it while the table is borrowed.
        unsafe { &*self.element(id) }
    }

    fn get_slice(&self, slice: Slice<T>) -> &[T] {
        let (start, len) = self.elements(slice);
        // SAFETY: as in `get`, for `len` elements in one chunk.
        unsafe { std::slice::from_raw_parts(start, len) }
    }

    fn id(&self, index: u32) -> Option<Id<T>> {
        (index < self.len.load(Ordering::Acquire)).then(|| Id::new(index, self.mark))
    }

    /// Drops all values, and gives back all chunks except the first `keep`.
    fn clear(&mut self, keep: usize) {
        let len = std::mem::take(self.len.get_mut());
        if std::mem::needs_drop::<T>() {
            for index in 0..len {
                // SAFETY: the element was below `len`, and now nobody can reach it. If a destructor panics, the
                // remaining values are never dropped, and none is dropped twice.
                unsafe { self.place(index).drop_in_place() };
            }
        }
        for entry in self.chunks.iter_mut().take(len.div_ceil(Self::PER_CHUNK) as usize).skip(keep) {
            let chunk = std::mem::replace(entry.get_mut(), ptr::null_mut());
            self.pool.give(Chunk(NonNull::new(chunk).expect("chunks below `len` exist").cast()));
        }
    }
}

impl<T> Drop for Table<T> {
    fn drop(&mut self) {
        // An empty arena may still have the first chunk, from before a reset.
        self.clear(1);
        if let Some(chunk) = NonNull::new(*self.chunks[0].get_mut()) {
            self.pool.give(Chunk(chunk.cast()));
        }
    }
}

/// An arena with one owner.
pub struct Arena<T> {
    table: Table<T>,
}

impl<T> Arena<T> {
    /// The longest slice that [`push_slice`](Self::push_slice) takes.
    pub const LONGEST_SLICE: usize = Table::<T>::PER_CHUNK as usize;

    /// An empty arena, which will take its chunks from this pool.
    pub fn new(pool: &Arc<Pool>) -> Self {
        Arena { table: Table::new(pool) }
    }

    /// Adds a value.
    ///
    /// # Panics
    ///
    /// If the arena has 2^32 - 1 elements.
    pub fn push(&mut self, value: T) -> Id<T> {
        // SAFETY: `&mut self` excludes others.
        unsafe { self.table.push(value) }
    }

    /// Adds values that stay beside each other.
    ///
    /// # Panics
    ///
    /// If there are more of them than [`LONGEST_SLICE`](Self::LONGEST_SLICE), or the arena is full.
    pub fn push_slice(&mut self, values: &[T]) -> Slice<T>
    where
        T: Copy,
    {
        // SAFETY: `&mut self` excludes others.
        unsafe { self.table.push_slice(values) }
    }

    /// The handle with this number, if there is one.
    pub fn id(&self, index: u32) -> Option<Id<T>> {
        self.table.id(index)
    }

    /// Drops all values and keeps memory for new ones. Handles from before are worthless.
    pub fn reset(&mut self) {
        self.table.clear(1);
        self.table.mark = Mark::new();
    }

    /// Lets others read while the owner adds. Values cannot change any more, and handles stay valid.
    pub fn share(self) -> Writer<T> {
        Writer { table: Arc::new(self.table) }
    }
}

impl<T> IndexMut<Id<T>> for Arena<T> {
    #[track_caller]
    fn index_mut(&mut self, id: Id<T>) -> &mut T {
        // SAFETY: the element has a value, and `&mut self` excludes other references.
        unsafe { &mut *self.table.element(id) }
    }
}

impl<T> IndexMut<Slice<T>> for Arena<T> {
    #[track_caller]
    fn index_mut(&mut self, slice: Slice<T>) -> &mut [T] {
        let (start, len) = self.table.elements(slice);
        // SAFETY: as for one element, for `len` elements in one chunk.
        unsafe { std::slice::from_raw_parts_mut(start, len) }
    }
}

/// The one who adds values to a shared arena.
pub struct Writer<T> {
    table: Arc<Table<T>>,
}

impl<T> Writer<T> {
    /// Adds a value. Panics like [`Arena::push`].
    pub fn push(&mut self, value: T) -> Id<T> {
        // SAFETY: a table has at most one writer, because `Writer` is not `Clone`, and `&mut self` excludes a second
        // call.
        unsafe { self.table.push(value) }
    }

    /// Adds values that stay beside each other. Panics like [`Arena::push_slice`].
    pub fn push_slice(&mut self, values: &[T]) -> Slice<T>
    where
        T: Copy,
    {
        // SAFETY: as in `push`.
        unsafe { self.table.push_slice(values) }
    }

    /// Someone else who reads. It keeps the arena alive.
    pub fn reader(&self) -> Reader<T> {
        Reader { table: Arc::clone(&self.table) }
    }

    /// The arena with its values, if no reader is left.
    pub fn into_arena(self) -> Result<Arena<T>, Self> {
        Arc::try_unwrap(self.table).map(|table| Arena { table }).map_err(|table| Writer { table })
    }
}

/// One who reads values of a shared arena, also while the writer adds more.
pub struct Reader<T> {
    table: Arc<Table<T>>,
}

impl<T> Reader<T> {
    /// The handle with this number, if the value is there.
    pub fn id(&self, index: u32) -> Option<Id<T>> {
        self.table.id(index)
    }
}

impl<T> Clone for Reader<T> {
    fn clone(&self) -> Self {
        Reader { table: Arc::clone(&self.table) }
    }
}

lookups!(Arena, Writer, Reader);
