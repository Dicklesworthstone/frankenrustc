//! Arenas without unsafe code: a `Vec` for one owner, and cells that are written once for a shared arena.

use crate::handle::{Id, Mark, Slice};
use crate::pool::Pool;
use std::ops::IndexMut;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};

struct Values<T> {
    values: Vec<T>,
    mark: Mark,
}

impl<T> Values<T> {
    #[track_caller]
    fn get(&self, id: Id<T>) -> &T {
        &self.values[id.index_in(self.mark) as usize]
    }

    #[track_caller]
    fn get_slice(&self, slice: Slice<T>) -> &[T] {
        let start = slice.first.index_in(self.mark) as usize;
        if slice.is_empty() { &[] } else { &self.values[start..][..slice.len()] }
    }
}

/// An arena with one owner.
pub struct Arena<T> {
    table: Values<T>,
}

impl<T> Arena<T> {
    /// The longest slice that [`push_slice`](Self::push_slice) takes.
    pub const LONGEST_SLICE: usize = u32::MAX as usize;

    /// An empty arena. It does not use the pool.
    pub fn new(_pool: &Arc<Pool>) -> Self {
        Arena { table: Values { values: Vec::new(), mark: Mark::new() } }
    }

    /// Adds a value. Panics if the arena has 2^32 - 1 elements.
    pub fn push(&mut self, value: T) -> Id<T> {
        let id = Id::new(number(self.table.values.len()), self.table.mark);
        self.table.values.push(value);
        id
    }

    /// Adds values that stay beside each other. Panics if the arena is full.
    pub fn push_slice(&mut self, values: &[T]) -> Slice<T>
    where
        T: Copy,
    {
        let start = self.table.values.len();
        number(start + values.len());
        self.table.values.extend_from_slice(values);
        let first = if values.is_empty() { 0 } else { number(start) };
        Slice { first: Id::new(first, self.table.mark), len: number(values.len()) }
    }

    /// The handle with this number, if there is one.
    pub fn id(&self, index: u32) -> Option<Id<T>> {
        ((index as usize) < self.table.values.len()).then(|| Id::new(index, self.table.mark))
    }

    /// Drops all values and keeps memory for new ones. Handles from before are worthless.
    pub fn reset(&mut self) {
        self.table.values.clear();
        self.table.mark = Mark::new();
    }

    /// Lets others read while the owner adds. Values cannot change any more, and handles stay valid.
    pub fn share(self) -> Writer<T> {
        let Values { values: before, mark } = self.table;
        let len = AtomicU32::new(number(before.len()));
        Writer { table: Arc::new(Cells { before, added: [const { OnceLock::new() }; BLOCKS], len, mark }) }
    }
}

fn number(count: usize) -> u32 {
    u32::try_from(count).expect("an arena is full")
}

impl<T> IndexMut<Id<T>> for Arena<T> {
    #[track_caller]
    fn index_mut(&mut self, id: Id<T>) -> &mut T {
        &mut self.table.values[id.index_in(self.table.mark) as usize]
    }
}

impl<T> IndexMut<Slice<T>> for Arena<T> {
    #[track_caller]
    fn index_mut(&mut self, slice: Slice<T>) -> &mut [T] {
        let start = slice.first.index_in(self.table.mark) as usize;
        if slice.is_empty() { &mut [] } else { &mut self.table.values[start..][..slice.len()] }
    }
}

/// The size of the first block of cells. Every further block is twice as large, so all indices fit into [`BLOCKS`].
const FIRST_BLOCK: u64 = 1 << 12;
const BLOCKS: usize = 21;

/// What was added together. It is in the cell of its first element, and the cells of the others stay empty.
type Cell<T> = OnceLock<Box<[T]>>;

struct Cells<T> {
    /// The values from before the arena was shared.
    before: Vec<T>,
    added: [OnceLock<Box<[Cell<T>]>>; BLOCKS],
    len: AtomicU32,
    mark: Mark,
}

impl<T> Cells<T> {
    fn cell(&self, index: u32) -> &Cell<T> {
        let place = u64::from(index) + FIRST_BLOCK;
        let block = (place / FIRST_BLOCK).ilog2();
        let size = FIRST_BLOCK << block;
        let cells = self.added[block as usize].get_or_init(|| (0..size).map(|_| OnceLock::new()).collect());
        &cells[(place - size) as usize]
    }

    fn add(&self, values: Box<[T]>) -> Id<T> {
        let index = self.len.load(Ordering::Relaxed);
        let len = index.checked_add(number(values.len())).expect("an arena is full");
        assert!(self.cell(index).set(values).is_ok(), "only one writer adds values");
        self.len.store(len, Ordering::Release);
        Id::new(index, self.mark)
    }

    /// The values from this one on that were added together with it.
    #[track_caller]
    fn rest_from(&self, index: u32) -> &[T] {
        if let Some(values) = self.before.get(index as usize..).filter(|values| !values.is_empty()) {
            return values;
        }
        let len = self.len.load(Ordering::Acquire);
        assert!(index < len, "handle {index} in an arena of {len} elements");
        for start in (0..=index).rev() {
            if let Some(values) = self.cell(start).get() {
                return &values[(index - start) as usize..];
            }
        }
        unreachable!("every element below `len` was added")
    }

    #[track_caller]
    fn get(&self, id: Id<T>) -> &T {
        &self.rest_from(id.index_in(self.mark))[0]
    }

    #[track_caller]
    fn get_slice(&self, slice: Slice<T>) -> &[T] {
        let start = slice.first.index_in(self.mark);
        if slice.is_empty() { &[] } else { &self.rest_from(start)[..slice.len()] }
    }

    fn id(&self, index: u32) -> Option<Id<T>> {
        (index < self.len.load(Ordering::Acquire)).then(|| Id::new(index, self.mark))
    }
}

/// The one who adds values to a shared arena. Each addition allocates.
pub struct Writer<T> {
    table: Arc<Cells<T>>,
}

impl<T> Writer<T> {
    /// Adds a value. Panics like [`Arena::push`].
    pub fn push(&mut self, value: T) -> Id<T> {
        self.table.add(Box::new([value]))
    }

    /// Adds values that stay beside each other. Panics like [`Arena::push_slice`].
    pub fn push_slice(&mut self, values: &[T]) -> Slice<T>
    where
        T: Copy,
    {
        let first = if values.is_empty() { Id::new(0, self.table.mark) } else { self.table.add(values.into()) };
        Slice { first, len: number(values.len()) }
    }

    /// Someone else who reads. It keeps the arena alive.
    pub fn reader(&self) -> Reader<T> {
        Reader { table: Arc::clone(&self.table) }
    }

    /// The arena with its values, if no reader is left.
    pub fn into_arena(self) -> Result<Arena<T>, Self> {
        let cells = Arc::try_unwrap(self.table).map_err(|table| Writer { table })?;
        let mut values = cells.before;
        for block in cells.added.into_iter().filter_map(OnceLock::into_inner) {
            values.extend(block.into_iter().filter_map(OnceLock::into_inner).flatten());
        }
        Ok(Arena { table: Values { values, mark: cells.mark } })
    }
}

/// One who reads values of a shared arena, also while the writer adds more.
pub struct Reader<T> {
    table: Arc<Cells<T>>,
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
