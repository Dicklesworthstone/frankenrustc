//! The work-stealing deque of Chase and Lev (SPAA 2005) with the memory orderings of Lê, Pop, Cohen and Zappa Nardelli,
//! "Correct and Efficient Work-Stealing for Weak Memory Models" (PPoPP 2013), figure 1. Written from the paper.
//!
//! One thread owns the bottom end and works like on a stack. All others take from the top. `top` only ever grows, and
//! whoever moves it from `t` to `t + 1` owns the task in slot `t`.

use crate::primitives::{Arc, AtomicIsize, AtomicPtr, AtomicUsize, Ordering, fence, store_load_fence};
use crate::task::{Header, Task};
use crate::{Padded, Steal};
use std::cell::Cell;
use std::marker::PhantomData;
use std::ptr::{self, NonNull};
use std::sync::OnceLock;

/// 2^40 tasks do not fit into memory, so a deque never needs a larger buffer.
const SIZES: usize = 40;

type Buffer<C> = Box<[AtomicPtr<Header<C>>]>;

struct Shared<C> {
    top: Padded<AtomicIsize>,
    bottom: Padded<AtomicIsize>,
    /// Which buffer is in use: the one with 2^size slots.
    size: AtomicUsize,
    /// Buffers stay until the deque goes, because a slow thief may still read an old one. All old ones together are
    /// smaller than the one in use.
    buffers: [OnceLock<Buffer<C>>; SIZES],
}

impl<C> Shared<C> {
    #[inline]
    fn buffer(&self, size: usize) -> &[AtomicPtr<Header<C>>] {
        self.buffers[size].get().expect("a size is published after its buffer")
    }

    fn is_empty(&self) -> bool {
        let top = self.top.0.load(Ordering::Relaxed);
        self.bottom.0.load(Ordering::Relaxed) <= top
    }
}

#[inline]
fn slot<C>(buffer: &[AtomicPtr<Header<C>>], index: isize) -> &AtomicPtr<Header<C>> {
    &buffer[index as usize & (buffer.len() - 1)]
}

fn new_buffer<C>(size: usize) -> Buffer<C> {
    (0..1_usize << size).map(|_| AtomicPtr::new(ptr::null_mut())).collect()
}

impl<C> Drop for Shared<C> {
    fn drop(&mut self) {
        let buffer = self.buffer(self.size.load(Ordering::Relaxed));
        for index in self.top.0.load(Ordering::Relaxed)..self.bottom.0.load(Ordering::Relaxed) {
            // SAFETY: tasks between top and bottom were pushed and not taken, and no other handle is left.
            drop(unsafe { take(slot(buffer, index)) });
        }
    }
}

/// # Safety
///
/// The caller owns the task in this slot by the protocol of the deque, and takes it only once.
#[inline]
unsafe fn take<C>(slot: &AtomicPtr<Header<C>>) -> Task<C> {
    let header = NonNull::new(slot.load(Ordering::Relaxed)).expect("a slot below bottom was written");
    // SAFETY: `push` stored a pointer from `into_raw`, and the caller promises that nobody else takes it.
    unsafe { Task::from_raw(header) }
}

/// The end of the deque that belongs to one thread.
pub struct Owner<C> {
    shared: Arc<Shared<C>>,
    /// Not `Sync`: two threads must not work on this end together.
    one_thread: PhantomData<Cell<()>>,
}

/// The end from which any thread takes.
pub struct Thief<C> {
    shared: Arc<Shared<C>>,
}

/// A new, empty deque.
pub fn deque<C>() -> (Owner<C>, Thief<C>) {
    deque_with_capacity(256)
}

/// A new deque with room for `capacity` tasks, rounded up to a power of two. It grows when that is not enough.
pub fn deque_with_capacity<C>(capacity: usize) -> (Owner<C>, Thief<C>) {
    let size = capacity.next_power_of_two().trailing_zeros() as usize;
    let shared = Arc::new(Shared {
        top: Padded(AtomicIsize::new(0)),
        bottom: Padded(AtomicIsize::new(0)),
        size: AtomicUsize::new(size),
        buffers: [const { OnceLock::new() }; SIZES],
    });
    shared.buffers[size].get_or_init(|| new_buffer(size));
    (Owner { shared: Arc::clone(&shared), one_thread: PhantomData }, Thief { shared })
}

impl<C> Owner<C> {
    /// Adds a task. The owner takes the newest first, a thief the oldest.
    #[inline]
    pub fn push(&self, task: Task<C>) {
        let shared = &*self.shared;
        let bottom = shared.bottom.0.load(Ordering::Relaxed);
        let top = shared.top.0.load(Ordering::Acquire);
        let mut buffer = shared.buffer(shared.size.load(Ordering::Relaxed));
        if bottom - top >= buffer.len() as isize {
            buffer = self.grow(top, bottom);
        }
        slot(buffer, bottom).store(task.into_raw().as_ptr(), Ordering::Relaxed);
        fence(Ordering::Release);
        shared.bottom.0.store(bottom + 1, Ordering::Relaxed);
    }

    #[cold]
    fn grow(&self, top: isize, bottom: isize) -> &[AtomicPtr<Header<C>>] {
        let shared = &*self.shared;
        let size = shared.size.load(Ordering::Relaxed);
        let old = shared.buffer(size);
        let new = shared.buffers[size + 1].get_or_init(|| new_buffer(size + 1));
        for index in top..bottom {
            slot(new, index).store(slot(old, index).load(Ordering::Relaxed), Ordering::Relaxed);
        }
        shared.size.store(size + 1, Ordering::Release);
        new
    }

    /// Takes the newest task.
    #[inline]
    pub fn pop(&self) -> Option<Task<C>> {
        let shared = &*self.shared;
        let bottom = shared.bottom.0.load(Ordering::Relaxed) - 1;
        let buffer = shared.buffer(shared.size.load(Ordering::Relaxed));
        shared.bottom.0.store(bottom, Ordering::Relaxed);
        // The thieves must see the smaller bottom before this thread reads top. Otherwise both could take one task.
        store_load_fence();
        let top = shared.top.0.load(Ordering::Relaxed);
        if top < bottom {
            // SAFETY: at least one more task lies between top and this one, so no thief reaches this slot.
            return Some(unsafe { take(slot(buffer, bottom)) });
        }
        let mut won = false;
        if top == bottom {
            // The last task. Thieves want it too.
            won = shared.top.0.compare_exchange(top, top + 1, Ordering::SeqCst, Ordering::Relaxed).is_ok();
        }
        shared.bottom.0.store(bottom + 1, Ordering::Relaxed);
        // SAFETY: this thread moved top past the slot, and only the owner writes slots.
        won.then(|| unsafe { take(slot(buffer, bottom)) })
    }

    /// Whether a thief would find nothing. The answer may be old already.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.shared.is_empty()
    }
}

impl<C> Thief<C> {
    /// Takes the oldest task.
    pub fn steal(&self) -> Steal<Task<C>> {
        let shared = &*self.shared;
        let top = shared.top.0.load(Ordering::Acquire);
        store_load_fence();
        let bottom = shared.bottom.0.load(Ordering::Acquire);
        if top >= bottom {
            return Steal::Empty;
        }
        let buffer = shared.buffer(shared.size.load(Ordering::Acquire));
        // Read before the exchange: afterwards the owner may use the slot again. If the exchange fails, the value may
        // be of a later task and is not used.
        let header = slot(buffer, top).load(Ordering::Relaxed);
        if shared.top.0.compare_exchange(top, top + 1, Ordering::SeqCst, Ordering::Relaxed).is_err() {
            return Steal::Retry;
        }
        let header = NonNull::new(header).expect("a slot below bottom was written");
        // SAFETY: this thread moved top past the slot, so the task in it is its own.
        Steal::Taken(unsafe { Task::from_raw(header) })
    }

    /// Whether there is nothing to take. The answer may be old already.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.shared.is_empty()
    }
}

impl<C> Clone for Thief<C> {
    fn clone(&self) -> Self {
        Thief { shared: Arc::clone(&self.shared) }
    }
}
