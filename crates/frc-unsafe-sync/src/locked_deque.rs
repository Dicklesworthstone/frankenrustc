//! The same deque behind a mutex. Slower, and simple enough to be the reference.

use crate::Steal;
use crate::primitives::{Arc, Mutex};
use crate::task::Task;
use std::cell::Cell;
use std::collections::VecDeque;
use std::marker::PhantomData;

type Shared<C> = Arc<Mutex<VecDeque<Task<C>>>>;

/// The end of the deque that belongs to one thread.
pub struct Owner<C> {
    shared: Shared<C>,
    /// Not `Sync`, as the other deque's owner.
    one_thread: PhantomData<Cell<()>>,
}

/// The end from which any thread takes.
pub struct Thief<C> {
    shared: Shared<C>,
}

/// Runs `f` on the queue. No code of a user runs under this lock, so a poisoned one still holds a valid queue.
fn with<C, R>(shared: &Shared<C>, f: impl FnOnce(&mut VecDeque<Task<C>>) -> R) -> R {
    f(&mut shared.lock().unwrap_or_else(|e| e.into_inner()))
}

/// A new, empty deque.
pub fn deque<C>() -> (Owner<C>, Thief<C>) {
    deque_with_capacity(256)
}

/// A new deque with room for `capacity` tasks. It grows when that is not enough.
pub fn deque_with_capacity<C>(capacity: usize) -> (Owner<C>, Thief<C>) {
    let shared = Arc::new(Mutex::new(VecDeque::with_capacity(capacity)));
    (Owner { shared: Arc::clone(&shared), one_thread: PhantomData }, Thief { shared })
}

impl<C> Owner<C> {
    /// Adds a task. The owner takes the newest first, a thief the oldest.
    pub fn push(&self, task: Task<C>) {
        with(&self.shared, |queue| queue.push_back(task));
    }

    /// Takes the newest task.
    pub fn pop(&self) -> Option<Task<C>> {
        with(&self.shared, VecDeque::pop_back)
    }

    /// Whether a thief would find nothing. The answer may be old already.
    pub fn is_empty(&self) -> bool {
        with(&self.shared, |queue| queue.is_empty())
    }
}

impl<C> Thief<C> {
    /// Takes the oldest task.
    pub fn steal(&self) -> Steal<Task<C>> {
        with(&self.shared, VecDeque::pop_front).map_or(Steal::Empty, Steal::Taken)
    }

    /// Whether there is nothing to take. The answer may be old already.
    pub fn is_empty(&self) -> bool {
        with(&self.shared, |queue| queue.is_empty())
    }
}

impl<C> Clone for Thief<C> {
    fn clone(&self) -> Self {
        Thief { shared: Arc::clone(&self.shared) }
    }
}
