//! Tasks that borrow from the function that made them.
//!
//! A [`Task`] is one pointer to a header that is followed by a closure. The type does not show what the closure borrows,
//! so a task can wait in a queue that lives longer than the borrow. What keeps this sound is one rule: **the maker does
//! not return while a task exists.** [`lend`] and [`scope`] enforce it themselves. They block if their caller did not
//! wait, also when it panics. Forgetting a task therefore blocks its maker forever, and never frees what it borrows.

use crate::primitives::{AtomicBool, AtomicUsize, Mutex, Ordering, UnsafeCell, yield_now};
use std::any::Any;
use std::marker::PhantomData;
use std::mem;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::NonNull;

/// What a panic carries.
pub type Payload = Box<dyn Any + Send>;

/// The first field of everything a task points to.
pub(crate) struct Header<C> {
    /// Runs the work, or gives it back if there is no context. Called once. The memory behind the pointer may be gone
    /// when it returns. Returns whether the maker waits for no other task now.
    enter: unsafe fn(NonNull<Header<C>>, Option<&C>) -> bool,
    /// The worker that waits for the task.
    maker: usize,
}

/// Work that waits for a thread. `C` is what the thread gives to the work it runs.
///
/// Dropping a task gives its work back to the maker without running it.
pub struct Task<C> {
    header: NonNull<Header<C>>,
}

// SAFETY: `lend` and `Scope::task` demand that the closure and its result are `Send`. A task gives no other access to
// what it points to.
unsafe impl<C> Send for Task<C> {}

impl<C> Task<C> {
    /// Runs the work. A panic inside it is kept for the maker and does not reach the caller.
    ///
    /// Returns the maker's number if this was the last task that the maker waits for. The caller has to wake it then.
    #[inline]
    pub fn run(self, context: &C) -> Option<usize> {
        // SAFETY: the pointer comes from a task that is consumed here, so this is the only call.
        unsafe { enter(self.into_raw(), Some(context)) }
    }

    /// Gives the work back to the maker without running it, as dropping the task does. The result is that of
    /// [`Task::run`].
    pub fn give_back(self) -> Option<usize> {
        // SAFETY: as in `run`.
        unsafe { enter(self.into_raw(), None) }
    }

    /// The pointer for a slot of a deque. The task exists on until [`Task::from_raw`].
    #[inline]
    pub(crate) fn into_raw(self) -> NonNull<Header<C>> {
        let header = self.header;
        mem::forget(self);
        header
    }

    /// # Safety
    ///
    /// `header` comes from [`Task::into_raw`], and no other call gets the same one.
    #[inline]
    pub(crate) unsafe fn from_raw(header: NonNull<Header<C>>) -> Self {
        Task { header }
    }
}

impl<C> Drop for Task<C> {
    fn drop(&mut self) {
        // SAFETY: `into_raw` forgets the task, so nothing else has entered this pointer.
        unsafe { enter(self.header, None) };
    }
}

/// # Safety
///
/// `header` belongs to a task that exists, and the task ends with this call.
#[inline]
unsafe fn enter<C>(header: NonNull<Header<C>>, context: Option<&C>) -> Option<usize> {
    // SAFETY: a task that exists points to a valid header. Both fields are copied out, so no reference is left when the
    // memory goes away.
    let (enter, maker) = unsafe { ((*header.as_ptr()).enter, (*header.as_ptr()).maker) };
    // SAFETY: `enter` was stored for this header, and the caller promises that this is its only call.
    let last = unsafe { enter(header, context) };
    last.then_some(maker)
}

/// What became of lent work.
pub enum Outcome<F, R> {
    /// It ran.
    Finished(R),
    /// It ran and panicked.
    Panicked(Payload),
    /// The task was dropped before anybody ran it.
    GivenBack(F),
}

/// Tells when lent work is over.
pub struct Latch<'a> {
    over: &'a AtomicBool,
}

impl Latch<'_> {
    /// Whether the task has run or was dropped. What the work wrote is visible then.
    #[inline]
    pub fn is_set(&self) -> bool {
        self.over.load(Ordering::Acquire)
    }
}

enum State<F, R> {
    Waiting(F),
    Running,
    Over(Result<R, Payload>),
}

/// Lent work on its maker's stack. The header is the first field, so a pointer to one is a pointer to the other.
#[repr(C)]
struct Lent<C, F, R> {
    header: Header<C>,
    over: AtomicBool,
    state: UnsafeCell<State<F, R>>,
}

/// Makes a task from `work` and gives it to `body`, together with the latch that tells when the task is over.
///
/// `body` has to wait for the latch, and to do something useful meanwhile. If it returns or panics early, `lend` itself
/// blocks until the task is over.
pub fn lend<C, F, R, T>(maker: usize, work: F, body: impl FnOnce(Task<C>, Latch<'_>) -> T) -> (T, Outcome<F, R>)
where
    F: FnOnce(&C) -> R + Send,
    R: Send,
{
    let lent = Lent {
        header: Header { enter: enter_lent::<C, F, R>, maker },
        over: AtomicBool::new(false),
        state: UnsafeCell::new(State::Waiting(work)),
    };
    let value = {
        let _wait = WaitOnDrop(|| lent.over.load(Ordering::Acquire));
        let task = Task { header: NonNull::from(&lent).cast() };
        body(task, Latch { over: &lent.over })
    };
    // The task is over, so nothing points to `lent` any more.
    let outcome = match lent.state.into_inner() {
        State::Waiting(work) => Outcome::GivenBack(work),
        State::Over(Ok(value)) => Outcome::Finished(value),
        State::Over(Err(payload)) => Outcome::Panicked(payload),
        State::Running => unreachable!("the latch is set after the result is stored"),
    };
    (value, outcome)
}

/// # Safety
///
/// As for [`Header::enter`], and `header` is the first field of a `Lent<C, F, R>`.
unsafe fn enter_lent<C, F, R>(header: NonNull<Header<C>>, context: Option<&C>) -> bool
where
    F: FnOnce(&C) -> R,
{
    let lent = header.cast::<Lent<C, F, R>>().as_ptr();
    if let Some(context) = context {
        // SAFETY: `lent` is valid until `over` is set. Until then only this call touches the state, because a task is
        // entered once and the maker waits for `over`.
        let state = unsafe { (*lent).state.with_mut(|state| mem::replace(&mut *state, State::Running)) };
        let State::Waiting(work) = state else { unreachable!("a task is entered once") };
        let result = catch_unwind(AssertUnwindSafe(|| work(context)));
        // SAFETY: as above.
        unsafe { (*lent).state.with_mut(|state| *state = State::Over(result)) };
    }
    // SAFETY: `lent` is still valid. After this store the maker may return, so it is the last access.
    unsafe { (*lent).over.store(true, Ordering::Release) };
    true
}

/// Blocks until the condition holds, also while a panic unwinds.
struct WaitOnDrop<F: Fn() -> bool>(F);

impl<F: Fn() -> bool> Drop for WaitOnDrop<F> {
    fn drop(&mut self) {
        while !(self.0)() {
            yield_now();
        }
    }
}

/// Makes tasks that may borrow everything that outlives the call of [`scope`], and may make further tasks themselves.
pub struct Scope<'scope, 'env: 'scope, C> {
    maker: usize,
    core: Core,
    /// Invariant in both lifetimes, as `std::thread::Scope` is.
    lifetimes: PhantomData<(&'scope mut &'scope (), &'env mut &'env ())>,
    context: PhantomData<fn(&C)>,
}

/// The part of a scope that its tasks point to.
struct Core {
    /// Tasks that exist.
    open: AtomicUsize,
    /// The first panic of a task.
    panic: Mutex<Option<Payload>>,
}

impl Core {
    fn keep_panic(&self, payload: Payload) {
        let mut panic = self.panic.lock().unwrap_or_else(|e| e.into_inner());
        panic.get_or_insert(payload);
    }
}

/// A task of a scope, on the heap.
#[repr(C)]
struct Spawned<C, F> {
    header: Header<C>,
    core: NonNull<Core>,
    work: F,
}

/// Calls `body` with a new scope. Returns its value and the first panic of a task.
///
/// `body` has to wait until [`Scope::is_over`], and to do something useful meanwhile. If it returns or panics early,
/// `scope` itself blocks until all tasks are over.
pub fn scope<'env, C, T>(
    maker: usize,
    body: impl for<'scope> FnOnce(&'scope Scope<'scope, 'env, C>) -> T,
) -> (T, Option<Payload>) {
    let scope = Scope {
        maker,
        core: Core { open: AtomicUsize::new(0), panic: Mutex::new(None) },
        lifetimes: PhantomData,
        context: PhantomData,
    };
    let value = {
        let _wait = WaitOnDrop(|| scope.is_over());
        body(&scope)
    };
    let panic = scope.core.panic.lock().unwrap_or_else(|e| e.into_inner()).take();
    (value, panic)
}

impl<'scope, C> Scope<'scope, '_, C> {
    /// Makes a task. The scope is not over until it has run or was dropped.
    pub fn task<F>(&'scope self, work: F) -> Task<C>
    where
        F: FnOnce(&C) + Send + 'scope,
    {
        // Nobody can see zero between this and the end of the task: the caller is the body or a task of this scope.
        self.core.open.fetch_add(1, Ordering::Relaxed);
        let header = Header { enter: enter_spawned::<C, F>, maker: self.maker };
        let spawned = Box::new(Spawned { header, core: NonNull::from(&self.core), work });
        Task { header: NonNull::from(Box::leak(spawned)).cast() }
    }

    /// Whether every task has run or was dropped. What they wrote is visible then.
    #[inline]
    pub fn is_over(&self) -> bool {
        self.core.open.load(Ordering::Acquire) == 0
    }
}

/// # Safety
///
/// As for [`Header::enter`], and `header` is the first field of a leaked `Box<Spawned<C, F>>`.
unsafe fn enter_spawned<C, F>(header: NonNull<Header<C>>, context: Option<&C>) -> bool
where
    F: FnOnce(&C),
{
    // SAFETY: `Scope::task` leaked this box, and a task is entered once.
    let spawned = unsafe { Box::from_raw(header.cast::<Spawned<C, F>>().as_ptr()) };
    let Spawned { core, work, .. } = *spawned;
    let result = catch_unwind(AssertUnwindSafe(|| match context {
        Some(context) => work(context),
        None => drop(work),
    }));
    if let Err(payload) = result {
        // SAFETY: the scope waits until `open` is zero, and this task still counts.
        unsafe { core.as_ref() }.keep_panic(payload);
    }
    // SAFETY: as above. After this the scope may return, so it is the last access.
    unsafe { (*core.as_ptr()).open.fetch_sub(1, Ordering::Release) == 1 }
}
