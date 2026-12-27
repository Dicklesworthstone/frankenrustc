//! Atomics, locks and cells that are filled once: std's, or loom's in the loom tests.

#[cfg(not(feature = "loom-tests"))]
mod chosen {
    pub use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
    pub use std::sync::{Mutex, OnceLock};

    /// The ordering with which a handle goes into a slot. Whoever finds it there also sees the term behind it.
    #[inline]
    pub const fn publish() -> Ordering {
        Ordering::Release
    }
}

#[cfg(feature = "loom-tests")]
mod chosen {
    use loom::sync::atomic::AtomicBool;
    pub use loom::sync::atomic::{AtomicU32, AtomicU64, Ordering};
    pub use loom::sync::{Mutex, MutexGuard};
    use std::cell::Cell;
    use std::sync::PoisonError;

    /// std's `OnceLock`. loom has none and cannot look into std's, so this shows it the order that std guarantees: whoever
    /// gets the value sees everything that its maker did before. As with std, `get` may miss a value that is being made.
    pub struct OnceLock<T> {
        value: std::sync::OnceLock<T>,
        made: AtomicBool,
        making: Mutex<()>,
    }

    impl<T> OnceLock<T> {
        pub fn new() -> Self {
            OnceLock { value: std::sync::OnceLock::new(), made: AtomicBool::new(false), making: Mutex::new(()) }
        }

        fn lock(&self) -> MutexGuard<'_, ()> {
            self.making.lock().unwrap_or_else(PoisonError::into_inner)
        }

        pub fn get(&self) -> Option<&T> {
            if self.made.load(Ordering::Acquire) { self.value.get() } else { None }
        }

        pub fn get_or_init(&self, make: impl FnOnce() -> T) -> &T {
            let _one_at_a_time = self.lock();
            let value = self.value.get_or_init(make);
            self.made.store(true, Ordering::Release);
            value
        }

        pub fn set(&self, value: T) -> Result<(), T> {
            let _one_at_a_time = self.lock();
            self.value.set(value)?;
            self.made.store(true, Ordering::Release);
            Ok(())
        }
    }

    thread_local! {
        // loom runs all threads of a model on one thread of the system, so this reaches all of them.
        static RELAXED: Cell<bool> = const { Cell::new(false) };
    }

    /// Makes [`publish`] too weak from now on. A check that does not notice this proves nothing.
    pub fn relax_publication() {
        RELAXED.set(true);
    }

    pub fn publish() -> Ordering {
        if RELAXED.get() { Ordering::Relaxed } else { Ordering::Release }
    }
}

pub use chosen::*;
