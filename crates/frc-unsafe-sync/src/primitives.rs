//! Atomics, locks and cells: std's, or loom's in the loom tests.

#[cfg(not(feature = "loom-tests"))]
mod chosen {
    pub use std::sync::atomic::{AtomicBool, AtomicIsize, AtomicPtr, AtomicU32, AtomicUsize, Ordering, fence};
    pub use std::sync::{Arc, Condvar, Mutex, MutexGuard};
    pub use std::thread::yield_now;

    /// std's cell with the part of loom's interface that is used here.
    pub struct UnsafeCell<T>(std::cell::UnsafeCell<T>);

    impl<T> UnsafeCell<T> {
        pub const fn new(value: T) -> Self {
            UnsafeCell(std::cell::UnsafeCell::new(value))
        }

        /// `f` gets the pointer. Using it is as unsafe as it is with std's cell.
        #[inline]
        pub fn with_mut<R>(&self, f: impl FnOnce(*mut T) -> R) -> R {
            f(self.0.get())
        }

        pub fn into_inner(self) -> T {
            self.0.into_inner()
        }
    }

    /// Orders an earlier store before a later load of another variable, which no weaker fence does.
    #[inline]
    pub fn store_load_fence() {
        fence(Ordering::SeqCst);
    }
}

#[cfg(feature = "loom-tests")]
mod chosen {
    pub use loom::cell::UnsafeCell;
    pub use loom::sync::atomic::{AtomicBool, AtomicIsize, AtomicPtr, AtomicU32, AtomicUsize, Ordering, fence};
    pub use loom::sync::{Arc, Condvar, Mutex, MutexGuard};
    pub use loom::thread::yield_now;
    use std::cell::Cell;

    thread_local! {
        // loom runs all threads of a model on one thread of the system, so this reaches all of them.
        static SKIPPED: Cell<bool> = const { Cell::new(false) };
    }

    /// Runs `f` with [`store_load_fence`] switched off. A check that does not notice this proves nothing.
    pub fn without_fences<R>(f: impl FnOnce() -> R) -> R {
        struct Restore;
        impl Drop for Restore {
            fn drop(&mut self) {
                SKIPPED.set(false);
            }
        }
        SKIPPED.set(true);
        let _restore = Restore;
        f()
    }

    pub fn store_load_fence() {
        if !SKIPPED.get() {
            fence(Ordering::SeqCst);
        }
    }
}

pub use chosen::*;
