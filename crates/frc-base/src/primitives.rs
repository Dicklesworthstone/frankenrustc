//! Atomics and locks: std's, or loom's in the loom tests.

#[cfg(feature = "loom-tests")]
pub(crate) use loom::sync::{
    Mutex,
    atomic::{AtomicU32, AtomicU64, Ordering},
};
#[cfg(not(feature = "loom-tests"))]
pub(crate) use std::sync::{
    Mutex,
    atomic::{AtomicU32, AtomicU64, Ordering},
};
