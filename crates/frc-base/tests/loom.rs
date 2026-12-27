//! Every schedule of small cases, by loom: `cargo test -p frc-base --features loom-tests --test loom --release`.
//!
//! In these builds a table starts with two slots and a worker takes room for one term at a time, so that a few terms
//! reach the growth of both.

use frc_base::{Flags, Head, Interner, Term, Terms};
use loom::sync::Arc;
use loom::sync::atomic::{AtomicBool, Ordering};
use loom::thread;

/// Explores the schedules with at most three preemptions, which is loom's own advice for models of this size.
fn explore(model: impl Fn() + Sync + Send + 'static) {
    let mut builder = loom::model::Builder::new();
    builder.preemption_bound = Some(3);
    builder.check(model);
}

fn head(kind: u8, data: u32) -> Head {
    Head { kind, data, own: Flags::NONE, depth: 0 }
}

/// A term with three arguments, so that it has a list.
fn long(interner: &mut Interner<'_>, data: u32) -> Term {
    let leaf = interner.intern(head(0, data), &[]);
    interner.intern(head(1, 0), &[leaf, leaf, leaf])
}

fn check(interner: &Interner<'_>, term: Term, data: u32) {
    let view = interner.view(term);
    assert_eq!((view.kind(), view.len()), (1, 3));
    assert!(view.args().all(|arg| interner.view(arg).data() == data), "an argument is not visible yet");
}

#[test]
fn the_same_term_at_the_same_time_gets_one_handle() {
    explore(|| {
        let terms = Arc::new(Terms::new(None));
        let other = {
            let terms = Arc::clone(&terms);
            thread::spawn(move || {
                let mut interner = Interner::with_cache(&terms, 0);
                let term = long(&mut interner, 5);
                check(&interner, term, 5);
                term
            })
        };
        let mut interner = Interner::with_cache(&terms, 0);
        let term = long(&mut interner, 5);
        check(&interner, term, 5);
        assert_eq!(other.join().unwrap(), term);
        assert_eq!(terms.len(), 2);
    });
}

#[test]
fn a_table_that_grows_loses_nothing() {
    explore(|| {
        let terms = Arc::new(Terms::new(None));
        let first = Interner::with_cache(&terms, 0).intern(head(0, 0), &[]);
        let other = {
            let terms = Arc::clone(&terms);
            thread::spawn(move || {
                let mut interner = Interner::with_cache(&terms, 0);
                [1, 2].map(|data| interner.intern(head(0, data), &[]))
            })
        };
        let mut interner = Interner::with_cache(&terms, 0);
        let mine = [2, 0].map(|data| interner.intern(head(0, data), &[]));
        let others = other.join().unwrap();
        assert_eq!(mine, [others[1], first]);
        assert_eq!(terms.len(), 3);
    });
}

/// Who learns that a term exists also finds it, and with all its parts.
#[test]
fn a_term_that_was_announced_is_found() {
    explore(|| {
        let terms = Arc::new(Terms::new(None));
        let announced = Arc::new(AtomicBool::new(false));
        let other = {
            let (terms, announced) = (Arc::clone(&terms), Arc::clone(&announced));
            thread::spawn(move || {
                let term = long(&mut Interner::with_cache(&terms, 0), 5);
                announced.store(true, Ordering::Release);
                term
            })
        };
        let mut interner = Interner::with_cache(&terms, 0);
        if announced.load(Ordering::Acquire) {
            let term = long(&mut interner, 5);
            check(&interner, term, 5);
            assert_eq!(interner.counts().added, 0, "a term was added twice");
        }
        other.join().unwrap();
    });
}
