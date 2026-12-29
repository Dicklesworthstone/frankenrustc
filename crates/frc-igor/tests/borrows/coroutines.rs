//! Coroutines that rustc accepts. For each loan, Custody has to find the same points where it ends.
#![feature(coroutines, coroutine_trait, stmt_expr_attributes, gen_blocks)]

use std::ops::{Coroutine, CoroutineState};
use std::pin::{Pin, pin};

pub fn poll_once<F: Future>(future: F) -> bool {
    let mut future = pin!(future);
    let mut context = std::task::Context::from_waker(std::task::Waker::noop());
    future.as_mut().poll(&mut context).is_ready()
}

fn resume<R, C: Coroutine<R>>(coroutine: Pin<&mut C>, with: R) -> CoroutineState<C::Yield, C::Return> {
    coroutine.resume(with)
}

/// The block may not move once it runs, so it can keep a loan of its own variable while it waits.
pub fn borrows_across_a_wait() -> bool {
    poll_once(async {
        let mut all = vec![1, 2, 3];
        let first = &mut all[0];
        std::future::ready(()).await;
        *first += 1;
        all.len()
    })
}

pub fn captures(name: &str, counts: &mut Vec<usize>) -> bool {
    let is_ready = poll_once(async {
        counts.push(name.len());
        std::future::ready(name).await;
        counts.push(1);
    });
    counts.clear();
    is_ready
}

/// The blocks inside of each other hand on what they demand.
pub fn nested<'a>(x: &'a str, y: &'a str) -> &'a str {
    let mut longest = x;
    poll_once(async {
        let inner = async {
            if y.len() > longest.len() {
                longest = y;
            }
        };
        inner.await;
    });
    longest
}

/// This one may move, and what is alive while it waits points out of it.
pub fn may_move<'a>(words: &'a [String]) -> Option<&'a str> {
    let mut coroutine = #[coroutine]
    || {
        for word in words {
            let len = word.len();
            yield &**word;
            let twice = &len;
            assert_eq!(*twice, word.len());
        }
        words.len()
    };
    match Pin::new(&mut coroutine).resume(()) {
        CoroutineState::Yielded(word) => Some(word),
        CoroutineState::Complete(_) => None,
    }
}

/// What it is given when it goes on comes from outside.
pub fn is_given(one: &str, two: &str) -> usize {
    let mut coroutine = pin!(
        #[coroutine]
        static |mut word: &str| {
            let mut sum = 0;
            loop {
                sum += word.len();
                word = yield sum;
                if word.is_empty() {
                    return sum;
                }
            }
        }
    );
    let mut last = 0;
    for word in [one, two, ""] {
        match resume(coroutine.as_mut(), word) {
            CoroutineState::Yielded(sum) | CoroutineState::Complete(sum) => last = sum,
        }
    }
    last
}

pub struct Noisy<'a>(&'a str);

impl Drop for Noisy<'_> {
    fn drop(&mut self) {
        std::hint::black_box(self.0);
    }
}

/// If the block is dropped while it waits, the value inside is dropped and looks at what it borrows.
pub fn dropped_while_it_waits(name: String) {
    let block = async {
        let noisy = Noisy(&name);
        std::future::pending::<()>().await;
        drop(noisy);
    };
    poll_once(block);
    drop(name);
}

/// A drop in a coroutine has a way out for the case that the coroutine is dropped during it. It leads to the next drop, but
/// no value gets there, so this next drop does not keep a loan alive. A wait in the block would hide that.
pub fn drops_one_after_the_other(name: String, other: String) -> bool {
    poll_once(async move {
        {
            let _noisy = Noisy(&name);
            let _other = other;
        }
        std::future::ready(()).await;
    })
}

pub fn a_guard_in_a_statement(cell: std::cell::RefCell<Option<String>>, text: String) -> bool {
    poll_once(async move {
        *cell.borrow_mut() = Some(text);
        std::future::ready(()).await;
    })
}

pub fn moved_in_and_out(name: String) -> bool {
    poll_once(async move {
        let mut name = name;
        std::future::ready(std::mem::take(&mut name)).await;
        name = String::new();
        name
    })
}

pub fn generated(words: &[String]) -> usize {
    let lengths = gen {
        for word in words {
            yield word.len();
        }
    };
    lengths.sum()
}

pub fn generic<T: Clone>(value: &T) -> bool {
    poll_once(async {
        let copy = value.clone();
        std::future::ready(&copy).await;
        copy
    })
}
