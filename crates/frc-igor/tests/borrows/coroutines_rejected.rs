//! Each public function has a fault in or around a coroutine that only the borrow checker finds.
#![feature(coroutines, coroutine_trait, stmt_expr_attributes)]

use std::ops::Coroutine;

fn take<T>(_: T) {}

/// It may move while it waits, and the reference would point to where it was.
pub fn borrows_its_own_variable() {
    take(
        #[coroutine]
        || {
            let own = String::new();
            let borrowed = &own;
            yield;
            take(borrowed);
        },
    );
}

/// The reference is not used before it waits, which does not help.
pub fn has_an_unused_loan() {
    take(
        #[coroutine]
        || {
            let mut own = vec![0];
            own.push({
                yield;
                1
            });
        },
    );
}

pub fn conflict_across_a_wait() {
    take(async {
        let mut all = vec![1, 2, 3];
        let first = &all[0];
        all.push(4);
        std::future::ready(()).await;
        take(first);
    });
}

pub fn moved_before_it_waits(name: String) {
    take(async move {
        std::future::ready(name).await;
        take(name);
    });
}

pub fn hands_out_its_own_variable() {
    take(
        #[coroutine]
        static || {
            let own = 1;
            yield &own;
        },
    );
}

pub fn borrowed_by_a_waiting_block() {
    let mut n = 1;
    let block = async {
        n += 1;
        std::future::ready(()).await;
        n += 1;
    };
    n += 1;
    take(block);
}

/// The block is dropped at the end, and the value in it looks at the name then.
pub fn dropped_too_late() {
    struct Noisy<'a>(&'a String);
    impl Drop for Noisy<'_> {
        fn drop(&mut self) {}
    }
    let block;
    let name = String::new();
    block = async {
        let noisy = Noisy(&name);
        std::future::ready(()).await;
        take(noisy);
    };
}

pub fn wants_what_it_captures_for_ever(name: &str) {
    fn forever<T: 'static>(_: T) {}
    forever(async move {
        std::future::ready(()).await;
        take(name);
    });
}

/// What is yielded goes through the type of the coroutine to whoever asked for it.
pub fn hands_out_less<'a, 'b>(word: &'b str) -> Box<dyn Coroutine<Yield = &'a str, Return = ()> + 'b> {
    Box::new(
        #[coroutine]
        move || {
            yield word;
        },
    )
}
