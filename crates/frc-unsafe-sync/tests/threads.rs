//! The same interfaces on real threads, and what a schedule does not decide: panics, dropped tasks, order. Small enough
//! for Miri: `cargo miri test -p frc-unsafe-sync --test threads`.

use frc_unsafe_sync::{Gap, Outcome, Steal, fill, lend, scope};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;

const TASKS: usize = if cfg!(miri) { 60 } else { 200_000 };

macro_rules! deque_tests {
    ($deque:ident) => {
        mod $deque {
            use super::*;

            #[test]
            fn the_owner_takes_the_newest_and_a_thief_the_oldest() {
                let ran = std::sync::Mutex::new(Vec::new());
                let (owner, thief) = frc_unsafe_sync::$deque::deque_with_capacity::<()>(1);
                let ran_ref = &ran;
                scope(0, |s| {
                    assert!(owner.is_empty() && thief.is_empty());
                    assert!(owner.pop().is_none());
                    assert!(matches!(thief.steal(), Steal::Empty));
                    for task in 0..5 {
                        owner.push(s.task(move |()| ran_ref.lock().unwrap().push(task)));
                    }
                    assert!(!owner.is_empty() && !thief.is_empty());
                    for _ in 0..2 {
                        let Steal::Taken(task) = thief.steal() else { panic!("nobody else steals") };
                        task.run(&());
                    }
                    while let Some(task) = owner.pop() {
                        task.run(&());
                    }
                });
                assert_eq!(*ran.lock().unwrap(), [0, 1, 4, 3, 2]);
            }

            #[test]
            fn tasks_left_in_a_deque_are_given_back() {
                let dropped = AtomicUsize::new(0);
                struct Count<'a>(&'a AtomicUsize);
                impl Drop for Count<'_> {
                    fn drop(&mut self) {
                        self.0.fetch_add(1, Ordering::Relaxed);
                    }
                }
                let ((), panic) = scope(0, |s| {
                    let (owner, thief) = frc_unsafe_sync::$deque::deque_with_capacity::<()>(2);
                    for _ in 0..9 {
                        let count = Count(&dropped);
                        owner.push(s.task(move |()| {
                            let _count = &count;
                            unreachable!("nobody runs this");
                        }));
                    }
                    drop(owner);
                    assert!(!s.is_over());
                    drop(thief);
                    assert!(s.is_over());
                });
                assert!(panic.is_none());
                assert_eq!(dropped.into_inner(), 9);
            }

            #[test]
            fn every_task_runs_once_under_three_thieves() {
                let runs: Vec<AtomicUsize> = (0..TASKS).map(|_| AtomicUsize::new(0)).collect();
                let runs = &runs;
                let done = AtomicBool::new(false);
                let (owner, thief) = frc_unsafe_sync::$deque::deque_with_capacity::<()>(2);
                thread::scope(|threads| {
                    for _ in 0..3 {
                        let (thief, done) = (thief.clone(), &done);
                        threads.spawn(move || {
                            while !done.load(Ordering::Acquire) {
                                match thief.steal() {
                                    Steal::Taken(task) => {
                                        task.run(&());
                                    }
                                    Steal::Retry | Steal::Empty => thread::yield_now(),
                                }
                            }
                        });
                    }
                    scope(0, |s| {
                        for task in 0..TASKS {
                            owner.push(s.task(move |()| {
                                runs[task].fetch_add(1, Ordering::Relaxed);
                            }));
                            // Often enough that both sides meet at the last task.
                            if task % 3 == 0 {
                                while let Some(task) = owner.pop() {
                                    task.run(&());
                                }
                            }
                        }
                        while let Some(task) = owner.pop() {
                            task.run(&());
                        }
                    });
                    done.store(true, Ordering::Release);
                });
                let wrong = runs.iter().filter(|runs| runs.load(Ordering::Relaxed) != 1).count();
                assert_eq!(wrong, 0, "of {TASKS} tasks did not run exactly once");
            }
        }
    };
}

deque_tests!(chase_lev);
deque_tests!(locked);

#[test]
fn the_last_task_names_the_worker_that_waits() {
    lend(3, |()| (), |task, _| assert_eq!(task.run(&()), Some(3)));
    lend(3, |()| (), |task, _| assert_eq!(task.give_back(), Some(3)));
    scope(4, |s| {
        let tasks = [(); 3].map(|()| s.task(|()| ()));
        assert_eq!(tasks.map(|task| task.run(&())), [None, None, Some(4)]);
    });
}

#[test]
fn lent_work_finishes_panics_or_comes_back() {
    let text = String::from("borrowed");
    let (seen, outcome) = lend(
        0,
        |n: &usize| text.len() + n,
        |task, latch| {
            assert!(!latch.is_set());
            task.run(&2);
            latch.is_set()
        },
    );
    assert!(seen && matches!(outcome, Outcome::Finished(10)));

    let ((), outcome) = lend(
        0,
        |()| panic!("on purpose"),
        |task, _| {
            task.run(&());
        },
    );
    let Outcome::<_, ()>::Panicked(payload) = outcome else { panic!("the panic is lost") };
    assert_eq!(*payload.downcast::<&str>().unwrap(), "on purpose");

    let ((), outcome) = lend(0, |()| text, |task, _| drop(task));
    let Outcome::GivenBack(work) = outcome else { panic!("nobody ran it") };
    assert_eq!(work(&()), "borrowed");
}

#[test]
fn a_scope_waits_for_its_tasks_and_keeps_the_first_panic() {
    let total = AtomicUsize::new(0);
    let (value, panic) = scope(0, |s| {
        for n in 1..=4 {
            let (task, total) = (s.task(move |()| nested(n, s)), &total);
            // The task makes another one, on another thread. The scope must wait for both.
            fn nested<'scope>(n: usize, s: &'scope frc_unsafe_sync::Scope<'scope, '_, ()>) {
                let inner = s.task(move |()| assert!(n != 3, "three"));
                inner.run(&());
            }
            thread::scope(|threads| threads.spawn(|| task.run(&())).join()).unwrap();
            total.fetch_add(n, Ordering::Relaxed);
        }
        "value"
    });
    assert_eq!((value, total.into_inner()), ("value", 10));
    assert_eq!(*panic.expect("task 3 panics").downcast::<&str>().unwrap(), "three");
}

#[test]
fn a_vector_is_filled_from_both_ends() {
    let text = |n: usize| format!("value {n}");
    let values = fill(5, |gap: Gap<'_, String>| {
        let (left, right) = gap.split_at(2);
        thread::scope(|threads| {
            let right = threads.spawn(move || {
                let mut writer = right.writer();
                writer.push(text(2));
                let (first, rest) = writer.finish();
                let mut writer = rest.writer();
                writer.push(text(3));
                writer.push(text(4));
                first.join(writer.finish().0)
            });
            let mut writer = left.writer();
            writer.push(text(0));
            writer.push(text(1));
            writer.finish().0.join(right.join().unwrap())
        })
    });
    assert_eq!(values, ["value 0", "value 1", "value 2", "value 3", "value 4"]);
    assert_eq!(fill(0, |gap: Gap<'_, String>| gap.writer().finish().0), [""; 0]);
    assert_eq!(
        fill(2, |gap| {
            let mut writer = gap.writer();
            writer.push(());
            writer.push(());
            writer.finish().0
        }),
        [(), ()]
    );
}

/// The wrong uses of [`fill`]. None may produce a vector, and each value is dropped once.
#[test]
fn a_vector_with_a_hole_is_refused() {
    let dropped = AtomicUsize::new(0);
    struct Count<'a>(&'a AtomicUsize);
    impl Drop for Count<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    type Body = for<'v, 'a> fn(Gap<'v, Count<'a>>, &'a AtomicUsize) -> frc_unsafe_sync::Filled<'v, Count<'a>>;
    let wrong: [(&str, usize, Body); 4] = [
        ("too few", 1, |gap, dropped| {
            let mut writer = gap.writer();
            writer.push(Count(dropped));
            writer.finish().0
        }),
        ("not from the start", 2, |gap, dropped| {
            let mut writer = gap.split_at(1).1.writer();
            writer.push(Count(dropped));
            writer.push(Count(dropped));
            writer.finish().0
        }),
        ("wrong order", 3, |gap, dropped| {
            let [left, right] = <[_; 2]>::from(gap.split_at(1)).map(|gap| {
                let mut writer = gap.writer();
                writer.push(Count(dropped));
                writer.finish().0
            });
            right.join(left)
        }),
        // Three are written, and the fourth has no place.
        ("too many", 4, |gap, dropped| {
            let mut writer = gap.writer();
            (0..4).for_each(|_| writer.push(Count(dropped)));
            writer.finish().0
        }),
    ];
    for (name, written, body) in wrong {
        dropped.store(0, Ordering::Relaxed);
        let result =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| fill(3, |gap| body(gap, &dropped)).len()));
        assert!(result.is_err(), "{name} was accepted");
        let expected = if name == "wrong order" { 2 } else { written };
        assert_eq!(dropped.load(Ordering::Relaxed), expected, "{name}");
    }
}
