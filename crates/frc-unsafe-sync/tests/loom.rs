//! Every schedule of small cases, by loom: `cargo test -p frc-unsafe-sync --features loom-tests --test loom --release`.
//!
//! The last tests leave out a full fence or a step of the protocol. All of them fail then, which shows that loom looks
//! where it matters.

use frc_unsafe_sync::{Accepts, Outcome, Sleep, Steal, lend, scope, without_fences};
use loom::sync::Arc;
use loom::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use loom::thread;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// Explores the schedules with at most three preemptions, which is loom's own advice for models of this size.
fn explore(model: impl Fn() + Sync + Send + 'static) {
    let mut builder = loom::model::Builder::new();
    builder.preemption_bound = Some(3);
    builder.check(model);
}

/// Makes the tests of both deques from one text.
macro_rules! deque_models {
    ($deque:ident) => {
        mod $deque {
            use super::*;

            /// The owner pushes `before` tasks, a thief steals `steals` times, the owner pushes one more and pops all.
            /// Each task counts its own runs.
            pub fn every_task_runs_once(capacity: usize, before: usize, steals: usize) {
                let runs: Arc<Vec<AtomicUsize>> = Arc::new((0..=before).map(|_| AtomicUsize::new(0)).collect());
                let (owner, thief) = frc_unsafe_sync::$deque::deque_with_capacity::<()>(capacity);
                let ((), panic) = scope(0, |s| {
                    let push = |task: usize| {
                        let runs = Arc::clone(&runs);
                        owner.push(s.task(move |()| {
                            runs[task].fetch_add(1, Ordering::Relaxed);
                        }));
                    };
                    (0..before).for_each(push);
                    let other = thread::spawn(move || {
                        for _ in 0..steals {
                            if let Steal::Taken(task) = thief.steal() {
                                task.run(&());
                            }
                        }
                    });
                    push(before);
                    while let Some(task) = owner.pop() {
                        task.run(&());
                    }
                    other.join().unwrap();
                    assert!(s.is_over());
                });
                assert!(panic.is_none());
                for run in runs.iter() {
                    assert_eq!(run.load(Ordering::Relaxed), 1);
                }
            }

            #[test]
            fn the_last_task_goes_to_one_side() {
                explore(|| every_task_runs_once(4, 0, 2));
            }

            #[test]
            fn two_tasks_and_two_steals() {
                explore(|| every_task_runs_once(4, 1, 2));
            }

            #[test]
            fn the_buffer_grows_during_a_steal() {
                explore(|| every_task_runs_once(1, 1, 2));
            }

            #[test]
            fn two_thieves() {
                explore(|| {
                    let runs = Arc::new(AtomicUsize::new(0));
                    let (owner, thief) = frc_unsafe_sync::$deque::deque_with_capacity::<()>(2);
                    scope(0, |s| {
                        for _ in 0..2 {
                            let runs = Arc::clone(&runs);
                            owner.push(s.task(move |()| {
                                runs.fetch_add(1, Ordering::Relaxed);
                            }));
                        }
                        let thieves = [thief.clone(), thief].map(|thief| {
                            thread::spawn(move || {
                                if let Steal::Taken(task) = thief.steal() {
                                    task.run(&());
                                }
                            })
                        });
                        while let Some(task) = owner.pop() {
                            task.run(&());
                        }
                        thieves.map(|thief| thief.join().unwrap());
                    });
                    assert_eq!(runs.load(Ordering::Relaxed), 2);
                });
            }

            #[test]
            fn lent_work_is_visible_when_the_latch_is_set() {
                explore(|| {
                    let (owner, thief) = frc_unsafe_sync::$deque::deque_with_capacity::<()>(2);
                    let other = thread::spawn(move || {
                        if let Steal::Taken(task) = thief.steal() {
                            task.run(&());
                        }
                    });
                    let mut written = 0;
                    let ((), outcome) = lend(
                        0,
                        |()| {
                            written = 7;
                            vec![1, 2, 3]
                        },
                        |task, latch| {
                            owner.push(task);
                            if let Some(task) = owner.pop() {
                                task.run(&());
                            }
                            while !latch.is_set() {
                                thread::yield_now();
                            }
                        },
                    );
                    assert!(matches!(outcome, Outcome::Finished(values) if values == [1, 2, 3]));
                    assert_eq!(written, 7);
                    other.join().unwrap();
                });
            }
        }
    };
}

deque_models!(chase_lev);
deque_models!(locked);

/// Worker 0 publishes `tasks` tasks one after the other, as a counter. Worker 1 gets a thread when the team asks for
/// one, takes them and sleeps in between. A lost wake-up is a deadlock, and loom reports it.
fn publish_to_a_sleeper(tasks: usize) {
    let sleep = Arc::new(Sleep::new(2));
    let queue = Arc::new(AtomicUsize::new(0));
    let mut threads = Vec::new();
    for _ in 0..tasks {
        queue.fetch_add(1, Ordering::Relaxed);
        if let Some(worker) = sleep.published() {
            let (sleep, queue) = (Arc::clone(&sleep), Arc::clone(&queue));
            threads.push(thread::spawn(move || {
                let mut taken = 0;
                loop {
                    let waiting = queue.load(Ordering::Relaxed);
                    if waiting > 0 {
                        queue.fetch_sub(1, Ordering::Relaxed);
                        taken += 1;
                        if taken == tasks {
                            assert!(sleep.searched(Accepts::Everything).is_none());
                            return;
                        }
                    } else {
                        sleep.sleep(worker, Accepts::Everything, || queue.load(Ordering::Relaxed) > 0);
                    }
                }
            }));
        }
    }
    assert_eq!(threads.len(), 1, "one worker, one thread");
    threads.into_iter().for_each(|thread| thread.join().unwrap());
}

#[test]
fn a_publisher_wakes_a_sleeper() {
    explore(|| publish_to_a_sleeper(2));
}

/// A worker waits for something that only it cares about.
fn wait_for_a_flag(accepts: Accepts) {
    let sleep = Arc::new(Sleep::new(1));
    let over = Arc::new(AtomicBool::new(false));
    let other = {
        let (sleep, over) = (Arc::clone(&sleep), Arc::clone(&over));
        thread::spawn(move || {
            over.store(true, Ordering::Relaxed);
            sleep.wake(0);
        })
    };
    sleep.search(accepts);
    while !over.load(Ordering::Relaxed) {
        sleep.sleep(0, accepts, || over.load(Ordering::Relaxed));
    }
    assert!(sleep.searched(accepts).is_none());
    other.join().unwrap();
}

#[test]
fn a_waiting_worker_is_woken() {
    explore(|| wait_for_a_flag(Accepts::Everything));
    explore(|| wait_for_a_flag(Accepts::Urgent));
}

#[test]
fn an_urgent_task_reaches_a_worker_that_waits_for_urgent_work() {
    explore(|| {
        let sleep = Arc::new(Sleep::new(1));
        let queue = Arc::new(AtomicUsize::new(0));
        let other = {
            let (sleep, queue) = (Arc::clone(&sleep), Arc::clone(&queue));
            thread::spawn(move || {
                queue.store(1, Ordering::Relaxed);
                assert!(sleep.published_urgent().is_none());
            })
        };
        while queue.load(Ordering::Relaxed) == 0 {
            sleep.sleep(0, Accepts::Urgent, || queue.load(Ordering::Relaxed) > 0);
        }
        other.join().unwrap();
    });
}

/// Worker 0 waits for a flag, and worker 1 has no thread yet. An urgent task arrives, and then the flag is set. Whether
/// worker 0 takes the task or leaves, one of the two has to look after it.
fn leave_while_an_urgent_task_waits(pass_on: bool) {
    let sleep = Arc::new(Sleep::new(2));
    let queue = Arc::new(AtomicUsize::new(0));
    let over = Arc::new(AtomicBool::new(false));
    let other = {
        let (sleep, queue, over) = (Arc::clone(&sleep), Arc::clone(&queue), Arc::clone(&over));
        thread::spawn(move || {
            queue.store(1, Ordering::Relaxed);
            let started = sleep.published_urgent();
            over.store(true, Ordering::Relaxed);
            sleep.wake(0);
            started
        })
    };
    let taken = loop {
        if over.load(Ordering::Relaxed) {
            break false;
        }
        if queue.load(Ordering::Relaxed) > 0 {
            break true;
        }
        sleep.sleep(0, Accepts::Urgent, || over.load(Ordering::Relaxed) || queue.load(Ordering::Relaxed) > 0);
    };
    let left = !taken && queue.load(Ordering::Relaxed) > 0;
    let started = if left && pass_on { sleep.published_urgent() } else { sleep.searched(Accepts::Urgent) };
    let started = started.or(other.join().unwrap());
    assert!(taken || started == Some(1), "an urgent task waits, and nobody looks for it");
}

#[test]
fn an_urgent_task_is_passed_on() {
    explore(|| leave_while_an_urgent_task_waits(true));
}

/// Whether loom finds a schedule that fails.
fn fails(model: impl Fn() + Sync + Send + 'static) -> bool {
    catch_unwind(AssertUnwindSafe(|| explore(model))).is_err()
}

#[test]
fn seeded_defect_without_fences_a_task_runs_twice_or_never() {
    assert!(without_fences(|| fails(|| chase_lev::every_task_runs_once(4, 1, 2))));
}

#[test]
fn seeded_defect_without_fences_a_wake_up_is_lost() {
    assert!(without_fences(|| fails(|| publish_to_a_sleeper(2))));
    assert!(without_fences(|| fails(|| wait_for_a_flag(Accepts::Everything))));
}

#[test]
fn seeded_defect_an_urgent_task_is_left_behind() {
    assert!(fails(|| leave_while_an_urgent_task_waits(false)));
}
