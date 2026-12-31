//! The lane on real threads: results, order, ends, panics and cancellation.

use asupersync::cx::Cx;
use asupersync::runtime::{Runtime, RuntimeBuilder};
use asupersync::types::Budget;
use frc_spark::{Config, OpenSet, Placement, Priority, Report, SessionError, Topology, Worker};
use frc_spark::{Core, join, par_map, scope, session};
use std::hint::spin_loop;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

/// A runtime, and a `Cx` that belongs to it.
fn runtime(limit: Option<usize>) -> (Runtime, Cx) {
    let mut builder = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false);
    if let Some(limit) = limit {
        builder = builder.scoped_cpu_worker_limit(limit);
    }
    let runtime = builder.build().unwrap();
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    (runtime, cx)
}

/// A session with at most this many workers. Unpinned, because other tests run beside this one.
fn with_workers<R: Send>(workers: usize, root: impl FnOnce(&Worker) -> R + Send) -> Result<(R, Report), SessionError> {
    let (_runtime, cx) = runtime(None);
    session(&cx, &Config { workers: Some(workers), unpinned: true }, root)
}

/// SplitMix64, so that a failure can be repeated from its seed.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, end: u64) -> u64 {
        self.next() % end
    }
}

const WORKERS: [usize; 4] = [1, 2, 3, 8];

#[test]
fn join_returns_both_results_at_any_depth() {
    fn sum(w: &Worker, numbers: &[u64]) -> u64 {
        match numbers {
            [] => 0,
            [one] => *one,
            _ => {
                let (left, right) = numbers.split_at(numbers.len() / 3 + 1);
                let (left, right) = join(w, |w| sum(w, left), |w| sum(w, right));
                left + right
            }
        }
    }
    let numbers: Vec<u64> = (0..100_000).collect();
    for workers in WORKERS {
        let (total, report) = with_workers(workers, |w| sum(w, &numbers)).unwrap();
        assert_eq!(total, 4_999_950_000, "with {workers} workers");
        // Each number but the first came out of one join, and each join runs one task.
        assert_eq!(report.workers.iter().map(|worker| worker.tasks).sum::<u64>(), 99_999, "with {workers} workers");
        assert!(report.workers.len() <= workers);
    }
}

/// One random schedule: items take random times, and the estimates have nothing to do with them.
struct Schedule {
    items: Vec<(usize, u64, u32)>,
}

impl Schedule {
    fn new(seed: u64) -> Self {
        let mut random = Random(seed);
        let len = random.below(120) as usize;
        let item = |index| (index, random.below(400), [1, 9_000, 40_000][random.below(3) as usize]);
        Schedule { items: (0..len).map(item).collect() }
    }

    fn work(&(index, spins, _): &(usize, u64, u32)) -> String {
        (0..spins).for_each(|_| spin_loop());
        if spins % 50 == 0 {
            thread::yield_now();
        }
        format!("result {index}")
    }

    fn expected(&self) -> Vec<String> {
        self.items.iter().map(|item| format!("result {}", item.0)).collect()
    }
}

/// How many of 1,000 random schedules give results in another order than that of the items.
fn schedules_out_of_order(map: impl Fn(&Worker, &Schedule) -> Vec<String> + Sync) -> Vec<u64> {
    let mut wrong = Vec::new();
    for (session, workers) in WORKERS.into_iter().enumerate() {
        let seeds = session as u64 * 250..(session as u64 + 1) * 250;
        let (found, _) = with_workers(workers, |w| {
            let differs = |seed: &u64| {
                let schedule = Schedule::new(*seed);
                map(w, &schedule) != schedule.expected()
            };
            seeds.filter(differs).collect::<Vec<_>>()
        })
        .unwrap();
        wrong.extend(found);
    }
    wrong
}

#[test]
fn par_map_keeps_the_order_under_1000_random_schedules() {
    let wrong = schedules_out_of_order(|w, schedule| {
        par_map(w, &schedule.items, |item| item.2, |_, item| Schedule::work(item))
    });
    assert_eq!(wrong, [0; 0], "seeds of schedules with another order");
}

/// The first item ends when all others are done, so somebody else has to get them. The list has a short item in the middle,
/// which does not show that there is a long one.
#[test]
fn a_long_item_holds_nobody_back() {
    for place in [0, 1, 62] {
        let done = AtomicUsize::new(0);
        let items: Vec<usize> = (0..64).collect();
        let cost = |item: &usize| if *item == place { 1_000_000 } else { 1 };
        let work = |_: &Worker, item: &usize| {
            if *item != place {
                return done.fetch_add(1, Ordering::Relaxed);
            }
            let start = Instant::now();
            while done.load(Ordering::Relaxed) < 63 && start.elapsed() < Duration::from_secs(20) {
                thread::yield_now();
            }
            done.load(Ordering::Relaxed)
        };
        let (results, _) = with_workers(2, |w| par_map(w, &items, cost, work)).unwrap();
        assert_eq!(results[place], 63, "item {place} waited in vain");
    }
}

#[test]
fn seeded_defect_results_in_the_order_of_arrival_are_noticed() {
    let wrong = schedules_out_of_order(|w, schedule| {
        let arrived = Mutex::new(Vec::new());
        par_map(
            w,
            &schedule.items,
            |item| item.2,
            |_, item| {
                let result = Schedule::work(item);
                arrived.lock().unwrap().push(result);
            },
        );
        arrived.into_inner().unwrap()
    });
    assert!(!wrong.is_empty(), "no schedule showed the defect, so the order test proves nothing");
}

#[test]
fn a_panic_reaches_the_caller_after_the_other_side_is_over() {
    for workers in WORKERS {
        let (messages, _) = with_workers(workers, |w| {
            let finished = AtomicUsize::new(0);
            let slow = || {
                thread::sleep(Duration::from_millis(2));
                finished.fetch_add(1, Ordering::Relaxed);
            };
            let message = |run: &dyn Fn()| {
                let payload = catch_unwind(AssertUnwindSafe(run)).expect_err("it panics");
                *payload.downcast::<&str>().unwrap()
            };
            let messages = [
                message(&|| _ = join(w, |_| panic!("first"), |_| slow())),
                message(&|| _ = join(w, |_| slow(), |_| panic!("second"))),
                message(&|| {
                    scope(w, Priority::Bulk, |s| {
                        s.spawn(w, |_| slow());
                        s.spawn(w, |_| panic!("task"));
                        s.spawn(w, |_| slow());
                    });
                }),
                message(&|| {
                    par_map(w, &[1, 2, 3], |_| 100_000, |_, n| assert!(*n != 2, "item"));
                }),
            ];
            assert_eq!(finished.load(Ordering::Relaxed), 4);
            // The session goes on.
            assert_eq!(join(w, |_| 1, |_| 2), (1, 2));
            messages
        })
        .unwrap();
        assert_eq!(messages, ["first", "second", "task", "item"], "with {workers} workers");
    }
    let Err(SessionError::Panicked(payload)) = with_workers(2, |_| panic!("root")) else { panic!("no error") };
    assert_eq!(*payload.downcast::<&str>().unwrap(), "root");
}

#[test]
fn tasks_of_a_scope_borrow_and_make_more_tasks() {
    for workers in WORKERS {
        let counts: Vec<AtomicUsize> = (0..64).map(|_| AtomicUsize::new(0)).collect();
        let (counts, first) = (&counts, "borrowed".to_string());
        let (length, _) = with_workers(workers, |w| {
            scope(w, Priority::Idle, |s| {
                for outer in 0..8 {
                    s.spawn(w, move |w| {
                        assert_eq!(w.priority(), Priority::Idle);
                        for inner in 0..8 {
                            s.spawn(w, move |_| {
                                counts[8 * outer + inner].fetch_add(1, Ordering::Relaxed);
                            });
                        }
                    });
                }
                first.len()
            })
        })
        .unwrap();
        assert_eq!(length, 8);
        assert!(counts.iter().all(|count| count.load(Ordering::Relaxed) == 1), "with {workers} workers");
    }
}

/// Numbers below `end` that lead to others: a graph in which every node is found many times.
fn neighbours(seed: u64, node: u64, end: u64) -> [u64; 3] {
    let mut random = Random(seed ^ node.wrapping_mul(0x1234_5679));
    [node + 1, random.below(end), random.below(end)].map(|next| next % end)
}

#[test]
fn an_open_set_runs_every_key_once_and_ends() {
    const NODES: u64 = 2_000;
    for seed in 0..40 {
        let runs: Vec<AtomicUsize> = (0..NODES).map(|_| AtomicUsize::new(0)).collect();
        let workers = WORKERS[seed as usize % WORKERS.len()];
        with_workers(workers, |w| {
            let set = OpenSet::new();
            set.producer().unwrap().insert(0, || 0);
            let cost = |node: &u64| if node.is_multiple_of(7) { 30_000 } else { 500 };
            set.drain(w, cost, |_, node, found| {
                runs[node as usize].fetch_add(1, Ordering::Relaxed);
                for next in neighbours(seed, node, NODES) {
                    found.insert(next, || next);
                }
            });
            assert!(set.producer().is_none(), "a complete set takes no producer");
        })
        .unwrap();
        // Every node leads to its successor, so all are reachable.
        let wrong = runs.iter().filter(|runs| runs.load(Ordering::Relaxed) != 1).count();
        assert_eq!(wrong, 0, "nodes that did not run once, seed {seed}, {workers} workers");
    }
}

/// A running item can start something that finds more items later, such as a child process.
#[test]
fn a_running_item_gets_a_producer() {
    for workers in WORKERS {
        let ran = AtomicUsize::new(0);
        let set = OpenSet::new();
        set.producer().unwrap().insert(0, || 0);
        thread::scope(|threads| {
            with_workers(workers, |w| {
                set.drain(
                    w,
                    |_| 1_000,
                    |_, key, _| {
                        ran.fetch_add(1, Ordering::Relaxed);
                        if key < 10 {
                            let producer = set.producer().expect("an item is running, so the set is open");
                            threads.spawn(move || {
                                thread::sleep(Duration::from_micros(300));
                                producer.insert(key + 1, || key + 1);
                            });
                        }
                    },
                );
                assert!(set.producer().is_none(), "a complete set takes no producer");
            })
            .unwrap();
        });
        assert_eq!(ran.load(Ordering::Relaxed), 11, "with {workers} workers");
    }
}

#[test]
fn an_open_set_waits_for_late_producers() {
    for workers in WORKERS {
        let ran = AtomicUsize::new(0);
        let producers_gone = AtomicBool::new(false);
        let set = OpenSet::new();
        thread::scope(|threads| {
            let producer = set.producer().unwrap();
            let late = producer.clone();
            threads.spawn(|| {
                let producer = producer;
                for key in 0..20 {
                    thread::sleep(Duration::from_micros(300));
                    assert!(producer.insert(key, || key));
                    assert!(!producer.insert(key, || unreachable!("the key is known")));
                }
            });
            threads.spawn(|| {
                let late = late;
                thread::sleep(Duration::from_millis(30));
                late.insert(1_000, || 1_000);
                producers_gone.store(true, Ordering::Release);
            });
            with_workers(workers, |w| {
                set.drain(
                    w,
                    |_| 1_000,
                    |_, key, found| {
                        ran.fetch_add(1, Ordering::Relaxed);
                        if key < 1_000 {
                            found.insert(key + 100, || key + 1_000);
                        }
                    },
                );
                assert!(producers_gone.load(Ordering::Acquire), "the set ended while a producer was left");
            })
            .unwrap();
        });
        // 20 from the first producer, one follow-up for each, and one from the late producer.
        assert_eq!(ran.into_inner(), 41, "with {workers} workers");
    }
}

/// Counts how many of its kind exist.
struct Counted<'a>(&'a AtomicUsize);

impl<'a> Counted<'a> {
    fn new(alive: &'a AtomicUsize) -> Self {
        alive.fetch_add(1, Ordering::Relaxed);
        Counted(alive)
    }
}

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

#[test]
fn cancellation_ends_the_workers_and_releases_everything() {
    // Each of these would run for minutes.
    type Endless = fn(&Worker, &(dyn Fn() + Sync), &AtomicUsize);
    let endless: [(&str, Endless); 4] = [
        ("par_map", |w, step, alive| {
            let results = par_map(
                w,
                &[(); 10_000_000],
                |_| 20_000,
                |_, _| {
                    step();
                    Counted::new(alive)
                },
            );
            unreachable!("{} results", results.len());
        }),
        ("join", |w, step, alive| {
            fn endless(w: &Worker, step: &(dyn Fn() + Sync), alive: &AtomicUsize, depth: u32) {
                let _counted = Counted::new(alive);
                step();
                if depth < 40 {
                    join(w, |w| endless(w, step, alive, depth + 1), |w| endless(w, step, alive, depth + 1));
                }
            }
            endless(w, step, alive, 0);
        }),
        ("scope", |w, step, alive| {
            scope(w, Priority::Bulk, |s| {
                for _ in 0..100_000 {
                    let counted = Counted::new(alive);
                    s.spawn(w, move |_| {
                        let _counted = counted;
                        step();
                        thread::sleep(Duration::from_millis(1));
                    });
                }
            });
        }),
        ("a set with a producer that never goes", |w, step, alive| {
            let set = OpenSet::new();
            let producer = set.producer().unwrap();
            producer.insert(0_u64, || Counted::new(alive));
            set.drain(w, |_| 1_000, |_, _counted, _| step());
        }),
    ];
    for (name, endless) in endless {
        for workers in WORKERS {
            let (_runtime, cx) = runtime(None);
            let (alive, steps, cancelled_at) = (AtomicUsize::new(0), AtomicUsize::new(0), Mutex::new(None));
            let config = Config { workers: Some(workers), unpinned: true };
            let result = thread::scope(|threads| {
                threads.spawn(|| {
                    while steps.load(Ordering::Relaxed) == 0 {
                        thread::yield_now();
                    }
                    thread::sleep(Duration::from_millis(3));
                    *cancelled_at.lock().unwrap() = Some(Instant::now());
                    cx.set_cancel_requested(true);
                });
                let step = || {
                    steps.fetch_add(1, Ordering::Relaxed);
                };
                session(&cx, &config, |w| endless(w, &step, &alive))
            });
            let quiet_after = cancelled_at.into_inner().unwrap().expect("it was cancelled").elapsed();
            assert!(matches!(result, Err(SessionError::Cancelled)), "{name}, {workers} workers: {result:?}");
            assert_eq!(alive.load(Ordering::Relaxed), 0, "{name}, {workers} workers: values were not released");
            // The plan's target is 5 ms. This limit only tells an end from a hang on a busy machine.
            assert!(quiet_after < Duration::from_secs(5), "{name}, {workers} workers: took {quiet_after:?}");
            println!("{name}, {workers} workers: quiet after {quiet_after:?}");
        }
    }
}

#[test]
fn a_cancelled_cx_starts_nothing() {
    let (_runtime, cx) = runtime(None);
    cx.set_cancel_requested(true);
    let result = session(&cx, &Config::default(), |_| unreachable!("the root closure ran"));
    assert!(matches!(result, Err(SessionError::Cancelled)));
}

#[test]
fn a_worker_that_waits_for_chain_work_takes_no_bulk_task() {
    if Topology::detect().choose(Some(2)).len() < 2 {
        println!("only one core here, so this test did not run");
        return;
    }
    let (waits_for_chain, chain_started) = (AtomicBool::new(false), AtomicBool::new(false));
    let (held_up, bulk_ran) = (AtomicUsize::new(0), AtomicUsize::new(0));
    with_workers(2, |w| {
        assert_eq!(w.index(), 0);
        scope(w, Priority::Bulk, |bulk| {
            for _ in 0..50 {
                bulk.spawn(w, |w| {
                    bulk_ran.fetch_add(1, Ordering::Relaxed);
                    if w.index() == 0 && waits_for_chain.load(Ordering::Relaxed) {
                        held_up.fetch_add(1, Ordering::Relaxed);
                    }
                });
            }
            w.with_priority(Priority::Chain, |w| {
                let first = |_: &Worker| {
                    // The other worker has to take the second half, so that this one waits for it.
                    while !chain_started.load(Ordering::Acquire) {
                        thread::yield_now();
                    }
                    waits_for_chain.store(true, Ordering::Relaxed);
                };
                join(w, first, |w| {
                    assert_eq!((w.index(), w.priority()), (1, Priority::Chain));
                    chain_started.store(true, Ordering::Release);
                    thread::sleep(Duration::from_millis(5));
                });
            });
            waits_for_chain.store(false, Ordering::Relaxed);
        });
    })
    .unwrap();
    assert_eq!(bulk_ran.into_inner(), 50);
    assert_eq!(held_up.into_inner(), 0, "bulk tasks ran on the worker that the chain waits for");
}

#[test]
fn a_scope_of_another_session_is_refused() {
    let result = with_workers(1, |outer| {
        scope(outer, Priority::Bulk, |tasks| {
            with_workers(1, |inner| tasks.spawn(inner, |_| ())).unwrap();
        });
    });
    let Err(SessionError::Panicked(payload)) = result else { panic!("the mix-up went unnoticed") };
    let message = payload.downcast::<String>().map_or_else(|payload| format!("{payload:?}"), |message| *message);
    assert!(message.contains("another session"), "{message}");
}

#[test]
fn small_jobs_start_one_thread_and_large_ones_more() {
    let ((), report) = with_workers(8, |w| {
        par_map(w, &[1, 2, 3], |_| 100, |_, n| n + 1);
    })
    .unwrap();
    assert_eq!(report.workers.len(), 1, "{report:?}");

    if report.limit < 2 {
        println!("only one core here, so the second half of this test did not run");
        return;
    }
    let ((most, team), report) = with_workers(8, |w| {
        let (running, most) = (AtomicUsize::new(0), AtomicUsize::new(0));
        par_map(
            w,
            &[(); 64],
            |_| 1_000_000,
            |_, _| {
                most.fetch_max(running.fetch_add(1, Ordering::Relaxed) + 1, Ordering::Relaxed);
                thread::sleep(Duration::from_millis(1));
                running.fetch_sub(1, Ordering::Relaxed);
            },
        );
        assert_eq!(
            par_map(w, &[(); 64], |_| 1_000_000, |w, _| w.index()).iter().find(|index| **index >= w.team()),
            None
        );
        (most.into_inner(), w.team())
    })
    .unwrap();
    assert_eq!(team, report.limit);
    assert_eq!(most, report.limit, "64 long items keep every worker busy: {report:?}");
    assert_eq!(report.workers.len(), report.limit);
    assert!(report.workers.iter().skip(1).all(|worker| worker.stolen > 0), "{report:?}");
}

#[test]
fn a_session_completes_when_the_runtime_admits_fewer_threads() {
    let (_runtime, cx) = runtime(Some(1));
    let items: Vec<u64> = (0..1_000).collect();
    let (doubled, report) =
        session(&cx, &Config { workers: Some(8), unpinned: true }, |w| par_map(w, &items, |_| 50_000, |_, n| 2 * n))
            .unwrap();
    assert!(doubled.iter().zip(&items).all(|(double, n)| *double == 2 * n));
    println!("{report:?}");
}

#[test]
fn the_report_says_where_each_worker_ran() {
    let (_runtime, cx) = runtime(None);
    let (_, report) = session(&cx, &Config::default(), |w| {
        par_map(w, &[(); 4096], |_| 1_000_000, |_, _| thread::sleep(Duration::from_micros(20)))
    })
    .unwrap();
    println!("{report:#?}");
    for worker in &report.workers {
        if cfg!(target_os = "linux") {
            // Read back from the kernel. A refusal is a correct answer too, but not on the machines that run this.
            assert!(matches!(worker.placement, Placement::Pinned(_)), "{worker:?}");
        } else if cfg!(target_os = "macos") {
            assert!(matches!(worker.placement, Placement::Class(_)), "{worker:?}");
        }
    }
    let mut placements: Vec<String> = report.workers.iter().map(|worker| format!("{:?}", worker.placement)).collect();
    placements.dedup();
    if cfg!(target_os = "linux") {
        assert_eq!(placements.len(), report.workers.len(), "two workers share a CPU");
    }
}

#[test]
fn the_topology_of_a_machine_with_two_caches() {
    // Two caches, two cores each, two threads per core, numbered as Linux does it on a Threadripper.
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("two-caches");
    // The same machine, but each cache is described by one CPU only, and each core by its first thread.
    let short = Path::new(env!("CARGO_TARGET_TMPDIR")).join("two-caches-once");
    for cpu in 0..8 {
        let (core, domain) = (cpu % 4, cpu % 4 / 2);
        for (file, text) in [
            ("topology/thread_siblings_list", format!("{core},{}\n", core + 4)),
            ("cache/index0/level", "1\n".into()),
            ("cache/index0/shared_cpu_list", format!("{core},{}\n", core + 4)),
            ("cache/index3/level", "3\n".into()),
            (
                "cache/index3/shared_cpu_list",
                format!("{}-{},{}-{}\n", 2 * domain, 2 * domain + 1, 2 * domain + 4, 2 * domain + 5),
            ),
        ] {
            let is_first = if file.starts_with("cache") { cpu == 0 || cpu == 2 } else { cpu < 4 };
            for folder in [Some(&folder), is_first.then_some(&short)].into_iter().flatten() {
                let path = folder.join(format!("cpu{cpu}")).join(file);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, &text).unwrap();
            }
        }
    }
    let core = |cpu, domain| Core { cpu: Some(cpu), domain };
    let all = Topology::read(&folder, &[0, 1, 2, 3, 4, 5, 6, 7]);
    assert_eq!(all.cores, [core(0, 0), core(1, 0), core(2, 2), core(3, 2)]);
    assert_eq!(Topology::read(&short, &[0, 1, 2, 3, 4, 5, 6, 7]), all);
    // A container that may use the second threads of cores 1 and 2, and both of core 3.
    let some = Topology::read(&folder, &[3, 5, 6, 7, 99]);
    assert_eq!(some.cores, [core(5, 0), core(3, 2), core(6, 2)]);
    assert!(Topology::read(&folder.join("missing"), &[0]).cores.is_empty());
    assert_eq!(all.choose(Some(1)), [core(0, 0)]);
    assert_eq!(all.choose(Some(0)).len(), 1);
}
