//! A session: one asupersync CPU scope, and the threads in it.

use crate::lane::{Cancelled, Worker, team};
use crate::topology::{Placement, Topology, place};
use asupersync::cx::{Cx, scoped_cpu::ScopedCpuError};
use frc_unsafe_sync::Payload;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// How often the session looks at its `Cx`.
const POLL: Duration = Duration::from_millis(1);

/// What the caller can choose.
#[derive(Clone, Copy, Debug, Default)]
pub struct Config {
    /// The most threads to use, as `-j` says. There are never more than physical cores.
    pub workers: Option<usize>,
    /// Lets the system choose the core of each thread.
    pub unpinned: bool,
}

/// What a session did. For people and for `frc why`; nothing in a build depends on it.
#[derive(Clone, Debug)]
pub struct Report {
    /// The most workers that the session could have.
    pub limit: usize,
    /// The workers that got a thread. Small jobs start few.
    pub workers: Vec<WorkerReport>,
}

/// What one worker did.
#[derive(Clone, Debug)]
pub struct WorkerReport {
    /// Its number.
    pub index: usize,
    /// Where it ran.
    pub placement: Placement,
    /// How many tasks it ran, without the root closure.
    pub tasks: u64,
    /// How many of them it took from others.
    pub stolen: u64,
    /// How often it found nothing and went to sleep.
    pub slept: u64,
}

/// Why a session has no result.
pub enum SessionError {
    /// The `Cx` was cancelled or ran out of budget.
    Cancelled,
    /// The root closure panicked, or let the panic of a task through.
    Panicked(Payload),
}

impl fmt::Display for SessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SessionError::Cancelled => f.write_str("the session was cancelled"),
            SessionError::Panicked(payload) => {
                let text = payload.downcast_ref::<String>().map(String::as_str);
                let text = text.or_else(|| payload.downcast_ref::<&str>().copied());
                write!(f, "a task panicked: {}", text.unwrap_or("(no message)"))
            }
        }
    }
}

impl fmt::Debug for SessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl std::error::Error for SessionError {}

pub(crate) enum Event {
    /// There is work for a worker that has no thread yet.
    Start(usize),
    /// The root closure has returned.
    Over,
}

/// Runs `root` on a team of threads, and returns when all of them have ended.
///
/// The threads come from `Cx::scoped_cpu`, so the runtime's limit for such threads holds. The first runs `root`, and
/// others start as work appears. This call blocks: make it from synchronous code or from `spawn_blocking`, never from a
/// thread that runs async tasks.
#[expect(clippy::result_large_err, reason = "asupersync chose the size of its error type")]
pub fn session<Caps, R>(
    cx: &Cx<Caps>,
    config: &Config,
    root: impl FnOnce(&Worker) -> R + Send,
) -> Result<(R, Report), SessionError>
where
    Caps: Send + Sync + 'static,
    R: Send,
{
    let topology = Topology::detect();
    let cores = topology.choose(config.workers);
    let (events, inbox) = channel();
    let mut workers: Vec<_> = team(cores, events.clone()).into_iter().map(Some).collect();
    let mut hire = |index: usize| workers[index].take().expect("a worker starts once");
    let result = Mutex::new(None);
    let reports = Mutex::new(Vec::new());
    let (result_slot, report_list) = (&result, &reports);
    let run = |worker: Worker, life: &mut dyn FnMut(&Worker)| {
        let index = worker.index();
        let placement = if config.unpinned { Placement::Anywhere } else { place(index, cores[index]) };
        life(&worker);
        let [tasks, stolen, slept] = worker.counts();
        let report = WorkerReport { index, placement, tasks, stolen, slept };
        report_list.lock().unwrap_or_else(|e| e.into_inner()).push(report);
    };
    let run = &run;

    let scoped = cx.scoped_cpu(cores.len(), |threads| {
        let first = hire(0);
        let lane = Arc::clone(first.lane());
        threads.spawn(move |_| {
            let mut root = Some(root);
            run(first, &mut |worker| {
                let root = root.take().expect("a worker lives once");
                let value = catch_unwind(AssertUnwindSafe(|| root(worker)));
                *result_slot.lock().unwrap_or_else(|e| e.into_inner()) = Some(value);
                worker.lane().finish();
                // The session waits for this event, so it is there to receive it.
                let _ = events.send(Event::Over);
            });
        })?;
        supervise(
            cx,
            &inbox,
            || lane.stop(),
            |index| {
                let worker = hire(index);
                threads.spawn(move |_| run(worker, &mut |worker| worker.work_until_the_end()))
            },
        );
        Ok(())
    });
    match scoped.and_then(|started: Result<(), ScopedCpuError>| started) {
        Ok(()) => {}
        Err(ScopedCpuError::Cancelled(_)) => return Err(SessionError::Cancelled),
        Err(error) => return Err(SessionError::Panicked(Box::new(error.to_string()))),
    }
    let value = match result.into_inner().unwrap_or_else(|e| e.into_inner()) {
        Some(Ok(value)) => value,
        Some(Err(payload)) if payload.is::<Cancelled>() => return Err(SessionError::Cancelled),
        Some(Err(payload)) => return Err(SessionError::Panicked(payload)),
        None => unreachable!("the scope has joined the first worker"),
    };
    let mut workers = reports.into_inner().unwrap_or_else(|e| e.into_inner());
    workers.sort_by_key(|worker| worker.index);
    Ok((value, Report { limit: cores.len(), workers }))
}

/// Starts threads as the lane asks for them, and passes cancellation on, until the root closure has returned.
fn supervise<Caps>(
    cx: &Cx<Caps>,
    inbox: &Receiver<Event>,
    stop: impl Fn(),
    mut start: impl FnMut(usize) -> Result<(), ScopedCpuError>,
) {
    loop {
        let refused = match inbox.recv_timeout(POLL) {
            Ok(Event::Over) => return,
            Ok(Event::Start(index)) => start(index).is_err(),
            Err(_) => cx.checkpoint().is_err(),
        };
        if refused {
            stop();
        }
    }
}
