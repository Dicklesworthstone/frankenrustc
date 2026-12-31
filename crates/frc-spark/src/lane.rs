//! The workers, their queues, and `join`.

use crate::session::Event;
use crate::topology::Core;
#[cfg(not(feature = "locked-deque"))]
use frc_unsafe_sync::chase_lev as queue;
#[cfg(feature = "locked-deque")]
use frc_unsafe_sync::locked as queue;
use frc_unsafe_sync::{Accepts, Outcome, Padded, Payload, Sleep, Steal, Task, lend};
use std::cell::Cell;
use std::hint::spin_loop;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc::Sender;

/// Which task goes first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Priority {
    /// On the critical path of the build: outlines, macro crates, seals. Always goes first.
    Chain,
    /// Bodies and instances.
    Bulk,
    /// Writing results to the store, and speculation.
    Idle,
}

const PRIORITIES: [Priority; 3] = [Priority::Chain, Priority::Bulk, Priority::Idle];

/// The payload with which a cancelled task unwinds. Code that catches panics has to pass it on.
#[derive(Debug)]
pub struct Cancelled;

/// How often a worker looks at all queues before it sleeps. The pause between two looks grows.
const LOOKS: u32 = 8;

/// What the workers of a session share.
pub(crate) struct Lane {
    /// For each worker its queues by priority.
    thieves: Vec<[queue::Thief<Worker>; 3]>,
    sleep: Sleep,
    /// Chain tasks that wait in some queue. While this is zero, no worker needs to look for them.
    chain_waiting: Padded<AtomicUsize>,
    stopped: AtomicBool,
    over: AtomicBool,
    events: Sender<Event>,
}

impl Lane {
    /// Cancels: from now on tasks are dropped and not run.
    pub(crate) fn stop(&self) {
        self.stopped.store(true, Ordering::Release);
        self.sleep.wake_all();
    }

    /// The root closure has returned, so no task is left.
    pub(crate) fn finish(&self) {
        self.over.store(true, Ordering::Release);
        self.sleep.wake_all();
    }

    pub(crate) fn wake(&self, worker: usize) {
        self.sleep.wake(worker);
    }

    fn start(&self, worker: Option<usize>) {
        if let Some(worker) = worker {
            // The session listens until the root closure has returned. After that no thread is needed.
            let _ = self.events.send(Event::Start(worker));
        }
    }

    fn has_work(&self, accepts: Accepts) -> bool {
        let queues = if accepts == Accepts::Urgent { 1 } else { PRIORITIES.len() };
        self.thieves.iter().any(|thieves| thieves[..queues].iter().any(|thief| !thief.is_empty()))
    }
}

/// One thread of the lane. A task gets the worker that runs it.
pub struct Worker {
    index: usize,
    lane: Arc<Lane>,
    queues: [queue::Owner<Worker>; 3],
    /// Whom to steal from, the nearest first.
    victims: Vec<usize>,
    /// The priority of the running task.
    priority: Cell<Priority>,
    tasks: Cell<u64>,
    stolen: Cell<u64>,
    slept: Cell<u64>,
}

/// Makes the workers of a session, one for each core.
pub(crate) fn team(cores: &[Core], events: Sender<Event>) -> Vec<Worker> {
    let (owners, thieves): (Vec<_>, Vec<_>) = cores
        .iter()
        .map(|_| {
            let queues = PRIORITIES.map(|_| queue::deque());
            let thieves = queues.each_ref().map(|(_, thief)| thief.clone());
            (queues.map(|(owner, _)| owner), thieves)
        })
        .unzip();
    let lane = Arc::new(Lane {
        thieves,
        sleep: Sleep::new(cores.len()),
        chain_waiting: Padded::default(),
        stopped: AtomicBool::new(false),
        over: AtomicBool::new(false),
        events,
    });
    let worker = |(index, queues)| Worker {
        index,
        lane: Arc::clone(&lane),
        queues,
        victims: victims(cores, index),
        priority: Cell::new(Priority::Bulk),
        tasks: Cell::new(0),
        stolen: Cell::new(0),
        slept: Cell::new(0),
    };
    owners.into_iter().enumerate().map(worker).collect()
}

/// All other workers: first those with the same L3 cache, then the rest. Each worker starts with its successor, so that
/// thieves spread out.
fn victims(cores: &[Core], thief: usize) -> Vec<usize> {
    let others = (1..cores.len()).map(|step| (thief + step) % cores.len());
    let (near, far): (Vec<_>, Vec<_>) = others.partition(|&other| cores[other].domain == cores[thief].domain);
    [near, far].concat()
}

impl Worker {
    /// The number of this worker in the session. It is for statistics, and for memory that each worker keeps from one task
    /// to the next. No result may depend on it.
    pub fn index(&self) -> usize {
        self.index
    }

    /// How many workers the session can have. Every [`index`](Self::index) is below this.
    pub fn team(&self) -> usize {
        self.lane.thieves.len()
    }

    /// The priority of the running task. [`join`], [`par_map`](crate::par_map) and [`OpenSet`](crate::OpenSet) use it for
    /// the tasks they make.
    pub fn priority(&self) -> Priority {
        self.priority.get()
    }

    /// Runs `work` here and now, and gives the tasks that it makes another priority.
    pub fn with_priority<R>(&self, priority: Priority, work: impl FnOnce(&Worker) -> R) -> R {
        struct Restore<'a>(&'a Cell<Priority>, Priority);
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                self.0.set(self.1);
            }
        }
        let _restore = Restore(&self.priority, self.priority.replace(priority));
        work(self)
    }

    /// Whether the session was cancelled.
    #[inline]
    pub fn is_cancelled(&self) -> bool {
        self.lane.stopped.load(Ordering::Acquire)
    }

    /// Ends the running task if the session was cancelled. A task that runs for long has to call this now and then.
    #[inline]
    pub fn checkpoint(&self) {
        if self.is_cancelled() {
            // No message is printed: this is not a defect.
            resume_unwind(Box::new(Cancelled));
        }
    }

    pub(crate) fn lane(&self) -> &Arc<Lane> {
        &self.lane
    }

    pub(crate) fn counts(&self) -> [u64; 3] {
        [&self.tasks, &self.stolen, &self.slept].map(Cell::get)
    }

    /// Whether this worker has nothing of the running priority to give away.
    #[inline]
    pub(crate) fn is_hungry(&self) -> bool {
        self.queues[self.priority.get() as usize].is_empty()
    }

    /// Makes a task available to all workers.
    #[inline]
    pub(crate) fn push(&self, priority: Priority, task: Task<Worker>) {
        let lane = &*self.lane;
        if priority == Priority::Chain {
            lane.chain_waiting.0.fetch_add(1, Ordering::Relaxed);
            self.queues[priority as usize].push(task);
            lane.start(lane.sleep.published_urgent());
        } else {
            self.queues[priority as usize].push(task);
            lane.start(lane.sleep.published());
        }
    }

    /// Works on tasks until `over` holds. A worker that waits for chain work takes nothing else meanwhile, because a long
    /// bulk task would hold up the chain. That cannot block: what it waits for is running, or is itself chain work.
    pub(crate) fn work_until(&self, priority: Priority, over: impl Fn() -> bool) {
        let accepts = if priority == Priority::Chain { Accepts::Urgent } else { Accepts::Everything };
        while !over() {
            // First its own newest task. Mostly that is the one it waits for.
            if let Some(task) = self.pop(priority) {
                self.run(priority, task);
            } else {
                self.lane.sleep.search(accepts);
                match self.search(accepts, &over) {
                    Some((priority, task)) => self.run(priority, task),
                    None => return,
                }
            }
        }
    }

    /// The life of all workers but the first. Whoever started the worker has counted it as searching.
    pub(crate) fn work_until_the_end(&self) {
        let over = || self.lane.over.load(Ordering::Acquire);
        while let Some((priority, task)) = self.search(Accepts::Everything, &over) {
            self.run(priority, task);
            while let Some((priority, task)) = self.next(Accepts::Everything) {
                self.run(priority, task);
            }
            self.lane.sleep.search(Accepts::Everything);
        }
    }

    /// Looks for a task, and sleeps when there is none, until `over` holds.
    fn search(&self, accepts: Accepts, over: &impl Fn() -> bool) -> Option<(Priority, Task<Worker>)> {
        let sleep = &self.lane.sleep;
        let found = 'search: loop {
            for look in 0..LOOKS {
                if over() {
                    break 'search None;
                }
                let found = self.next(accepts);
                if found.is_some() {
                    break 'search found;
                }
                (0..1 << look).for_each(|_| spin_loop());
            }
            self.slept.update(|slept| slept + 1);
            sleep.sleep(self.index, accepts, || over() || self.lane.has_work(accepts));
        };
        let urgent_left = accepts == Accepts::Urgent && self.lane.chain_waiting.0.load(Ordering::Relaxed) != 0;
        self.lane.start(if found.is_none() && urgent_left {
            // Somebody may have woken this worker, and nobody else, for a chain task. What it waited for came first.
            sleep.published_urgent()
        } else {
            sleep.searched(accepts)
        });
        found
    }

    /// The best task that this worker can get right now.
    #[inline]
    fn next(&self, accepts: Accepts) -> Option<(Priority, Task<Worker>)> {
        let chain = self.lane.chain_waiting.0.load(Ordering::Relaxed) != 0;
        let first = if chain { 0 } else { 1 };
        let end = if accepts == Accepts::Urgent { 1 } else { PRIORITIES.len() };
        PRIORITIES.get(first..end)?.iter().find_map(|&priority| {
            let task = self.pop(priority).or_else(|| self.steal(priority))?;
            Some((priority, task))
        })
    }

    #[inline]
    fn pop(&self, priority: Priority) -> Option<Task<Worker>> {
        let task = self.queues[priority as usize].pop()?;
        self.taken(priority);
        Some(task)
    }

    fn steal(&self, priority: Priority) -> Option<Task<Worker>> {
        for &victim in &self.victims {
            let thief = &self.lane.thieves[victim][priority as usize];
            loop {
                match thief.steal() {
                    Steal::Empty => break,
                    Steal::Retry => spin_loop(),
                    Steal::Taken(task) => {
                        self.taken(priority);
                        self.stolen.update(|stolen| stolen + 1);
                        return Some(task);
                    }
                }
            }
        }
        None
    }

    #[inline]
    fn taken(&self, priority: Priority) {
        if priority == Priority::Chain {
            self.lane.chain_waiting.0.fetch_sub(1, Ordering::Relaxed);
        }
    }

    /// Runs a task, or gives it back if the session was cancelled. Then wakes the worker that waits for it.
    #[inline]
    fn run(&self, priority: Priority, task: Task<Worker>) {
        let waiting = if self.is_cancelled() {
            task.give_back()
        } else {
            self.tasks.update(|tasks| tasks + 1);
            let before = self.priority.replace(priority);
            let waiting = task.run(self);
            self.priority.set(before);
            waiting
        };
        if let Some(maker) = waiting.filter(|&maker| maker != self.index) {
            self.lane.sleep.wake(maker);
        }
    }
}

/// Runs both closures and returns both results. The second may run on another worker at the same time.
///
/// If one of them panics, `join` panics with the same payload as soon as the other one is over.
pub fn join<A: Send, B: Send>(
    w: &Worker,
    a: impl FnOnce(&Worker) -> A + Send,
    b: impl FnOnce(&Worker) -> B + Send,
) -> (A, B) {
    let priority = w.priority();
    let (first, second) = lend(w.index, b, |task, latch| {
        w.push(priority, task);
        // A panic must not leave this closure while the task waits in the queue: only this worker is sure to run it.
        let first = catch_unwind(AssertUnwindSafe(|| a(w)));
        w.work_until(priority, || latch.is_set());
        first
    });
    match (first, second) {
        (Ok(first), Outcome::Finished(second)) => (first, second),
        (Err(payload), _) | (Ok(_), Outcome::Panicked(payload)) => resume_unwind(payload),
        // Only a cancelled session gives work back.
        (Ok(_), Outcome::GivenBack(_)) => resume_unwind(Box::new(Cancelled)),
    }
}

/// Starts tasks that may borrow what outlives the call of [`scope()`].
pub struct Scope<'scope, 'env: 'scope> {
    tasks: &'scope frc_unsafe_sync::Scope<'scope, 'env, Worker>,
    priority: Priority,
    /// The address of the lane whose worker waits for the tasks.
    lane: usize,
}

impl Clone for Scope<'_, '_> {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Scope<'_, '_> {}

impl<'scope> Scope<'scope, '_> {
    /// Starts a task. `w` is the worker that calls this.
    ///
    /// # Panics
    ///
    /// If `w` belongs to another session than the scope. Nobody would wake the worker that waits for the task.
    pub fn spawn(self, w: &Worker, work: impl FnOnce(&Worker) + Send + 'scope) {
        assert!(self.lane == address(&w.lane), "a scope is used by a worker of another session");
        w.push(self.priority, self.tasks.task(work));
    }

    /// Whether all tasks started so far are over.
    pub(crate) fn is_over(self) -> bool {
        self.tasks.is_over()
    }
}

fn address(lane: &Arc<Lane>) -> usize {
    Arc::as_ptr(lane).addr()
}

/// Runs `body`, which may start tasks of one priority, and returns when they are all over.
///
/// If `body` or a task panics, `scope` panics with the first payload when everything else is over.
pub fn scope<'env, T>(w: &Worker, priority: Priority, body: impl for<'scope> FnOnce(Scope<'scope, 'env>) -> T) -> T {
    let (value, panic): (Result<T, Payload>, _) = frc_unsafe_sync::scope(w.index, |tasks| {
        let scope = Scope { tasks, priority, lane: address(&w.lane) };
        let value = catch_unwind(AssertUnwindSafe(|| body(scope)));
        w.work_until(priority, || tasks.is_over());
        value
    });
    if let Some(payload) = panic {
        resume_unwind(payload);
    }
    match value {
        Ok(value) => {
            // Tasks of a cancelled session were dropped, so the scope must not look complete.
            w.checkpoint();
            value
        }
        Err(payload) => resume_unwind(payload),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thieves_start_nearby_and_visit_everybody_once() {
        let cores: Vec<Core> = [0, 0, 1, 1, 0].map(|domain| Core { cpu: None, domain }).into();
        assert_eq!(victims(&cores, 0), [1, 4, 2, 3]);
        assert_eq!(victims(&cores, 3), [2, 4, 0, 1]);
        assert!(victims(&cores[..1], 0).is_empty());
    }

    #[test]
    fn chain_work_goes_first_wherever_it_waits() {
        use Priority::{Bulk, Chain, Idle};
        let (events, _inbox) = std::sync::mpsc::channel();
        let team = team(&[Core { cpu: None, domain: 0 }; 2], events);
        let (w, other) = (&team[0], &team[1]);
        frc_unsafe_sync::scope(0, |tasks| {
            let push = |to: &Worker, priority| to.push(priority, tasks.task(|_: &Worker| ()));
            let next = |accepts| {
                let (priority, task) = w.next(accepts)?;
                task.give_back();
                Some(priority)
            };
            for priority in [Idle, Bulk] {
                push(w, priority);
                push(other, priority);
            }
            push(other, Chain);
            let order: Vec<_> = std::iter::from_fn(|| next(Accepts::Everything)).collect();
            assert_eq!(order, [Chain, Bulk, Bulk, Idle, Idle]);

            push(w, Bulk);
            assert_eq!(next(Accepts::Urgent), None);
            push(other, Chain);
            assert_eq!(next(Accepts::Urgent), Some(Chain));
            assert_eq!(next(Accepts::Everything), Some(Bulk));
        });
    }
}
