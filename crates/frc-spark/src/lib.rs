//! Spark's compute lane (plan §6): compile tasks on every core.
//!
//! [`session`] borrows threads from asupersync, by one call of `Cx::scoped_cpu`, and runs a closure on the first of them.
//! That closure gets a [`Worker`], and with it can
//!
//! - run two things, possibly in parallel: [`join`];
//! - run one function on many items, with the results in the order of the items: [`par_map`];
//! - work through a set that grows while it is worked on: [`OpenSet`];
//! - start tasks of a given [`Priority`]: [`scope`].
//!
//! All of them may borrow from their caller, and none returns before its tasks are over. Which worker runs a task, and
//! when, never shows in a result.
//!
//! **Cancellation** comes from the `Cx`. The lane looks at it once per millisecond, so running out of a budget cancels
//! too. From then on no task starts, and running ones end at their next [`Worker::checkpoint`]. The primitives have
//! checkpoints of their own between tasks. A checkpoint ends its task by unwinding with [`Cancelled`] as the payload, so
//! everything borrowed or owned is released on the way.

mod lane;
mod map;
mod open_set;
mod session;
mod topology;

pub use lane::{Cancelled, Priority, Scope, Worker, join, scope};
pub use map::par_map;
pub use open_set::{Found, OpenSet, Producer};
pub use session::{Config, Report, SessionError, WorkerReport, session};
pub use topology::{Core, Placement, Topology, parse_cpu_list};

/// How much work is worth handing to another core, in nanoseconds of estimated cost. Handing it over costs a few hundred.
const GRAIN: u64 = 25_000;
