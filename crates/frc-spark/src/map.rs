//! `par_map`: one function on many items.

use crate::{GRAIN, Worker, join};
use frc_unsafe_sync::{Filled, Gap, fill};

/// An item of this estimated cost is a task of its own. To hand it over costs less than one percent of that.
const LONG: u64 = 4 * GRAIN;

/// Runs `f` on every item and returns the results in the order of the items.
///
/// `cost` estimates the time for one item in nanoseconds. A wrong estimate costs time and changes nothing else.
///
/// Work is split when somebody can use the other half, and not before. A worker goes through its items one by one. After
/// each grain it looks at its own queue. If the queue is empty, thieves have taken everything, so it gives away half of
/// what is left (Tzannes et al., "Lazy Binary-Splitting", PPoPP 2010).
///
/// While a worker is busy with an item it looks at nothing. So it gives away what comes after a [long](LONG) one before it
/// starts with that. If the items are of very different sizes, the largest should come first.
pub fn par_map<T: Sync, R: Send>(
    w: &Worker,
    items: &[T],
    cost: impl Fn(&T) -> u32 + Sync,
    f: impl Fn(&Worker, &T) -> R + Sync,
) -> Vec<R> {
    fill(items.len(), |gap| part(w, items, gap, &cost, &f))
}

fn part<'v, T, R, Cost, F>(w: &Worker, items: &[T], gap: Gap<'v, R>, cost: &Cost, f: &F) -> Filled<'v, R>
where
    T: Sync,
    R: Send,
    Cost: Fn(&T) -> u32 + Sync,
    F: Fn(&Worker, &T) -> R + Sync,
{
    w.checkpoint();
    // One item in the middle speaks for all, so that a long list spreads at once.
    if items.len() > 1 && w.is_hungry() {
        let estimate = u64::from(cost(&items[items.len() / 2])) * items.len() as u64;
        if estimate > 2 * GRAIN {
            return halves(w, items, gap, cost, f);
        }
    }
    let mut results = gap.writer();
    let mut spent = 0;
    for (index, item) in items.iter().enumerate() {
        let expected = u64::from(cost(item)).max(1);
        if expected >= LONG && index + 1 < items.len() {
            let (done, gap) = results.finish();
            return done.join(halves(w, &items[index..], gap, cost, f));
        }
        results.push(f(w, item));
        spent += expected;
        if spent >= GRAIN {
            spent = 0;
            w.checkpoint();
            let rest = &items[index + 1..];
            if rest.len() > 1 && w.is_hungry() {
                let (done, gap) = results.finish();
                return done.join(halves(w, rest, gap, cost, f));
            }
        }
    }
    results.finish().0
}

fn halves<'v, T, R, Cost, F>(w: &Worker, items: &[T], gap: Gap<'v, R>, cost: &Cost, f: &F) -> Filled<'v, R>
where
    T: Sync,
    R: Send,
    Cost: Fn(&T) -> u32 + Sync,
    F: Fn(&Worker, &T) -> R + Sync,
{
    let (left, right) = items.split_at(items.len() / 2);
    let (left_gap, right_gap) = gap.split_at(left.len());
    let (left, right) = join(w, |w| part(w, left, left_gap, cost, f), |w| part(w, right, right_gap, cost, f));
    left.join(right)
}
