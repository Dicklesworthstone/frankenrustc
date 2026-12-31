//! `async` functions, and a loop that runs them in turn.
#![no_std]
#![no_main]

mod support;

use core::cell::Cell;
use core::pin::{Pin, pin};
use core::task::{Context, Poll, Waker};

use support::say;

/// Is ready when it is asked for the second time.
struct Later(bool);

impl Future for Later {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<()> {
        context.waker().wake_by_ref();
        if core::mem::replace(&mut self.0, true) { Poll::Ready(()) } else { Poll::Pending }
    }
}

struct Noisy(&'static str);

impl Drop for Noisy {
    fn drop(&mut self) {
        say!("drop {}", self.0);
    }
}

async fn count(name: &'static str, to: u32, total: &Cell<u32>) -> Result<u32, &'static str> {
    let _noisy = Noisy(name);
    for n in 1..=to {
        total.set(total.get() + n);
        say!("{name} {n} of {to}, {}", total.get());
        if total.get() > 14 {
            return Err(name);
        }
        Later(false).await;
    }
    Ok(to)
}

async fn both(total: &Cell<u32>) -> Result<u32, &'static str> {
    let first = count("one after", 2, total).await?;
    let second = async { count("another", first + 1, total).await.map(|n| n * 100) }.await?;
    Ok(first + second)
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let total = Cell::new(0);
    let mut tasks: [(Pin<&mut dyn Future<Output = Result<u32, &'static str>>>, bool); 3] =
        [(pin!(both(&total)), false), (pin!(count("alone", 3, &total)), false), (pin!(async { Ok(5) }), false)];
    let mut context = Context::from_waker(Waker::noop());
    for round in 0.. {
        if tasks.iter().all(|(_, over)| *over) {
            say!("{round} rounds");
            break;
        }
        for (n, (task, over)) in tasks.iter_mut().enumerate().filter(|(_, (_, over))| !over) {
            if let Poll::Ready(result) = task.as_mut().poll(&mut context) {
                say!("task {n}: {result:?}");
                *over = true;
            }
        }
    }
    let unfinished = pin!(count("never finished", 9, &Cell::new(0))).as_mut().poll(&mut context).is_pending();
    say!("{unfinished}");
    0
}
