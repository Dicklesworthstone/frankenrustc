//! Threads that wait for each other in every way that `std` has, their variables, and their ends.
//!
//! Nothing that this prints depends on who is faster.

use std::cell::{Cell, RefCell};
use std::os::unix::thread::JoinHandleExt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize, Ordering, fence};
use std::sync::mpsc::{RecvTimeoutError, TryRecvError, TrySendError};
use std::sync::{Arc, Barrier, Condvar, LazyLock, Mutex, Once, OnceLock, RwLock, TryLockError, mpsc};
use std::thread::{self, Builder};
use std::time::{Duration, Instant};

const SOON: Duration = Duration::from_millis(20);

/// Prints when it is dropped.
struct Loud(&'static str);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {} in {:?}", self.0, thread::current().name());
    }
}

thread_local! {
    static NUMBER: Cell<u32> = const { Cell::new(7) };
    static LIST: RefCell<Vec<u32>> = RefCell::new(vec![NUMBER.get()]);
    static FIRST: Loud = const { Loud("the first variable") };
    /// Its destructor uses a variable that it makes only then.
    static SECOND: Second = const { Second };
    static LATE: Loud = const { Loud("a late variable") };
}

struct Second;

impl Drop for Second {
    fn drop(&mut self) {
        println!("drop the second variable, list {:?}", LIST.try_with(|list| list.borrow().len()));
        LATE.with(|late| println!("made {}", late.0));
    }
}

fn joins() {
    let numbers: Vec<_> = (0..5).map(|n| thread::spawn(move || n * n)).collect();
    println!("{:?}", numbers.into_iter().map(|thread| thread.join().unwrap()).collect::<Vec<_>>());

    let nested = thread::spawn(|| thread::spawn(|| thread::spawn(|| "deep").join().unwrap()).join().unwrap());
    println!("{}", nested.join().unwrap());
    // How many there are is another matter for each machine.
    println!("{}", thread::available_parallelism().is_ok());

    let named = Builder::new().name("a name that is longer than Linux likes".into()).stack_size(1 << 20);
    let name = named.spawn(|| thread::current().name().map(str::to_owned)).unwrap().join().unwrap();
    println!("{name:?} {:?}", thread::current().name());
    println!("{:?}", thread::spawn(|| thread::current().name().map(str::to_owned)).join().unwrap());

    let one = thread::spawn(|| thread::current().id()).join().unwrap();
    println!("{} {}", one == thread::current().id(), thread::current().id() == thread::current().id());

    let mut parts = [1, 2, 3, 4, 5, 6, 7];
    let sum = thread::scope(|scope| {
        let halves = parts.chunks_mut(3).map(|part| {
            scope.spawn(move || {
                part.iter_mut().for_each(|n| *n *= 10);
                part.iter().sum::<i32>()
            })
        });
        halves.collect::<Vec<_>>().into_iter().map(|half| half.join().unwrap()).collect::<Vec<_>>()
    });
    println!("{parts:?} {sum:?}");
}

fn variables() {
    NUMBER.set(8);
    let other = thread::Builder::new().name("variables".into()).spawn(|| {
        println!("{} {:?}", NUMBER.get(), LIST.with_borrow(|list| list.clone()));
        NUMBER.set(9);
        LIST.with_borrow_mut(|list| list.push(NUMBER.get()));
        FIRST.with(|first| println!("made {}", first.0));
        SECOND.with(|_| println!("made the second variable"));
        println!("{:?}", LIST.with_borrow(|list| list.clone()));
    });
    other.unwrap().join().unwrap();
    println!("{} {:?}", NUMBER.get(), LIST.with_borrow(|list| list.clone()));
}

fn panics() {
    let shared = Arc::new(Mutex::new(vec![1]));
    let inner = shared.clone();
    let thread = Builder::new().name("panics".into()).spawn(move || {
        let _loud = Loud("what a panic drops");
        let mut list = inner.lock().unwrap();
        list.push(2);
        if list.len() == 2 {
            panic!("with {} numbers", list.len()); // ubs:ignore - the test wants to see this panic
        }
    });
    let error = thread.unwrap().join().unwrap_err();
    println!("{:?} {}", error.downcast_ref::<String>(), shared.is_poisoned());
    println!("{:?}", shared.lock().map_err(|poison| poison.into_inner().clone()).map(|_| ()));
    shared.clear_poison();
    println!("{:?} {}", shared.try_lock().map(|list| list.len()).ok(), thread::panicking());

    let caught = catch_unwind(AssertUnwindSafe(|| {
        thread::scope(|scope| {
            scope.spawn(|| panic!("in a scope")); // ubs:ignore - the test wants to see this panic
            scope.spawn(|| println!("the other one"));
        })
    }));
    println!("{:?}", caught.unwrap_err().downcast_ref::<&str>());
}

fn locks() {
    let (count, ready) = (Mutex::new(0), Condvar::new());
    let (read, all) = (RwLock::new(String::new()), Barrier::new(4));
    let leaders = AtomicU32::new(0);
    thread::scope(|scope| {
        for n in 0..4 {
            let (count, ready, read, all, leaders) = (&count, &ready, &read, &all, &leaders);
            scope.spawn(move || {
                for _ in 0..50 {
                    *count.lock().unwrap() += 1;
                }
                read.write().unwrap().push('x');
                if all.wait().is_leader() {
                    leaders.fetch_add(1, Ordering::Relaxed);
                }
                // All of them have written before anybody comes here.
                assert_eq!(read.read().unwrap().len(), 4);
                // One after the other, from the last to the first.
                let mut turn = count.lock().unwrap();
                while *turn != 200 + 3 - n {
                    turn = ready.wait(turn).unwrap();
                }
                println!("thread {n}");
                *turn += 1;
                ready.notify_all();
            });
        }
    });
    println!("{} {} {}", count.lock().unwrap(), read.read().unwrap(), leaders.load(Ordering::Relaxed));

    let held = count.lock().unwrap();
    println!(
        "{}",
        thread::scope(|s| s.spawn(|| matches!(count.try_lock(), Err(TryLockError::WouldBlock))).join().unwrap())
    );
    let (held, timeout) = ready.wait_timeout(held, SOON).unwrap();
    println!("{} {}", *held, timeout.timed_out());
    drop(held);
    let (value, timeout) = thread::scope(|scope| {
        scope.spawn(|| {
            *count.lock().unwrap() = 5;
            ready.notify_one();
        });
        let wait = ready.wait_timeout_while(count.lock().unwrap(), Duration::from_secs(100), |count| *count != 5);
        wait.map(|(value, timeout)| (*value, timeout.timed_out())).unwrap()
    });
    println!("{value} {timeout}");
    let readers = [read.read().unwrap(), read.read().unwrap()];
    println!("{} {}", readers.len(), read.try_write().is_err());
}

static ONCE: Once = Once::new();
static LAZY: LazyLock<u32> = LazyLock::new(|| {
    println!("computed once");
    thread::sleep(SOON);
    42
});

fn once() {
    let cell = OnceLock::new();
    let calls = AtomicUsize::new(0);
    let all = thread::scope(|scope| {
        let threads: Vec<_> = (0..3)
            .map(|_| {
                scope.spawn(|| {
                    ONCE.call_once(|| println!("called once"));
                    let value = *cell.get_or_init(|| {
                        thread::yield_now();
                        calls.fetch_add(1, Ordering::Relaxed)
                    });
                    value + *LAZY as usize
                })
            })
            .collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect::<Vec<_>>()
    });
    println!("{all:?} {calls:?} {}", ONCE.is_completed());
}

fn channels() {
    let (to, from) = mpsc::channel();
    for n in 0..3 {
        let to = to.clone();
        thread::spawn(move || (0..40).for_each(|m| to.send(n * 100 + m).unwrap()));
    }
    drop(to);
    let mut got: Vec<u32> = from.iter().collect();
    got.sort_unstable();
    println!("{} {:?} {:?}", got.len(), got.iter().sum::<u32>(), from.try_recv() == Err(TryRecvError::Disconnected));

    // Nobody can send a second one before the first is taken.
    let (to, from) = mpsc::sync_channel(1);
    let (tried, was_tried) = mpsc::channel();
    let sender = thread::spawn(move || {
        to.send(1).unwrap();
        println!("{:?}", matches!(to.try_send(2), Err(TrySendError::Full(2))));
        tried.send(()).unwrap();
        to.send(3).unwrap();
        // Nobody takes this one, if it still finds a receiver. So there is no room for the next, which waits until the
        // receiver is gone.
        let _ = to.send(4);
        to.send(5).is_err()
    });
    was_tried.recv().unwrap();
    // By then the sender most likely waits, but the output is the same if it does not.
    thread::sleep(SOON * 10);
    println!("{:?} {:?}", from.recv(), from.recv_timeout(Duration::from_secs(100)));
    drop(from);
    println!("{}", sender.join().unwrap());

    let (to, from) = mpsc::sync_channel::<Loud>(0);
    println!("{}", matches!(from.recv_timeout(SOON), Err(RecvTimeoutError::Timeout)));
    let sender = thread::spawn(move || to.send(Loud("what was sent")).is_ok());
    println!("got {}", from.recv().unwrap().0);
    println!("{}", sender.join().unwrap());
}

fn time() {
    let begin = Instant::now();
    thread::sleep(SOON);
    thread::park_timeout(SOON);
    println!("{}", begin.elapsed() >= SOON);
    // One thread alone, which only looks at the clock.
    let begin = Instant::now();
    while begin.elapsed() < Duration::from_millis(1) {}

    let main = thread::current();
    let done = Arc::new(AtomicBool::new(false));
    let other = done.clone();
    let sleeper = thread::spawn(move || {
        thread::sleep(SOON);
        other.store(true, Ordering::Release);
        main.unpark();
    });
    while !done.load(Ordering::Acquire) {
        thread::park();
    }
    sleeper.join().unwrap();

    // Without a word to anybody that this waits.
    static READY: AtomicBool = AtomicBool::new(false);
    static VALUE: AtomicU32 = AtomicU32::new(0);
    let writer = thread::spawn(|| {
        VALUE.store(99, Ordering::Relaxed);
        fence(Ordering::Release);
        READY.store(true, Ordering::Relaxed);
    });
    while !READY.load(Ordering::Relaxed) {}
    fence(Ordering::Acquire);
    println!("{}", VALUE.load(Ordering::Relaxed));
    writer.join().unwrap();

    // The one that sleeps longer comes later.
    let order = Mutex::new(Vec::new());
    thread::scope(|scope| {
        for n in [3, 1, 2] {
            let order = &order;
            scope.spawn(move || {
                thread::sleep(SOON * 10 * n);
                order.lock().unwrap().push(n);
            });
        }
    });
    println!("{:?}", order.into_inner().unwrap());
}

/// What the C library has for threads, and what `std` does not use or does not show.
mod c {
    unsafe extern "C" {
        pub safe fn pthread_self() -> usize;
        pub fn pthread_join(thread: usize, result: *mut *mut u8) -> i32;
        pub fn pthread_key_create(key: *mut u32, destructor: Option<unsafe extern "C" fn(*mut u8)>) -> i32;
        pub fn pthread_setspecific(key: u32, value: *const u8) -> i32;
        pub safe fn pthread_getspecific(key: u32) -> *mut u8;
        pub safe fn __errno_location() -> *mut i32;
        pub fn syscall(number: i64, ...) -> i64;
    }
}

static KEYS: [AtomicU32; 2] = [const { AtomicU32::new(0) }; 2];
static CALLS: [AtomicU32; 2] = [const { AtomicU32::new(0) }; 2];

/// The value is gone by now, and this sets it again.
unsafe extern "C" fn again(value: *mut u8) {
    let key = KEYS[0].load(Ordering::Relaxed);
    if c::pthread_getspecific(key).is_null() {
        CALLS[0].fetch_add(1, Ordering::Relaxed);
    }
    // SAFETY: the key exists, and the value is never used as an address here.
    unsafe { c::pthread_setspecific(key, value) };
}

unsafe extern "C" fn once_only(value: *mut u8) {
    // SAFETY: the only value that this key gets is the address of a static.
    CALLS[1].fetch_add(unsafe { *value }.into(), Ordering::Relaxed);
}

fn without_std() {
    static FIVE: u8 = 5;
    // SAFETY: every address is that of a static or of a variable that lives long enough, or was asked for just before.
    unsafe {
        // Somebody has changed the word before this thread could wait for that, so it must not begin to.
        let word = AtomicU32::new(0);
        let (futex, private_wait, expected) = (202, 128, 1);
        let result = c::syscall(futex, word.as_ptr(), private_wait, expected, std::ptr::null::<u8>());
        println!("{result} {}", *c::__errno_location());
        for (key, destructor) in KEYS.iter().zip([again as unsafe extern "C" fn(*mut u8), once_only]) {
            println!("{}", c::pthread_key_create(key.as_ptr(), Some(destructor)));
        }
        let keys = KEYS.each_ref().map(|key| key.load(Ordering::Relaxed));
        // The end of the program calls no destructors of keys, so this one says nothing.
        c::pthread_setspecific(keys[1], &FIVE);
        *c::__errno_location() = 5;
        let main = c::pthread_self();
        let other = thread::spawn(move || {
            println!("{} {}", c::pthread_getspecific(keys[1]).is_null(), c::pthread_self() == main);
            keys.map(|key| c::pthread_setspecific(key, &FIVE));
            println!("{}", *c::pthread_getspecific(keys[0]));
            *c::__errno_location() = 6;
        });
        other.join().unwrap();
        println!("{} {CALLS:?} {}", *c::__errno_location(), *c::pthread_getspecific(keys[1]));
        println!("{}", c::pthread_join(main, std::ptr::null_mut()));
        println!("{}", c::pthread_setspecific(1000, &FIVE));
    }
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        None => {
            joins();
            variables();
            panics();
            locks();
            once();
            channels();
            time();
            without_std();
            FIRST.with(|first| println!("made {} in the main thread", first.0));
            // Nobody waits for it, and the program ends all the same.
            thread::spawn(|| thread::park_timeout(Duration::from_secs(1000)));
        }
        Some("exit") => {
            let _main = Loud("never");
            FIRST.with(|_| ());
            let thread = Builder::new().name("exits".into()).spawn(|| {
                FIRST.with(|_| ());
                let _loud = Loud("never");
                std::process::exit(3)
            });
            thread.unwrap().join().unwrap();
        }
        Some("abort") => {
            extern "C" fn closed() {
                panic!("in a thread"); // ubs:ignore - the test wants to see this panic
            }
            Builder::new().name("aborts".into()).spawn(|| closed()).unwrap().join().unwrap();
        }
        // A destructor of a thread-local variable must not panic.
        Some("destructor") => {
            struct Panics;
            impl Drop for Panics {
                fn drop(&mut self) {
                    panic!("in a destructor"); // ubs:ignore - the test wants to see this panic
                }
            }
            thread_local!(static PANICS: Panics = const { Panics });
            Builder::new().name("destructor".into()).spawn(|| PANICS.with(|_| ())).unwrap().join().unwrap();
        }
        // These are wrong, and only the interpreter runs them.
        Some("gone") => {
            static PLACE: AtomicPtr<u32> = AtomicPtr::new(std::ptr::null_mut());
            let show = || NUMBER.with(|number| PLACE.store(number.as_ptr(), Ordering::Relaxed));
            thread::spawn(show).join().unwrap();
            println!("{}", unsafe { *PLACE.load(Ordering::Relaxed) });
        }
        Some("twice") => {
            let thread = thread::spawn(|| ());
            println!("{}", unsafe { c::pthread_join(thread.as_pthread_t() as usize, std::ptr::null_mut()) });
            thread.join().unwrap();
        }
        Some("stuck") => {
            let lock = Mutex::new(());
            let _first = lock.lock().unwrap();
            let _second = lock.lock();
        }
        Some(other) => panic!("unknown: {other}"), // ubs:ignore - the test asks for something else
    }
}
