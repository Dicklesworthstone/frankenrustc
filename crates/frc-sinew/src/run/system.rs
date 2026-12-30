//! What the C library and Linux do for a program that runs in the interpreter: memory, output, unwinding, threads, and the
//! little that `std` asks for when a program begins and ends.

use crate::interpret::memory::{Address, Kind, Memory, Piece};
use crate::interpret::{End, Outcome, Result, Stop, Work};
use crate::types::Type;

/// The size of a `sigaction` on x86-64. It begins with the function that handles the signal, or 0 or 1.
const ACTION: u64 = 152;
/// The size of a `pthread_attr_t` on x86-64.
const ATTRIBUTES: u64 = 56;

const SECOND: u64 = 1_000_000_000;
/// How many nanoseconds go by with each turn of a thread, and each time that somebody asks what time it is.
const PASSES: u64 = 10_000;
/// A point in time that never comes.
const NEVER: u64 = u64::MAX;

/// How many processors a program finds, so that it uses threads.
const PROCESSORS: u64 = 4;

/// Errors of Linux.
const NO_ENTRY: i32 = 2;
const TRY_AGAIN: i32 = 11;
const INVALID: i32 = 22;
const TOO_SMALL: i32 = 34;
const DEADLOCK: i32 = 35;
const TIMED_OUT: i32 = 110;

/// A function of the system. A name that is not in the table stops a program that calls it.
pub type Native = fn(&mut System, &[Piece], &mut Memory) -> Result<Outcome>;

/// What each thread has for itself.
#[derive(Default)]
struct Thread {
    errno: Option<Address>,
    /// What is to be called when it ends, the last one first, each with its argument.
    destructors: Vec<(Address, Piece)>,
    /// What it has set for each key, if that is not null.
    values: Vec<Option<Piece>>,
    /// At its end: how often it has gone over all keys, counting from 1, and which one comes next.
    round: u32,
    key: usize,
    /// When the call that it waits in ends by itself.
    until: Option<u64>,
    is_over: bool,
    /// Whether somebody has joined or detached it. Its number means nothing after that.
    is_taken: bool,
}

#[derive(Default)]
pub struct System {
    /// What the program wrote to its standard output and to its standard error.
    pub written: [Vec<u8>; 2],
    /// Where the program was started.
    pub folder: String,
    /// Which thread has its turn.
    pub present: u32,
    /// All that there ever were. For the program, the first one has the number 1.
    threads: Vec<Thread>,
    /// The keys that programs have made, with the destructors of their values. One that was deleted has none.
    keys: Vec<Option<Address>>,
    /// Which threads wait for which address, those that came first at the beginning.
    waiting: Vec<(u64, u32)>,
    /// In nanoseconds.
    time: u64,
    /// Where it is written down what each signal does, as far as somebody asked.
    signals: Vec<(u64, Address)>,
    /// How many numbers were given out that should be random.
    drawn: u64,
}

pub fn find(name: &str) -> Option<Native> {
    TABLE.iter().chain(FLOATS).find(|(known, _)| *known == name).map(|(_, native)| *native)
}

/// A part of the symbol of `core::arch::x86_64::__cpuid_count`, which asks the processor what it can do.
pub const CPUID: &str = "4core9core_arch3x865cpuid13___cpuid_count";

/// The interpreter is a processor that has only what each one for x86-64 has, so it answers every question with zeros. The
/// caller hands over where the four numbers go.
pub fn processor(system: &mut System, args: &[Piece], memory: &mut Memory) -> Result<Outcome> {
    memory.fill(address(args, 0)?, 16, 0)?;
    nothing(system, args, memory)
}

/// Does nothing, and returns nothing.
pub fn nothing(_: &mut System, _: &[Piece], _: &mut Memory) -> Result<Outcome> {
    Ok(Outcome::Ends(End::Returned(Vec::new())))
}

fn piece(args: &[Piece], n: usize) -> Result<&Piece> {
    args.get(n).ok_or(Stop::Undefined("a call of a function of the system with too few arguments"))
}

fn number(args: &[Piece], n: usize) -> Result<u64> {
    Ok(piece(args, n)?.datum(8).ok_or(Stop::NoValue)?.bits as u64)
}

fn address(args: &[Piece], n: usize) -> Result<Address> {
    Ok(piece(args, n)?.datum(8).ok_or(Stop::NoValue)?.address())
}

fn gives(piece: impl Into<Piece>) -> Result<Outcome> {
    Ok(Outcome::Ends(End::Returned(vec![piece.into()])))
}

fn int(number: i32) -> Result<Outcome> {
    gives(Piece::number(u128::from(number as u32)))
}

fn long(number: u64) -> Result<Outcome> {
    gives(Piece::number(number.into()))
}

fn heap(memory: &mut Memory, size: u64, align: u64) -> Result<Address> {
    Ok(memory.allocate(size, align.max(16), Kind::Heap)?)
}

fn order(order: std::cmp::Ordering) -> Result<Outcome> {
    int(order as i32)
}

/// The first or last byte with this value.
fn search(args: &[Piece], memory: &Memory, mut offsets: impl Iterator<Item = u64>) -> Result<Outcome> {
    let (at, byte) = (address(args, 0)?, number(args, 1)? as u8);
    let found = offsets.find_map(|offset| {
        let here = Address { number: at.number.wrapping_add(offset), ..at };
        match memory.read(here, 1) {
            Ok(datum) if datum.bits == u128::from(byte) => Some(Ok(here)),
            Ok(_) => None,
            Err(error) => Some(Err(error)),
        }
    });
    gives(found.transpose()?.unwrap_or(Address::NULL))
}

fn bytes(memory: &Memory, at: Address, size: u64) -> Result<Vec<u8>> {
    let byte = |n| Ok(memory.read(Address { number: at.number.wrapping_add(n), ..at }, 1)?.bits as u8);
    (0..size).map(byte).collect()
}

/// How many bytes a text has before its zero.
fn length(memory: &Memory, at: Address) -> Result<u64> {
    let mut size = 0;
    while memory.read(memory.offset(at, size, true)?, 1)?.bits != 0 {
        size += 1;
    }
    Ok(size as u64)
}

/// Reads a `timespec`.
fn time(memory: &Memory, at: Address) -> Result<u64> {
    let seconds = memory.read(at, 8)?.bits as u64;
    let rest = memory.read(memory.offset(at, 8, true)?, 8)?.bits as u64;
    Ok(seconds.saturating_mul(SECOND).saturating_add(rest))
}

fn single(args: &[Piece], of: impl Fn(f32) -> f32) -> Result<Outcome> {
    int(of(f32::from_bits(number(args, 0)? as u32)).to_bits() as i32)
}

fn double(args: &[Piece], of: impl Fn(f64) -> f64) -> Result<Outcome> {
    long(of(f64::from_bits(number(args, 0)?)).to_bits())
}

impl System {
    pub fn new() -> System {
        // Programs may look at times before their begin.
        System { threads: vec![Thread::default()], time: 1_000 * SECOND, ..System::default() }
    }

    fn thread(&mut self) -> &mut Thread {
        &mut self.threads[self.present as usize]
    }

    /// The thread that a program means with a number.
    fn known(&mut self, number: u64) -> Result<&mut Thread> {
        let index = usize::try_from(number.wrapping_sub(1)).ok();
        let thread = index.and_then(|index| self.threads.get_mut(index)).filter(|thread| !thread.is_taken);
        thread.ok_or(Stop::Undefined("the number of a thread that never was, or that was joined or detached before"))
    }

    pub fn turn(&mut self, thread: u32) {
        self.present = thread;
        self.time += PASSES;
    }

    /// Takes the next destructor of the present thread's variables, with its argument.
    pub fn destructor(&mut self) -> Option<(Address, Piece)> {
        self.thread().destructors.pop()
    }

    /// Takes what a thread still has to call at its end: the destructors of its variables, and after them those of its
    /// keys. These may set values again, but like in the C library that goes on for four rounds only.
    pub fn last_call(&mut self) -> Option<(Address, Piece)> {
        if self.thread().round == 0 {
            if let Some(destructor) = self.destructor() {
                return Some(destructor);
            }
            self.thread().round = 1;
        }
        let System { keys, threads, present, .. } = self;
        let thread = &mut threads[*present as usize];
        while thread.round <= 4 {
            while let Some(destructor) = keys.get(thread.key) {
                let value = thread.values.get_mut(thread.key).and_then(Option::take);
                thread.key += 1;
                if let (Some(function), Some(value)) = (destructor, value) {
                    return Some((*function, value));
                }
            }
            (thread.round, thread.key) = (thread.round + 1, 0);
        }
        thread.is_over = true;
        None
    }

    /// Lets time pass until the first thread has waited long enough, if any of them waits only for so long.
    pub fn idle(&mut self) -> bool {
        let first = self.threads.iter().filter_map(|thread| thread.until).min().filter(|until| *until != NEVER);
        self.time = self.time.max(first.unwrap_or(0));
        first.is_some()
    }

    fn errno(&mut self, memory: &mut Memory) -> Result<Address> {
        if let Some(known) = self.thread().errno {
            return Ok(known);
        }
        let at = memory.allocate(4, 4, Kind::Static)?;
        memory.fill(at, 4, 0)?;
        self.thread().errno = Some(at);
        Ok(at)
    }

    /// Says why a call fails, and returns -1.
    fn fails(&mut self, error: i32, memory: &mut Memory) -> Result<Outcome> {
        let at = self.errno(memory)?;
        memory.write_piece(at, 4, &Piece::number(error as u128))?;
        long(u64::MAX)
    }

    /// Waits until a point in time, but at least until the others had their turn. The same call comes here again and
    /// again until it is over.
    fn sleeps(&mut self, until: u64) -> Result<Outcome> {
        let now = self.time;
        let thread = self.thread();
        if thread.until.is_none_or(|until| now < until) {
            thread.until.get_or_insert(until);
            return Ok(Outcome::Waits);
        }
        thread.until = None;
        int(0)
    }

    /// Waits for an address or wakes those who do. Whoever was woken is no longer among them.
    fn futex(&mut self, args: &[Piece], memory: &mut Memory) -> Result<Outcome> {
        let (at, what, value) = (address(args, 0)?, number(args, 1)? & 0x7f, number(args, 2)? as u32);
        match what {
            // FUTEX_WAKE
            1 => {
                let mut left = value;
                self.waiting.retain(|(place, _)| {
                    let is_woken = *place == at.number && left > 0;
                    left -= u32::from(is_woken);
                    !is_woken
                });
                long((value - left).into())
            }
            // FUTEX_WAIT for some time, and FUTEX_WAIT_BITSET until a point in time
            0 | 9 => {
                let me = self.present;
                if what == 9 && number(args, 5)? as u32 != u32::MAX {
                    return Err(Stop::Unknown("waiting for some of the threads that wake others".into()));
                }
                let Some(until) = self.thread().until else {
                    if memory.read(at, 4)?.bits != u128::from(value) {
                        return self.fails(TRY_AGAIN, memory);
                    }
                    let begin = if what == 9 { 0 } else { self.time };
                    let until = match address(args, 3)? {
                        Address::NULL => NEVER,
                        limit => begin.saturating_add(time(memory, limit)?),
                    };
                    self.thread().until = Some(until);
                    self.waiting.push((at.number, me));
                    return Ok(Outcome::Waits);
                };
                let is_woken = !self.waiting.iter().any(|(_, who)| *who == me);
                if !is_woken && self.time < until {
                    return Ok(Outcome::Waits);
                }
                self.thread().until = None;
                if is_woken {
                    return long(0);
                }
                self.waiting.retain(|(_, who)| *who != me);
                self.fails(TIMED_OUT, memory)
            }
            other => Err(Stop::Unknown(format!("operation {other} of `futex`").into())),
        }
    }

    fn write(&mut self, file: u64, bytes: &[u8]) -> Result<u64> {
        let to = match file {
            1 => &mut self.written[0],
            2 => &mut self.written[1],
            _ => return Err(Stop::Unknown(format!("a write to file {file}").into())),
        };
        to.extend_from_slice(bytes);
        Ok(bytes.len() as u64)
    }

    /// What a signal does. No signal ever comes here, but a program can ask later what it has set.
    fn signal(&mut self, number: u64, memory: &mut Memory) -> Result<Address> {
        if let Some((_, at)) = self.signals.iter().find(|(known, _)| *known == number) {
            return Ok(*at);
        }
        let at = memory.allocate(ACTION, 8, Kind::Static)?;
        memory.fill(at, ACTION, 0)?;
        if [7, 11].contains(&number) {
            // Somebody else handles accesses to wrong addresses already. `std` leaves that as it is, and needs no second
            // stack for a handler of its own.
            memory.write_piece(at, 8, &Piece::number(1))?;
        }
        self.signals.push((number, at));
        Ok(at)
    }

    /// Not random at all, so that a run can be repeated.
    fn random(&mut self, args: &[Piece], memory: &mut Memory) -> Result<Outcome> {
        let (at, size) = (address(args, 0)?, number(args, 1)?);
        for n in 0..size {
            self.drawn += 1;
            let byte = (self.drawn.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 56) as u8;
            memory.write_bytes(memory.offset(at, n as i64, true)?, &[byte])?;
        }
        long(size)
    }

    fn call(&mut self, args: &[Piece], memory: &mut Memory) -> Result<Outcome> {
        match number(args, 0)? {
            // gettid: the first thread has the number of the process.
            186 => long(u64::from(self.present) + 1),
            202 => self.futex(&args[1..], memory),
            318 => self.random(&args[1..], memory),
            other => Err(Stop::Unknown(format!("system call {other}").into())),
        }
    }
}

macro_rules! floats {
    ($($name:literal $long:literal $of:ident),*) => {
        &[$(
            ($long, |_, args, _| single(args, f32::$of)),
            ($name, |_, args, _| double(args, f64::$of)),
        )*]
    };
}

/// Functions of one float, which the interpreter's own library computes.
const FLOATS: &[(&str, Native)] = floats![
    "cos" "cosf" cos, "exp" "expf" exp, "exp2" "exp2f" exp2, "log" "logf" ln, "log10" "log10f" log10,
    "log2" "log2f" log2, "sin" "sinf" sin, "tan" "tanf" tan, "acos" "acosf" acos, "asin" "asinf" asin,
    "atan" "atanf" atan, "cosh" "coshf" cosh, "sinh" "sinhf" sinh, "tanh" "tanhf" tanh, "cbrt" "cbrtf" cbrt,
    "expm1" "expm1f" exp_m1, "log1p" "log1pf" ln_1p
];

const TABLE: &[(&str, Native)] = &[
    // Memory.
    ("malloc", |_, args, memory| gives(heap(memory, number(args, 0)?, 16)?)),
    ("calloc", |_, args, memory| {
        let size = number(args, 0)?.checked_mul(number(args, 1)?).ok_or(Stop::Unknown("a size beyond all".into()))?;
        let at = heap(memory, size, 16)?;
        memory.fill(at, size, 0)?;
        gives(at)
    }),
    ("memalign", |_, args, memory| gives(heap(memory, number(args, 1)?, number(args, 0)?)?)),
    ("aligned_alloc", |_, args, memory| gives(heap(memory, number(args, 1)?, number(args, 0)?)?)),
    ("posix_memalign", |_, args, memory| {
        let at = heap(memory, number(args, 2)?, number(args, 1)?)?;
        memory.write_piece(address(args, 0)?, 8, &at.into())?;
        int(0)
    }),
    ("realloc", |_, args, memory| {
        let (old, size) = (address(args, 0)?, number(args, 1)?);
        let new = heap(memory, size, 16)?;
        if let Some(object) = old.object {
            memory.copy(new, old, size.min(memory.size(object)), true)?;
            memory.free(old, Kind::Heap, None)?;
        }
        gives(new)
    }),
    ("free", |system, args, memory| {
        let at = address(args, 0)?;
        if at != Address::NULL {
            memory.free(at, Kind::Heap, None)?;
        }
        nothing(system, args, memory)
    }),
    ("memcpy", |_, args, memory| {
        memory.copy(address(args, 0)?, address(args, 1)?, number(args, 2)?, true)?;
        gives(address(args, 0)?)
    }),
    ("memmove", |_, args, memory| {
        memory.copy(address(args, 0)?, address(args, 1)?, number(args, 2)?, false)?;
        gives(address(args, 0)?)
    }),
    ("memset", |_, args, memory| {
        memory.fill(address(args, 0)?, number(args, 2)?, number(args, 1)? as u8)?;
        gives(address(args, 0)?)
    }),
    ("memcmp", |_, args, memory| {
        order(memory.compare_bytes(address(args, 0)?, address(args, 1)?, number(args, 2)?)?)
    }),
    ("bcmp", |_, args, memory| order(memory.compare_bytes(address(args, 0)?, address(args, 1)?, number(args, 2)?)?)),
    ("memchr", |_, args, memory| search(args, memory, 0..number(args, 2)?)),
    ("memrchr", |_, args, memory| search(args, memory, (0..number(args, 2)?).rev())),
    ("strlen", |_, args, memory| long(length(memory, address(args, 0)?)?)),
    // Input and output. There is nothing to read.
    ("read", |_, _, _| long(0)),
    ("write", |system, args, memory| {
        let bytes = bytes(memory, address(args, 1)?, number(args, 2)?)?;
        long(system.write(number(args, 0)?, &bytes)?)
    }),
    ("writev", |system, args, memory| {
        let (file, list, count) = (number(args, 0)?, address(args, 1)?, number(args, 2)?);
        let mut written = 0;
        for n in 0..count as i64 {
            let at = memory.read_address(memory.offset(list, 16 * n, true)?)?;
            let size = memory.read(memory.offset(list, 16 * n + 8, true)?, 8)?.bits as u64;
            written += system.write(file, &bytes(memory, at, size)?)?;
        }
        long(written)
    }),
    ("isatty", |_, _, _| int(0)),
    // `std` looks into this file for limits before it counts processors, and there are systems without it. To say that
    // any other file is missing could change what a program does.
    ("open64", |system, args, memory| {
        let at = address(args, 0)?;
        let name = bytes(memory, at, length(memory, at)?)?;
        if name != b"/proc/self/cgroup" {
            return Err(Stop::Unknown("a file".into()));
        }
        system.fails(NO_ENTRY, memory)?;
        int(-1)
    }),
    // The process.
    ("exit", |_, args, _| Err(Stop::Exited(number(args, 0)? as i32))),
    ("_exit", |_, args, _| Err(Stop::Exited(number(args, 0)? as i32))),
    ("abort", |_, _, _| Err(Stop::Aborted)),
    ("getpid", |_, _, _| int(1)),
    ("getenv", |_, _, _| gives(Address::NULL)),
    ("getcwd", |system, args, memory| {
        let (to, size) = (address(args, 0)?, number(args, 1)?);
        if to == Address::NULL {
            return Err(Stop::Unknown("a buffer from `getcwd`".into()));
        }
        if size <= system.folder.len() as u64 {
            system.fails(TOO_SMALL, memory)?;
            return gives(Address::NULL);
        }
        for (n, byte) in (0..).zip(system.folder.bytes().chain([0])) {
            memory.write_piece(memory.offset(to, n, true)?, 1, &Piece::number(byte.into()))?;
        }
        gives(to)
    }),
    ("poll", |_, _, _| int(0)),
    ("signal", |system, args, memory| {
        let at = system.signal(number(args, 0)?, memory)?;
        let old = memory.read_piece(at, 8)?;
        memory.write_piece(at, 8, piece(args, 1)?)?;
        gives(old)
    }),
    ("sigaction", |system, args, memory| {
        let (signal, new, old) = (number(args, 0)?, address(args, 1)?, address(args, 2)?);
        let before = system.signal(signal, memory)?;
        if new != Address::NULL {
            // The old one stays, because both arguments may be the same place.
            let at = memory.allocate(ACTION, 8, Kind::Static)?;
            memory.copy(at, new, ACTION, true)?;
            system.signals.retain(|(known, _)| *known != signal);
            system.signals.push((signal, at));
        }
        if old != Address::NULL {
            memory.copy(old, before, ACTION, true)?;
        }
        int(0)
    }),
    ("sysconf", |_, args, _| match number(args, 0)? {
        30 => long(4096), // the size of a page
        84 => long(PROCESSORS),
        other => Err(Stop::Unknown(format!("setting {other} of the system").into())),
    }),
    ("sched_getaffinity", |_, args, memory| {
        let (size, set) = (number(args, 1)?, address(args, 2)?);
        memory.fill(set, size, 0)?;
        memory.write_piece(set, 8, &Piece::number((1 << PROCESSORS) - 1))?;
        int(0)
    }),
    ("getrandom", |system, args, memory| system.random(args, memory)),
    ("syscall", |system, args, memory| system.call(args, memory)),
    // Threads and time.
    ("__errno_location", |system, _, memory| gives(system.errno(memory)?)),
    ("__cxa_thread_atexit_impl", |system, args, _| {
        system.thread().destructors.push((address(args, 0)?, piece(args, 1)?.clone()));
        int(0)
    }),
    ("pthread_key_create", |system, args, memory| {
        memory.write_piece(address(args, 0)?, 4, &Piece::number(system.keys.len() as u128))?;
        let destructor = address(args, 1)?;
        system.keys.push((destructor != Address::NULL).then_some(destructor));
        int(0)
    }),
    ("pthread_key_delete", |system, args, _| {
        let key = number(args, 0)? as usize;
        if let Some(destructor) = system.keys.get_mut(key) {
            *destructor = None;
        }
        int(if key < system.keys.len() { 0 } else { INVALID })
    }),
    ("pthread_setspecific", |system, args, _| {
        let key = number(args, 0)? as usize;
        if key >= system.keys.len() {
            return int(INVALID);
        }
        let values = &mut system.thread().values;
        if key >= values.len() {
            values.resize(key + 1, None);
        }
        values[key] = (address(args, 1)? != Address::NULL).then_some(piece(args, 1)?.clone());
        int(0)
    }),
    ("pthread_getspecific", |system, args, _| {
        let value = system.thread().values.get(number(args, 0)? as usize).cloned().flatten();
        gives(value.unwrap_or(Address::NULL.into()))
    }),
    ("pthread_attr_init", |_, args, memory| {
        memory.fill(address(args, 0)?, ATTRIBUTES, 0)?;
        int(0)
    }),
    ("pthread_attr_destroy", |_, _, _| int(0)),
    // The stack here has no size, but one that is too small for Linux is refused.
    ("pthread_attr_setstacksize", |_, args, _| int(if number(args, 1)? < 1 << 14 { INVALID } else { 0 })),
    ("pthread_create", |system, args, memory| {
        let thread = system.threads.len() as u32;
        system.threads.push(Thread::default());
        memory.write_piece(address(args, 0)?, 8, &Piece::number(u128::from(thread) + 1))?;
        let work =
            Work { function: address(args, 2)?, args: vec![piece(args, 3)?.clone()], types: vec![Type::ADDRESS] };
        Ok(Outcome::Starts { result: vec![Piece::number(0)], thread, work })
    }),
    ("pthread_join", |system, args, _| {
        if address(args, 1)? != Address::NULL {
            return Err(Stop::Unknown("what the first function of a thread returns".into()));
        }
        let number = number(args, 0)?;
        if number == u64::from(system.present) + 1 {
            return int(DEADLOCK);
        }
        let thread = system.known(number)?;
        if !thread.is_over {
            return Ok(Outcome::Waits);
        }
        thread.is_taken = true;
        int(0)
    }),
    ("pthread_detach", |system, args, _| {
        system.known(number(args, 0)?)?.is_taken = true;
        int(0)
    }),
    ("pthread_self", |system, _, _| long(u64::from(system.present) + 1)),
    ("pthread_setname_np", |_, _, _| int(0)),
    // Nobody finds out where the stack is, so `std` has no guard page to watch.
    ("pthread_getattr_np", |_, _, _| int(38)),
    ("sched_yield", |system, _, _| system.sleeps(0)),
    ("nanosleep", |system, args, memory| {
        let until = system.time.saturating_add(time(memory, address(args, 0)?)?);
        system.sleeps(until)
    }),
    ("clock_nanosleep", |system, args, memory| {
        // The time to wait begins now, unless the flag says that this is a point in time.
        let begin = if number(args, 1)? & 1 == 1 { 0 } else { system.time };
        let until = begin.saturating_add(time(memory, address(args, 2)?)?);
        system.sleeps(until)
    }),
    // All clocks show the same.
    ("clock_gettime", |system, args, memory| {
        system.time += PASSES;
        let at = address(args, 1)?;
        memory.write_piece(at, 8, &Piece::number((system.time / SECOND).into()))?;
        memory.write_piece(memory.offset(at, 8, true)?, 8, &Piece::number((system.time % SECOND).into()))?;
        int(0)
    }),
    // `std` asks for one function that not every version of the C library has.
    ("dlsym", |_, args, memory| {
        let at = address(args, 1)?;
        let name = String::from_utf8(bytes(memory, at, length(memory, at)?)?).unwrap_or_default();
        if name != "__pthread_get_minstack" {
            return Err(Stop::Unknown(format!("looking for the function {name}").into()));
        }
        gives(Address::NULL)
    }),
    // Unwinding.
    ("_Unwind_RaiseException", |_, args, _| Ok(Outcome::Ends(End::Unwound(piece(args, 0)?.clone())))),
    // The end of the stack at once: there is no machine code whose addresses it could hand out.
    ("_Unwind_Backtrace", |_, _, _| int(5)),
    // Numbers.
    ("pow", |_, args, _| {
        let to = f64::from_bits(number(args, 1)?);
        double(args, |a| a.powf(to))
    }),
    ("powf", |_, args, _| {
        let to = f32::from_bits(number(args, 1)? as u32);
        single(args, |a| a.powf(to))
    }),
    ("__powidf2", |_, args, _| {
        let to = number(args, 1)? as i32;
        double(args, |a| a.powi(to))
    }),
    ("__powisf2", |_, args, _| {
        let to = number(args, 1)? as i32;
        single(args, |a| a.powi(to))
    }),
    ("atan2", |_, args, _| {
        let other = f64::from_bits(number(args, 1)?);
        double(args, |a| a.atan2(other))
    }),
    ("atan2f", |_, args, _| {
        let other = f32::from_bits(number(args, 1)? as u32);
        single(args, |a| a.atan2(other))
    }),
    ("hypot", |_, args, _| {
        let other = f64::from_bits(number(args, 1)?);
        double(args, |a| a.hypot(other))
    }),
    ("hypotf", |_, args, _| {
        let other = f32::from_bits(number(args, 1)? as u32);
        single(args, |a| a.hypot(other))
    }),
];
