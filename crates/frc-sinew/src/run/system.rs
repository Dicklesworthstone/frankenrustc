//! What the C library and Linux do for a program that runs in the interpreter: memory, output, unwinding, and the little
//! that `std` asks for when a program begins and ends.

use crate::interpret::memory::{Address, Kind, Memory, Piece};
use crate::interpret::{End, Outcome, Result, Stop};

/// The size of a `sigaction` on x86-64. It begins with the function that handles the signal, or 0 or 1.
const ACTION: u64 = 152;

/// A function of the system. A name that is not in the table stops a program that calls it.
pub type Native = fn(&mut System, &[Piece], &mut Memory) -> Result<Outcome>;

#[derive(Default)]
pub struct System {
    /// What the program wrote to its standard output and to its standard error.
    pub written: [Vec<u8>; 2],
    /// What is to be called when the thread ends, the last one first, each with its argument.
    pub destructors: Vec<(Address, Piece)>,
    errno: Option<Address>,
    /// Where it is written down what each signal does, as far as somebody asked.
    signals: Vec<(u64, Address)>,
    /// Counts what must not be the same twice: the time, and numbers that should be random.
    ticks: u64,
}

pub fn find(name: &str) -> Option<Native> {
    TABLE.iter().chain(FLOATS).find(|(known, _)| *known == name).map(|(_, native)| *native)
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

fn single(args: &[Piece], of: impl Fn(f32) -> f32) -> Result<Outcome> {
    int(of(f32::from_bits(number(args, 0)? as u32)).to_bits() as i32)
}

fn double(args: &[Piece], of: impl Fn(f64) -> f64) -> Result<Outcome> {
    long(of(f64::from_bits(number(args, 0)?)).to_bits())
}

impl System {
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
            self.ticks += 1;
            let byte = (self.ticks.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 56) as u8;
            memory.write_bytes(memory.offset(at, n as i64, true)?, &[byte])?;
        }
        long(size)
    }

    fn call(&mut self, args: &[Piece], memory: &mut Memory) -> Result<Outcome> {
        match number(args, 0)? {
            186 => long(1), // gettid
            // futex: with one thread, there is nobody to wake, and nobody who would ever end a wait.
            202 if number(args, 2)? & 0x7f == 1 => long(0),
            202 => Err(Stop::Unknown("waiting for another thread".into())),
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
    ("strlen", |_, args, memory| {
        let at = address(args, 0)?;
        let mut size = 0;
        while memory.read(memory.offset(at, size, true)?, 1)?.bits != 0 {
            size += 1;
        }
        long(size as u64)
    }),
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
    // The process and its thread.
    ("exit", |_, args, _| Err(Stop::Exited(number(args, 0)? as i32))),
    ("_exit", |_, args, _| Err(Stop::Exited(number(args, 0)? as i32))),
    ("abort", |_, _, _| Err(Stop::Aborted)),
    ("getpid", |_, _, _| int(1)),
    ("getenv", |_, _, _| gives(Address::NULL)),
    // Fails. `std` wants to know where it is for shorter names of files in a backtrace.
    ("getcwd", |_, _, _| gives(Address::NULL)),
    ("__errno_location", |system, _, memory| {
        if system.errno.is_none() {
            let at = memory.allocate(4, 4, Kind::Static)?;
            memory.fill(at, 4, 0)?;
            system.errno = Some(at);
        }
        gives(system.errno.expect("set above"))
    }),
    ("__cxa_thread_atexit_impl", |system, args, _| {
        system.destructors.push((address(args, 0)?, piece(args, 1)?.clone()));
        int(0)
    }),
    ("pthread_attr_init", |_, _, _| Err(Stop::Unknown("another thread".into()))),
    ("pthread_self", |_, _, _| long(1)),
    // Nobody finds out where the stack is, so `std` has no guard page to watch.
    ("pthread_getattr_np", |_, _, _| int(38)),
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
        84 => long(1),    // processors
        other => Err(Stop::Unknown(format!("setting {other} of the system").into())),
    }),
    ("sched_yield", |_, _, _| int(0)),
    ("clock_gettime", |system, args, memory| {
        system.ticks += 1;
        let at = address(args, 1)?;
        memory.write_piece(at, 8, &Piece::number((1_000 + system.ticks / 1_000).into()))?;
        let part = system.ticks % 1_000 * 1_000_000;
        memory.write_piece(memory.offset(at, 8, true)?, 8, &Piece::number(part.into()))?;
        int(0)
    }),
    ("getrandom", |system, args, memory| system.random(args, memory)),
    ("syscall", |system, args, memory| system.call(args, memory)),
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
