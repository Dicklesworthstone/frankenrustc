//! Runs generated functions for real: writes them into a small program of their own that needs no linker and no library,
//! starts it, and reads what each call left in the registers.
//!
//! The arguments are placed here once more, after the text of the System V convention, and not by the code under test.

use std::fs::{File, OpenOptions};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use frc_export::StrId;
use frc_isa::x64::{self as isa, Code, Cond, Gpr, Mem, Xmm};
use frc_reflex::machine::{RelocationKind, Symbol};
use frc_reflex::sinew::Code as Function;
use frc_sinew::{Pass, SignatureData, Type};

use crate::world::{FIXED, PANICS};

/// How the registers are before a call.
#[derive(Clone, Debug)]
pub struct Run {
    pub function: usize,
    /// As in [`GENERAL`].
    pub general: [u64; 9],
    pub floats: [u64; 8],
    /// Those that a function has to give back, as in [`KEPT`].
    pub kept: [u64; 6],
    pub stack: Vec<u64>,
}

/// How they are after it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Left {
    /// `rax`, `rdx`, `xmm0` and `xmm1`.
    pub general: [u64; 2],
    pub floats: [u64; 2],
    pub kept: [u64; 6],
    /// How far the stack pointer is from where it was. [`PANICKED`] if the function did not come back.
    pub moved: u64,
}

/// Then `general` and the first one of `floats` are the arguments of the function that a failed check calls, and the
/// stack was aligned for a call.
pub const PANICKED: u64 = 0x108;

const GENERAL: [Gpr; 9] = [Gpr::RDI, Gpr::RDX, Gpr::RCX, Gpr::R8, Gpr::R9, Gpr::RAX, Gpr::R10, Gpr::R11, Gpr::RSI];
/// Where the arguments go one after the other, as places in [`GENERAL`].
const ARGS: [usize; 6] = [0, 8, 1, 2, 3, 4];
const KEPT: [Gpr; 6] = [Gpr::RBX, Gpr::RBP, Gpr::R12, Gpr::R13, Gpr::R14, Gpr::R15];

const BASE: u64 = 0x40_0000;
/// Where [`FIXED`] is in the program, then the table with the addresses of [`LINKS`], and then the driver.
pub const FIXED_AT: u64 = BASE + 0x80;
const TABLE_AT: u64 = FIXED_AT + 16;
const DRIVER_AT: u64 = BASE + 0x100;
/// What functions can refer to, by their numbers in the world of the interpreter.
const LINKS: [u32; 2] = [PANICS, FIXED];

/// Words of a call before those for its stack.
const WORDS: i32 = 2 + 9 + 8 + 6;
/// Words that are written after a call.
const OUT: usize = 2 + 2 + 6 + 1;

impl Run {
    /// A call with these arguments. Whatever does not matter gets a random value: other registers, and the upper bits of
    /// small arguments whose convention says nothing about them.
    pub fn new(function: usize, signature: &SignatureData, args: &[u128], mut random: impl FnMut() -> u64) -> Run {
        let mut run = Run {
            function,
            general: std::array::from_fn(|_| random()),
            floats: std::array::from_fn(|_| random()),
            kept: std::array::from_fn(|_| random()),
            stack: Vec::new(),
        };
        let (mut ints, mut floats) = (0, 0);
        for ((ty, pass), arg) in signature.params.iter().zip(args) {
            let of = ty.as_scalar().expect("an argument that is a scalar");
            let low = *arg as u64;
            if of.is_float() {
                let word = if of.bytes() == 4 { low | random() << 32 } else { low };
                match run.floats.get_mut(floats) {
                    Some(register) => *register = word,
                    None => run.stack.push(word),
                }
                floats += 1;
            } else if *ty == Type::I128 {
                let halves = [low, (*arg >> 64) as u64];
                if ints + 2 <= ARGS.len() {
                    run.general[ARGS[ints]] = halves[0];
                    run.general[ARGS[ints + 1]] = halves[1];
                    ints += 2;
                } else {
                    if run.stack.len() % 2 != 0 {
                        run.stack.push(random());
                    }
                    run.stack.extend(halves);
                }
            } else {
                let bits = 8 * of.bytes() as u32;
                let above = u64::MAX.checked_shl(bits).unwrap_or(0);
                // Whoever extends an argument does so up to 32 bits.
                let further = if bits < 64 { random() << 32 } else { 0 };
                let word = match pass {
                    Pass::Zeros => low & !above | further,
                    Pass::Sign => ((low << (64 - bits)) as i64 >> (64 - bits)) as u64 & 0xffff_ffff | further,
                    _ => low & !above | random() & above,
                };
                match ARGS.get(ints) {
                    Some(register) => run.general[*register] = word,
                    None => run.stack.push(word),
                }
                ints += 1;
            }
        }
        if run.stack.len() % 2 != 0 {
            run.stack.push(random());
        }
        run
    }

    fn words(&self, at: u64) -> impl Iterator<Item = u64> {
        let first = [at, self.stack.len() as u64];
        first.into_iter().chain(self.general).chain(self.floats).chain(self.kept).chain(self.stack.iter().copied())
    }
}

/// The program that makes all calls whose words begin at `calls`, up to one without a function. Its own words are at
/// `own`: where the next call is, the address of its function, and the stack pointer. What it writes comes behind them.
/// Also says where in it the function begins that a failed check calls.
fn driver(calls: u64, own: u64) -> (Vec<u8>, usize) {
    let word = |n: u64| Mem::absolute((own + 8 * n) as i32);
    let out = |n: usize| word(3 + n as u64);
    let mut code = Code::new(&[]);
    let c = &mut code;
    let mut write = || -> Result<usize, isa::Refused> {
        // prctl(PR_SET_DUMPABLE, 0): a crash is a result like any other here. With a report about each one, it takes a
        // second instead of a millisecond, and making a function small takes hundreds of them.
        isa::mov_r32_u32(c, Gpr::RAX, 157)?;
        isa::mov_r32_u32(c, Gpr::RDI, 4)?;
        isa::mov_r32_u32(c, Gpr::RSI, 0)?;
        isa::syscall(c)?;
        isa::mov_r64_i32(c, Gpr::RSI, calls as i64)?;
        isa::mov_m64_r64(c, word(0), Gpr::RSI)?;
        let again = c.bytes().len();
        isa::mov_r64_m64(c, Gpr::RSI, word(0))?;
        isa::mov_r64_m64(c, Gpr::RAX, Mem::base(Gpr::RSI, 0))?;
        isa::mov_m64_r64(c, word(1), Gpr::RAX)?;
        isa::test_r64_r64(c, Gpr::RAX, Gpr::RAX)?;
        isa::jcc_rel32(c, Cond::E, 0)?;
        let done = c.bytes().len();

        // The stack, the last word first.
        isa::mov_r64_m64(c, Gpr::RCX, Mem::base(Gpr::RSI, 8))?;
        let push = c.bytes().len();
        isa::test_r64_r64(c, Gpr::RCX, Gpr::RCX)?;
        isa::jcc_rel32(c, Cond::E, 0)?;
        let pushed = c.bytes().len();
        isa::mov_r64_m64(c, Gpr::RAX, Mem::indexed(Gpr::RSI, Gpr::RCX, isa::Scale::Eight, 8 * (WORDS - 1)))?;
        isa::push_r64(c, Gpr::RAX)?;
        isa::add_r64_i8(c, Gpr::RCX, -1)?;
        let back = push as i64 - (c.bytes().len() as i64 + 5);
        isa::jmp_rel32(c, back)?;
        patch(c, pushed);

        for n in 0..8 {
            let xmm = Xmm::new(n).expect("there are 16");
            isa::movsd_x_m64(c, xmm, Mem::base(Gpr::RSI, 8 * (2 + 9 + i32::from(n))))?;
        }
        for (n, register) in (2 + 9 + 8..).zip(KEPT) {
            isa::mov_r64_m64(c, register, Mem::base(Gpr::RSI, 8 * n))?;
        }
        isa::mov_m64_r64(c, word(2), Gpr::RSP)?;
        // `rsi` is the last one.
        for (n, register) in (2..).zip(GENERAL) {
            isa::mov_r64_m64(c, register, Mem::base(Gpr::RSI, 8 * n))?;
        }
        isa::call_m64(c, word(1))?;

        isa::mov_m64_r64(c, out(0), Gpr::RAX)?;
        isa::mov_m64_r64(c, out(1), Gpr::RDX)?;
        for n in 0..2 {
            isa::movsd_m64_x(c, out(2 + usize::from(n)), Xmm::new(n).expect("there are 16"))?;
        }
        for (n, register) in (4..).zip(KEPT) {
            isa::mov_m64_r64(c, out(n), register)?;
        }
        isa::sub_r64_m64(c, Gpr::RSP, word(2))?;
        isa::mov_m64_r64(c, out(OUT - 1), Gpr::RSP)?;
        let next = c.bytes().len();
        isa::mov_r64_m64(c, Gpr::RSP, word(2))?;

        // On to the next call, without what this one had on the stack.
        isa::mov_r64_m64(c, Gpr::RSI, word(0))?;
        isa::mov_r64_m64(c, Gpr::RCX, Mem::base(Gpr::RSI, 8))?;
        isa::lea_r64_mem(c, Gpr::RSP, Mem::indexed(Gpr::RSP, Gpr::RCX, isa::Scale::Eight, 0))?;
        isa::lea_r64_mem(c, Gpr::RSI, Mem::indexed(Gpr::RSI, Gpr::RCX, isa::Scale::Eight, 8 * WORDS))?;
        isa::mov_m64_r64(c, word(0), Gpr::RSI)?;
        // write(1, out, ..)
        isa::mov_r32_u32(c, Gpr::RAX, 1)?;
        isa::mov_r32_u32(c, Gpr::RDI, 1)?;
        isa::mov_r64_i32(c, Gpr::RSI, own as i64 + 24)?;
        isa::mov_r32_u32(c, Gpr::RDX, 8 * OUT as i64)?;
        isa::syscall(c)?;
        let back = again as i64 - (c.bytes().len() as i64 + 5);
        isa::jmp_rel32(c, back)?;
        patch(c, done);
        // exit(0)
        isa::mov_r32_u32(c, Gpr::RAX, 60)?;
        isa::mov_r32_u32(c, Gpr::RDI, 0)?;
        isa::syscall(c)?;

        // A check has failed. After a call, the stack pointer is 8 more than a multiple of 16.
        let panics = c.bytes().len();
        for (n, register) in [Gpr::RDI, Gpr::RSI, Gpr::RDX].into_iter().enumerate() {
            isa::mov_m64_r64(c, out(n), register)?;
        }
        isa::and_r64_i8(c, Gpr::RSP, 15)?;
        isa::add_r64_i32(c, Gpr::RSP, 0x100)?;
        isa::mov_m64_r64(c, out(OUT - 1), Gpr::RSP)?;
        let back = next as i64 - (c.bytes().len() as i64 + 5);
        isa::jmp_rel32(c, back)?;
        Ok(panics)
    };
    let panics = write().expect("every operand fits");
    (code.into_bytes(), panics)
}

/// The jump that ends at `end` leads here.
fn patch(c: &mut Code, end: usize) {
    let distance = (c.bytes().len() - end) as i32;
    c.bytes_mut()[end - 4..end].copy_from_slice(&distance.to_le_bytes());
}

/// An executable file for x86-64 Linux with one part that may be read, written and executed.
fn program(functions: &[Function], runs: &[Run]) -> Vec<u8> {
    const HEAD: usize = 64 + 56;
    // How long the driver is does not depend on the addresses, since all of them are below 2 GiB.
    let (code, panics) = driver(BASE, BASE);
    let mut at = ((DRIVER_AT - BASE) as usize + code.len()).next_multiple_of(16);
    let mut starts = Vec::with_capacity(functions.len());
    for function in functions {
        starts.push(BASE + at as u64);
        at = (at + function.bytes.len()).next_multiple_of(16);
    }
    let calls = at;
    let words: Vec<u64> = runs.iter().flat_map(|run| run.words(starts[run.function])).chain([0]).collect();
    let size = calls + 8 * words.len();
    let own = (BASE as usize + size).next_multiple_of(64) as u64;
    assert!(own < 1 << 30, "all addresses are below 2 GiB");

    let mut file = Vec::with_capacity(size);
    file.extend(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    let half = |file: &mut Vec<u8>, all: &[u16]| all.iter().for_each(|x| file.extend(x.to_le_bytes()));
    let word = |file: &mut Vec<u8>, all: &[u32]| all.iter().for_each(|x| file.extend(x.to_le_bytes()));
    let long = |file: &mut Vec<u8>, all: &[u64]| all.iter().for_each(|x| file.extend(x.to_le_bytes()));
    half(&mut file, &[2, 62]);
    word(&mut file, &[1]);
    long(&mut file, &[DRIVER_AT, 64, 0]);
    word(&mut file, &[0]);
    half(&mut file, &[64, 56, 1, 64, 0, 0]);
    word(&mut file, &[1, 7]);
    let memory = own - BASE + 4096;
    long(&mut file, &[0, BASE, BASE, size as u64, memory, 4096]);
    assert_eq!(file.len(), HEAD);
    let links = LINKS.map(|link| if link == PANICS { DRIVER_AT + panics as u64 } else { FIXED_AT });
    file.resize((FIXED_AT - BASE) as usize, 0);
    file.extend(1..=16);
    long(&mut file, &links);
    file.resize((DRIVER_AT - BASE) as usize, 0);
    file.extend(driver(BASE + calls as u64, own).0);
    for (function, start) in functions.iter().zip(&starts) {
        file.resize((start - BASE) as usize, 0xcc);
        let from = file.len();
        file.extend(&function.bytes);
        // What a linker does.
        for one in &function.relocations {
            let n = LINKS.iter().position(|link| one.to == Symbol::Named(StrId(*link))).expect("a known link");
            let to = match one.kind {
                RelocationKind::X64Call | RelocationKind::X64Relative => links[n],
                RelocationKind::X64Table => TABLE_AT + 8 * n as u64,
                other => panic!("{other:?} in a test"), // ubs:ignore - a test fails here
            };
            let distance = to as i64 + one.addend - (start + u64::from(one.at)) as i64;
            let distance = i32::try_from(distance).expect("everything is close together");
            file[from + one.at as usize..][..4].copy_from_slice(&distance.to_le_bytes());
        }
    }
    file.resize(calls, 0xcc);
    long(&mut file, &words);
    file
}

/// While one thread has a program open for writing, another one that starts a child would hand that on to it for a
/// moment, and the first one could not start its program.
static WRITES: Mutex<()> = Mutex::new(());

/// Makes all calls. If the program does not get to the end, says how it ended, with the calls until then. It is stopped
/// if it takes longer than the `limit`, and then has not ended in any way.
pub fn run(
    name: &str,
    functions: &[Function],
    runs: &[Run],
    limit: Duration,
) -> Result<Vec<Left>, (Vec<Left>, Option<ExitStatus>)> {
    let place = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let (path, out) = (place.join(name), place.join(format!("{name}.out")));
    let mut child = {
        let _alone = WRITES.lock().unwrap_or_else(|broken| broken.into_inner());
        let mut options = OpenOptions::new();
        let mut file = options.write(true).create(true).truncate(true).mode(0o755).open(&path).expect("a new program");
        std::io::Write::write_all(&mut file, &program(functions, runs)).expect("room for the program");
        drop(file);
        let out = File::create(&out).expect("a file for the results");
        let mut program = Command::new(&path); // ubs:ignore - it was just written
        program.stdin(Stdio::null()).stdout(out).spawn().expect("the program starts")
    };
    let begin = Instant::now();
    let ended = loop {
        if let Some(status) = child.try_wait().expect("it is our own child") {
            break Some(status);
        }
        if begin.elapsed() > limit {
            child.kill().expect("it still runs");
            child.wait().expect("it is our own child");
            break None;
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    let bytes = std::fs::read(&out).expect("the results");
    let words: Vec<u64> = bytes.as_chunks().0.iter().map(|word| u64::from_le_bytes(*word)).collect();
    let left: Vec<Left> = words
        .as_chunks::<OUT>()
        .0
        .iter()
        .map(|words| Left {
            general: [words[0], words[1]],
            floats: [words[2], words[3]],
            kept: words[4..10].try_into().unwrap(),
            moved: words[10],
        })
        .collect();
    if left.len() == runs.len() && ended.is_some_and(|status| status.success()) { Ok(left) } else { Err((left, ended)) }
}
