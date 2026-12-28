//! Programs that check themselves. Every function adds its own number to a sum and jumps to the next function, in a
//! shuffled order. The exit code is the sum. So a program ends with the right code only if every relocation is right.

use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_spark::{Config, SessionError, Worker, session};
use frc_suture::elf::{self, Processor};
use frc_suture::{Costs, Error, Image, Layout, Piece, Relocation, RelocationKind, Seal, Signature, Way, lay_out};
use frc_suture::{mach_o, write};
use std::path::Path;
use std::process::{Child, Command, ExitStatus};

/// Runs `root` on so many workers, or on all.
pub fn with_workers<R: Send>(workers: Option<usize>, root: impl FnOnce(&Worker) -> R + Send) -> R {
    let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false).build().unwrap();
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    match session(&cx, &Config { workers, unpinned: workers.is_some() }, root) {
        Err(SessionError::Panicked(payload)) => std::panic::resume_unwind(payload),
        result => result.unwrap().0,
    }
}

/// SplitMix64, so that a failure can be repeated from its seed.
pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, end: usize) -> usize {
        (self.next() % end as u64) as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum System {
    LinuxX64,
    LinuxA64,
    MacA64,
}

impl System {
    /// The one that runs this test, if we can write programs for it.
    pub fn here() -> Option<System> {
        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            Some(System::LinuxX64)
        } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
            Some(System::LinuxA64)
        } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            Some(System::MacA64)
        } else {
            None
        }
    }

    fn is_x64(self) -> bool {
        self == System::LinuxX64
    }

    /// Sets the sum to zero.
    fn clear(self) -> Vec<u8> {
        if self.is_x64() {
            vec![0x31, 0xff] // xor edi, edi
        } else {
            0x5280_0000_u32.to_le_bytes().into() // mov w0, #0
        }
    }

    /// Adds a number below 4096 to the sum.
    pub fn add(self, number: u32) -> Vec<u8> {
        if self.is_x64() {
            [&[0x81, 0xc7][..], &number.to_le_bytes()].concat() // add edi, number
        } else {
            (0x1100_0000 | number << 10).to_le_bytes().into() // add w0, w0, #number
        }
    }

    /// Ends the program with the sum as its exit code.
    fn exit(self) -> Vec<u8> {
        match self {
            System::LinuxX64 => vec![0xb8, 60, 0, 0, 0, 0x0f, 0x05], // mov eax, 60; syscall
            System::LinuxA64 => [0xd280_0ba8_u32, 0xd400_0001].map(u32::to_le_bytes).concat(), // mov x8, #93; svc #0
            System::MacA64 => 0xd65f_03c0_u32.to_le_bytes().into(),  // ret
        }
    }

    /// A jump to a piece, behind `code`.
    fn jump(self, code: &mut Vec<u8>, to: usize) -> Relocation {
        let to = to as u32;
        let at = code.len() as u32;
        if self.is_x64() {
            code.extend([0xe9, 0, 0, 0, 0]);
            Relocation { at: at + 1, kind: RelocationKind::X64Relative, to, addend: 0 }
        } else {
            code.extend(0x1400_0000_u32.to_le_bytes());
            Relocation { at, kind: RelocationKind::A64Jump, to, addend: 0 }
        }
    }
}

/// The first piece clears the sum. Then come the functions, and at last the piece that ends the program.
pub struct Program {
    pub system: System,
    pub code: Vec<Vec<u8>>,
    pub relocations: Vec<Vec<Relocation>>,
    pub aligns: Vec<u32>,
    /// The number that each piece adds.
    pub numbers: Vec<u32>,
}

impl Program {
    /// So many functions of `mean` bytes on average.
    pub fn new(system: System, functions: usize, mean: usize, seed: u64) -> Program {
        let mut random = Random(seed);
        let last = functions + 1;
        let mut order: Vec<usize> = (1..last).collect();
        for at in (1..functions).rev() {
            order.swap(at, random.below(at + 1));
        }
        // Which piece comes after each one.
        let mut next = vec![last; functions + 1];
        for (from, to) in std::iter::once(&0).chain(&order).zip(&order) {
            next[*from] = *to;
        }
        let mut program = Program { system, code: vec![], relocations: vec![], aligns: vec![], numbers: vec![] };
        for (piece, next) in next.into_iter().enumerate() {
            let number = if piece == 0 { 0 } else { random.below(4096) as u32 };
            let mut code = if piece == 0 { system.clear() } else { system.add(number) };
            program.relocations.push(vec![system.jump(&mut code, next)]);
            // Bytes that never run, so that sizes are like those of real functions.
            let size = code.len() + random.below(2 * mean);
            while code.len() < size {
                code.extend(random.next().to_le_bytes());
            }
            code.truncate(size);
            program.code.push(code);
            program.aligns.push(16 << (random.below(20) / 18));
            program.numbers.push(number);
        }
        program.code.push(system.exit());
        program.relocations.push(vec![]);
        program.aligns.push(16);
        program.numbers.push(0);
        program
    }

    pub fn exit_code(&self) -> i32 {
        (self.numbers.iter().sum::<u32>() & 0xff) as i32
    }

    pub fn pieces(&self) -> Vec<Piece<'_>> {
        let parts = self.code.iter().zip(&self.relocations).zip(&self.aligns);
        parts.map(|((bytes, relocations), &align)| Piece { bytes, align, relocations }).collect()
    }
}

/// What surrounds the pieces in the file.
pub struct Built {
    pub layout: Layout,
    pub base: u64,
    pub signature: Option<Signature<'static>>,
    head: Vec<u8>,
    tail: (u64, Vec<u8>),
    pub len: u64,
}

impl Built {
    pub fn new(w: &Worker, system: System, pieces: &[Piece<'_>]) -> Built {
        if system == System::MacA64 {
            let base = mach_o::BASE;
            let layout = lay_out(w, base + mach_o::HEAD, pieces);
            let frame = mach_o::frame("chain", [0x5f; 16], layout.addresses[0], layout.end);
            let (head, tail, signature) = (frame.head, frame.tail, frame.signature);
            return Built { layout, base, head, tail, len: signature.at, signature: Some(signature) };
        }
        let base = elf::BASE;
        let layout = lay_out(w, base + elf::HEAD, pieces);
        let processor = if system.is_x64() { Processor::X64 } else { Processor::A64 };
        let len = layout.end - base;
        let head = elf::head(processor, layout.addresses[0], len);
        Built { layout, base, head, tail: (len, vec![]), len, signature: None }
    }

    pub fn write(&self, w: &Worker, path: &Path, pieces: &[Piece<'_>], way: Way) -> Result<Costs, Error> {
        let image = Image {
            head: &self.head,
            pieces,
            layout: &self.layout,
            tail: (self.tail.0, &self.tail.1),
            base: self.base,
            padding: if self.base == elf::BASE { 0xcc } else { 0 },
            len: self.len,
        };
        write(w, path, &image, self.signature.as_ref().map_or(Seal::None, Seal::Signature), way)
    }

    /// Where the first byte of a piece is in the file.
    pub fn place(&self, piece: usize) -> u64 {
        self.layout.addresses[piece] - self.base
    }
}

/// A program that a test has written and started. Some of them never end, so it is stopped with the test, also when the
/// test fails.
pub struct Running(Child);

impl Running {
    pub fn start(path: &Path) -> Running {
        let child = Command::new(path).spawn(); // ubs:ignore[rust.security.command-executable]
        Running(child.expect("the system starts the program"))
    }

    /// How it ended, if it has.
    pub fn ended(&mut self) -> Option<ExitStatus> {
        self.0.try_wait().unwrap()
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        // Nothing is left to do when it has ended already.
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// How the program ended.
pub fn run(path: &Path) -> ExitStatus {
    Running::start(path).0.wait().unwrap()
}
