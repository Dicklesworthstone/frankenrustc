//! Decodes machine code with the `llvm-objdump` of the pinned toolchain.
//!
//! The expected text of a case is built from the row's template and the operands, never from its bytes. So the decoder
//! is the only judge of the bytes.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};

pub struct Case {
    pub bytes: Vec<u8>,
    /// The instruction in the decoder's own notation, normalized by [`normalize`].
    pub expected: String,
    /// The row and its operands, for the report.
    pub what: String,
}

/// A case whose bytes do not mean what they should.
#[derive(Debug)]
pub struct Mismatch {
    pub what: String,
    pub bytes: Vec<u8>,
    pub expected: String,
    pub decoded: String,
}

pub fn report(mismatches: &[Mismatch]) -> String {
    let mut out = format!("{} mismatches\n", mismatches.len());
    for m in mismatches.iter().take(40) {
        writeln!(
            out,
            "  {}\n    bytes    {:02x?}\n    expected {}\n    decoded  {}",
            m.what, m.bytes, m.expected, m.decoded
        )
        .unwrap();
    }
    out
}

/// The folder with the LLVM tools that belong to the compiler of this build. A missing tool fails the test: without the
/// decoder nothing has been checked.
pub fn tools() -> PathBuf {
    let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".to_owned());
    let run = |args: &[&str]| {
        let out = Command::new(&rustc).args(args).output().unwrap_or_else(|e| panic!("{rustc} {args:?}: {e}")); // ubs:ignore - cargo names the compiler, and a test may fail
        assert!(out.status.success(), "{rustc} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).expect("rustc prints UTF-8")
    };
    let version = run(&["-vV"]);
    let host = version.lines().find_map(|l| l.strip_prefix("host: ")).expect("rustc -vV names its host");
    let bin = Path::new(run(&["--print", "sysroot"]).trim()).join("lib/rustlib").join(host).join("bin");
    assert!(bin.join("llvm-objdump").exists(), "no llvm-objdump in {}: rustup component add llvm-tools", bin.display());
    bin
}

pub fn run(tool: &Path, args: &[&str]) -> String {
    let out = Command::new(tool).args(args).output().unwrap_or_else(|e| panic!("{}: {e}", tool.display())); // ubs:ignore - a tool of the toolchain, and a test may fail
    assert!(out.status.success(), "{} {args:?}: {}", tool.display(), String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("the tool prints UTF-8")
}

/// Decodes all cases in one go. The answer has one entry per case: the text of the instructions that start inside it.
///
/// `format` is the object format for llvm-objcopy, `options` go to llvm-objdump, `comment` starts the decoder's comments.
/// A `lock` prefix is printed as an instruction of its own and put back in front of the one it belongs to.
pub fn decode(name: &str, format: &str, options: &[&str], comment: &str, cases: &[Case]) -> Vec<String> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let raw = dir.join(format!("{name}.bin"));
    let object = dir.join(format!("{name}.o"));
    let bytes: Vec<u8> = cases.iter().flat_map(|c| c.bytes.iter().copied()).collect();
    fs::write(&raw, &bytes).expect("the test folder is writable");
    let tools = tools();
    let (raw, object) = (raw.to_str().expect("UTF-8 path"), object.to_str().expect("UTF-8 path"));
    let section = "--rename-section=.data=.text,code,alloc";
    run(&tools.join("llvm-objcopy"), &["-I", "binary", "-O", format, "--strip-all", section, raw, object]);
    let mut args = vec!["-d", "--disassemble-zeroes", "--no-show-raw-insn"];
    args.extend(options);
    args.push(object);
    let listing = run(&tools.join("llvm-objdump"), &args);

    // Every line is `address: instruction`. The address says which case it belongs to.
    let mut starts = Vec::with_capacity(cases.len());
    let mut at = 0;
    for case in cases {
        starts.push(at);
        at += case.bytes.len();
    }
    let mut decoded = vec![String::new(); cases.len()];
    for line in listing.lines() {
        let Some((address, text)) = line.split_once(':') else { continue };
        let Ok(address) = usize::from_str_radix(address.trim(), 16) else { continue };
        let case = starts.partition_point(|start| *start <= address) - 1;
        let slot = &mut decoded[case];
        let offset = address - starts[case];
        if slot.is_empty() && offset != 0 {
            // The instruction before ran over the start of this one.
            slot.push_str("(starts late) ");
        } else if !slot.is_empty() {
            slot.push_str(if slot == "lock" { " " } else { "; " });
        }
        slot.push_str(&normalize(text, comment));
    }
    decoded
}

/// One space between words, no comment, no symbol in angle brackets.
pub fn normalize(text: &str, comment: &str) -> String {
    let text = text.split(comment).next().unwrap_or("");
    let text = text.split('<').next().unwrap_or("");
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

pub fn compare(cases: Vec<Case>, decoded: Vec<String>) -> Vec<Mismatch> {
    assert_eq!(cases.len(), decoded.len());
    cases
        .into_iter()
        .zip(decoded)
        .filter(|(case, decoded)| case.expected != *decoded)
        .map(|(case, decoded)| Mismatch { what: case.what, bytes: case.bytes, expected: case.expected, decoded })
        .collect()
}

/// A xorshift generator. The seed is in the test, so a failure can be repeated.
pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}
