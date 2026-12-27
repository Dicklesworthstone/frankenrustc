//! The headers of a small executable for macOS on Apple silicon, which imports nothing.
//!
//! The formats are those of `mach-o/loader.h` and `mach-o/fixup-chains.h`.

use crate::Signature;

/// The address of the first byte of the file.
pub const BASE: u64 = 1 << 32;

/// The length of the headers, with room to spare.
pub const HEAD: u64 = 1024;

/// The size of a page, to which segments are aligned.
const PAGE: u64 = 1 << 14;

/// The addresses that the loader has to change: none, for each of our three segments. `dyld_chained_fixups_header`,
/// then `dyld_chained_starts_in_image`, then the places of an empty list of imports and of their names.
const NO_FIXUPS: [u32; 12] = [0, 32, 48, 48, 0, 1, 0, 0, 3, 0, 0, 0];

/// Everything around the code of a program.
#[derive(Clone, Debug)]
pub struct Frame<'a> {
    /// The headers, for the start of the file.
    pub head: Vec<u8>,
    /// What comes after the code, and where in the file.
    pub tail: (u64, Vec<u8>),
    /// What the signature says. It starts where the file would otherwise end.
    pub signature: Signature<'a>,
}

/// Makes the frame for code whose entry is at the address `entry` and which ends at the address `end`.
///
/// `uuid` tells builds apart for debuggers and crash reports. It should depend on the contents only.
pub fn frame(identity: &str, uuid: [u8; 16], entry: u64, end: u64) -> Frame<'_> {
    let text = (end - BASE).next_multiple_of(PAGE);
    let tail: Vec<u8> = NO_FIXUPS.iter().flat_map(|word| word.to_le_bytes()).collect();
    let signature = Signature { identity, at: text + tail.len() as u64, text };
    let link = tail.len() as u64 + signature.size();

    let mut commands = Commands::default();
    commands.segment("__PAGEZERO", [0, BASE, 0, 0], 0, &[]);
    let mut section = [name("__text"), name("__TEXT")].concat();
    section.extend([BASE + HEAD, end - BASE - HEAD].map(u64::to_le_bytes).concat());
    // Its place in the file, its alignment as a power of two, no relocations, only instructions, nothing else.
    section.extend([HEAD as u32, 4, 0, 0, 0x8000_0400, 0, 0, 0].map(u32::to_le_bytes).concat());
    commands.segment("__TEXT", [BASE, text, 0, text], 5, &section);
    commands.segment("__LINKEDIT", [BASE + text, link.next_multiple_of(PAGE), text, link], 1, &[]);
    commands.words(0x8000_0034, &[text as u32, tail.len() as u32]); // LC_DYLD_CHAINED_FIXUPS
    commands.words(0x2, &[text as u32, 0, text as u32, 0]); // LC_SYMTAB, empty
    commands.words(0xb, &[0; 18]); // LC_DYSYMTAB, empty
    commands.text(0xe, &[12], "/usr/lib/dyld"); // LC_LOAD_DYLINKER
    commands.add(0x1b, &uuid); // LC_UUID
    commands.words(0x32, &[1, 11 << 16, 11 << 16, 0]); // LC_BUILD_VERSION: macOS 11, the first on this processor
    commands.add(0x8000_0028, &[entry - BASE, 0].map(u64::to_le_bytes).concat()); // LC_MAIN
    // Every program has to load this library, also if it uses nothing of it. Its name, a date, and versions 1.0.
    commands.text(0xc, &[24, 2, 1 << 16, 1 << 16], "/usr/lib/libSystem.B.dylib"); // LC_LOAD_DYLIB
    commands.words(0x1d, &[signature.at as u32, signature.size() as u32]); // LC_CODE_SIGNATURE

    // A program for ARM64 that names nothing undefined, for the dynamic loader, with two levels of names, at any
    // address.
    let flags = 0x1 | 0x4 | 0x80 | 0x20_0000;
    let words = [0xfeed_facf, 0x0100_000c, 0, 2, commands.count, commands.bytes.len() as u32, flags, 0];
    let mut head = words.map(u32::to_le_bytes).concat();
    head.extend(commands.bytes);
    assert!(head.len() as u64 <= HEAD, "the headers have {} bytes", head.len());
    head.resize(HEAD as usize, 0);
    Frame { head, tail: (text, tail), signature }
}

fn name(name: &str) -> [u8; 16] {
    let mut field = [0; 16];
    field[..name.len()].copy_from_slice(name.as_bytes());
    field
}

/// The load commands of a file.
#[derive(Default)]
struct Commands {
    bytes: Vec<u8>,
    count: u32,
}

impl Commands {
    fn add(&mut self, kind: u32, rest: &[u8]) {
        let len = (8 + rest.len()).next_multiple_of(8);
        let end = self.bytes.len() + len;
        self.bytes.extend([kind, len as u32].map(u32::to_le_bytes).concat());
        self.bytes.extend(rest);
        self.bytes.resize(end, 0);
        self.count += 1;
    }

    fn words(&mut self, kind: u32, words: &[u32]) {
        self.add(kind, &words.iter().flat_map(|word| word.to_le_bytes()).collect::<Vec<u8>>());
    }

    /// A command that ends with a text. The first of `words` is the place of the text in the command.
    fn text(&mut self, kind: u32, words: &[u32], text: &str) {
        let mut rest: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        rest.extend(text.as_bytes());
        rest.push(0);
        self.add(kind, &rest);
    }

    /// A segment with its address, its size in memory, its place in the file and its size there, what is allowed with
    /// it (1 is to read, 4 to execute), and at most one section.
    fn segment(&mut self, title: &str, range: [u64; 4], allowed: u32, section: &[u8]) {
        let mut rest = name(title).to_vec();
        rest.extend(range.map(u64::to_le_bytes).concat());
        rest.extend([allowed, allowed, u32::from(!section.is_empty()), 0].map(u32::to_le_bytes).concat());
        rest.extend(section);
        self.add(0x19, &rest); // LC_SEGMENT_64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_commands_fill_the_length_they_state() {
        let Frame { head, tail, signature } = frame("tool", [7; 16], BASE + HEAD, BASE + HEAD + 40_000);
        let word = |at: usize| u32::from_le_bytes(head[at..at + 4].try_into().unwrap()) as usize;
        let (count, len) = (word(16), word(20));
        let mut at = 32;
        for _ in 0..count {
            assert!(word(at + 4) >= 8 && word(at + 4) % 8 == 0, "command {:#x} at {at}", word(at));
            at += word(at + 4);
        }
        assert_eq!(at, 32 + len);
        assert!(head[at..].iter().all(|byte| *byte == 0));
        assert_eq!((tail.0, tail.1.len()), (3 * PAGE, 48));
        assert_eq!(signature.at % 16, 0);
    }
}
