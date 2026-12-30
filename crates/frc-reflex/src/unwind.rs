//! What an unwinder reads: how to leave each frame, and what a panic finds in a function on its way out.
//!
//! Both have the usual form on ELF systems: call frame information in `.eh_frame`, and tables for the personality function
//! in `.gcc_except_table`. rustc's personality looks up the address of the call. If the table names a landing pad there,
//! control goes to it with the exception in the first result register, and if it names none, the search goes on in the
//! caller. A call that the table does not mention must not unwind, and ends the program.

use frc_export::{Block, InstId};

use crate::object::Target;

/// What a landing pad is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Landing {
    /// Runs this block, which drops what is left and resumes.
    Cleanup(Block),
    /// Calls this function, which ends the program, because no panic may pass here.
    Stop(InstId),
    /// Ends the panic: the intrinsic `catch_unwind`.
    Catch,
}

#[derive(Clone, Copy, Debug)]
pub struct Pad {
    pub landing: Landing,
    /// Its place, from the start of the function. A pad has code before it, so its place is never 0.
    pub at: u32,
}

/// A stretch of code with calls that may unwind.
#[derive(Clone, Copy, Debug)]
pub struct Site {
    pub start: u32,
    pub end: u32,
    /// Without a pad, the panic goes on to the caller.
    pub pad: Option<u32>,
}

const OMITTED: u8 = 0xFF;
const ULEB128: u8 = 0x01;
/// Four bytes, counted from their own place.
const RELATIVE: u8 = 0x1B;
/// The same, but there is only the address of what is meant.
const INDIRECT: u8 = 0x9B;

/// What an unwinder does when it finds a landing pad.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Action {
    /// It goes on with the search for somebody who catches the panic, and comes back here once that is found.
    Cleans,
    /// The panic is caught here.
    Catches,
    /// The search ends here as well, because the program does.
    Stops,
}

/// A stretch of code with calls that may unwind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Call {
    pub start: u32,
    pub end: u32,
    /// The place of the landing pad. Without one, the panic goes on to the caller.
    pub pad: Option<(u32, Action)>,
}

/// Appends the table of one function. `sites` are in the order of the code.
pub fn table(sites: &[Site], pads: &[Pad], out: &mut Vec<u8>) {
    let call = |&Site { start, end, pad }: &Site| {
        let pad = pad.map(|pad| pads[pad as usize]).map(|Pad { landing, at }| match landing {
            Landing::Cleanup(_) => (at, Action::Cleans),
            Landing::Catch => (at, Action::Catches),
            Landing::Stop(_) => (at, Action::Stops),
        });
        Call { start, end, pad }
    };
    calls(sites.iter().map(call), out);
}

/// The same for calls that know their landing pads, also in the order of the code.
pub fn calls(all: impl Iterator<Item = Call>, out: &mut Vec<u8>) {
    let mut calls = Vec::with_capacity(8 * all.size_hint().0);
    for Call { start, end, pad } in all {
        let (pad, action) = match pad {
            None => (0, 0),
            Some((at, Action::Cleans)) => (at, 0),
            Some((at, Action::Catches)) => (at, 1),
            Some((at, Action::Stops)) => (at, 3),
        };
        for number in [start, end - start, pad, action] {
            uleb(number, &mut calls);
        }
    }
    // Pads count from the start of the function, and there is no table of types.
    out.extend([OMITTED, OMITTED, ULEB128]);
    uleb(calls.len() as u32, out);
    out.extend(calls);
    // The actions, by the place of their first byte, from 1: catch everything, and let nothing pass. None has a successor.
    out.extend([1, 0, 0x7F, 0]);
}

/// A function as `.eh_frame` describes it.
#[derive(Clone, Copy, Default, Debug)]
pub struct Frame {
    /// Its place in the section with the code.
    pub start: u32,
    pub size: u32,
    /// See [`Machine::above`](crate::machine::Machine::above).
    pub above: u32,
    /// Where its table starts, if it has one.
    pub table: Option<u32>,
    /// What it saves besides the frame pointer.
    pub saved: Option<Saved>,
}

/// Registers of the caller that a function uses, and where it keeps what was in them. So far only on x86-64.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Saved {
    /// Their numbers, as bits. DWARF has the same numbers for those that a function has to give back.
    pub registers: u16,
    /// How far below the frame pointer the one with the lowest number is, a multiple of 8. The others follow, each one 8
    /// bytes further down.
    pub below: u32,
    /// The place in the function where all of them have been saved.
    pub at: u32,
}

/// What a field of `.eh_frame` points to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum To {
    Code,
    Table,
    /// Memory that holds the address of the personality function.
    Personality,
}

/// The bytes of `.eh_frame`, and the place, target and offset of its fields for the linker.
pub fn frames(target: Target, all: &[Frame]) -> (Vec<u8>, Vec<(u32, To, u32)>) {
    let (mut out, mut fields) = (Vec::with_capacity(32 * all.len()), Vec::with_capacity(2 * all.len()));
    // Two kinds of functions: without a table and with one.
    let mut kinds = [None; 2];
    for frame in all {
        let kind = usize::from(frame.table.is_some());
        let common = match kinds[kind] {
            Some(at) => at,
            None => {
                let at = common(target, frame.table.is_some(), &mut out, &mut fields);
                *kinds[kind].insert(at)
            }
        };
        let start = open(&mut out);
        out.extend((start + 4 - common).to_le_bytes());
        fields.push((out.len() as u32, To::Code, frame.start));
        out.extend([0; 4]);
        out.extend(frame.size.to_le_bytes());
        match frame.table {
            Some(table) => {
                out.push(4);
                fields.push((out.len() as u32, To::Table, table));
                out.extend([0; 4]);
            }
            None => out.push(0),
        }
        prologue(target, frame.above, &mut out);
        if let Some(saved) = frame.saved {
            registers(saved, &mut out);
        }
        close(start, &mut out);
    }
    (out, fields)
}

/// What many functions have in common: how a frame looks at the first instruction.
fn common(target: Target, tables: bool, out: &mut Vec<u8>, fields: &mut Vec<(u32, To, u32)>) -> u32 {
    let start = open(out);
    out.extend([0; 4]);
    out.push(1);
    out.extend_from_slice(if tables { b"zPLR\0" } else { b"zR\0" });
    let (step, returns) = match target {
        Target::X64 => (1, 16),
        Target::A64 => (4, 30),
    };
    // Registers are saved at multiples of -8.
    out.extend([step, 0x78, returns]);
    if tables {
        out.extend([7, INDIRECT]);
        fields.push((out.len() as u32, To::Personality, 0));
        out.extend([0, 0, 0, 0, RELATIVE, RELATIVE]);
    } else {
        out.extend([1, RELATIVE]);
    }
    match target {
        // The caller's frame ends 8 bytes above the stack pointer, below it is the return address.
        Target::X64 => out.extend([CFA, 7, 8, SAVED | 16, 1]),
        Target::A64 => out.extend([CFA, 31, 0]),
    }
    close(start, out);
    start
}

const ADVANCE: u8 = 0x40;
/// The same with a distance of one byte, and of four.
const ADVANCE_1: u8 = 0x02;
const ADVANCE_4: u8 = 0x04;
const SAVED: u8 = 0x80;
const CFA: u8 = 0x0C;
const CFA_REGISTER: u8 = 0x0D;
const CFA_OFFSET: u8 = 0x0E;

/// The changes that [`Machine::prologue`](crate::machine::Machine::prologue) makes.
fn prologue(target: Target, above: u32, out: &mut Vec<u8>) {
    match target {
        // `push rbp` has one byte, `mov rbp, rsp` three.
        Target::X64 => out.extend([ADVANCE | 1, CFA_OFFSET, 16, SAVED | 6, 2, ADVANCE | 3, CFA_REGISTER, 6]),
        // Four instructions, and then `x29` points to the saved pair.
        Target::A64 => {
            out.extend([ADVANCE | 4, CFA, 29]);
            uleb(above, out);
            out.push(SAVED | 29);
            uleb(above / 8, out);
            out.push(SAVED | 30);
            uleb(above / 8 - 1, out);
        }
    }
}

/// Where the caller's registers are, behind the prologue for x86-64.
fn registers(saved: Saved, out: &mut Vec<u8>) {
    // The prologue ends 4 bytes behind the start of the function.
    match saved.at - 4 {
        distance @ ..0x40 => out.push(ADVANCE | distance as u8),
        distance @ ..0x100 => out.extend([ADVANCE_1, distance as u8]),
        distance => {
            out.push(ADVANCE_4);
            out.extend(distance.to_le_bytes());
        }
    }
    // The caller's frame ends 16 bytes above the frame pointer.
    let registers = (0..16).filter(|register| saved.registers & 1 << register != 0);
    for (register, from_end) in registers.zip((16 + saved.below) / 8..) {
        out.push(SAVED | register);
        uleb(from_end, out);
    }
}

/// Starts an entry, whose length comes first.
fn open(out: &mut Vec<u8>) -> u32 {
    let start = out.len() as u32;
    out.extend([0; 4]);
    start
}

/// Fills the entry up with zeros, which do nothing, and writes its length.
fn close(start: u32, out: &mut Vec<u8>) {
    out.resize(out.len().next_multiple_of(8), 0);
    let length = out.len() as u32 - start - 4;
    out[start as usize..][..4].copy_from_slice(&length.to_le_bytes());
}

pub fn uleb(mut number: u32, out: &mut Vec<u8>) {
    while number >= 0x80 {
        out.push(number as u8 | 0x80);
        number >>= 7;
    }
    out.push(number as u8);
}

#[test]
fn numbers_have_seven_bits_per_byte() {
    for (number, bytes) in [(0, &[0u8][..]), (127, &[127]), (128, &[0x80, 1]), (624_485, &[0xE5, 0x8E, 0x26])] {
        let mut out = Vec::new();
        uleb(number, &mut out);
        assert_eq!(out, bytes);
    }
}

#[test]
fn a_table_names_pads_and_actions() {
    let pads = [Landing::Cleanup(Block(3)), Landing::Catch, Landing::Stop(InstId(0))];
    let pads: Vec<Pad> = pads.into_iter().zip([200, 100, 50]).map(|(landing, at)| Pad { landing, at }).collect();
    let sites = [(1, 6, Some(0)), (6, 9, None), (10, 12, Some(1)), (12, 13, Some(2))];
    let sites: Vec<Site> = sites.into_iter().map(|(start, end, pad)| Site { start, end, pad }).collect();
    let mut out = Vec::new();
    table(&sites, &pads, &mut out);
    let calls = [1, 5, 0xC8, 1, 0, 6, 3, 0, 0, 10, 2, 100, 1, 12, 1, 50, 3];
    assert_eq!(out, [&[OMITTED, OMITTED, ULEB128, 17], &calls[..], &[1, 0, 0x7F, 0]].concat());
}

/// However far it is to the place where all registers are saved.
#[test]
fn saved_registers_are_named_with_their_places() {
    let places = [
        (4 + 0x3F, &[ADVANCE | 0x3F][..]),
        (4 + 0x40, &[ADVANCE_1, 0x40]),
        (4 + 0xFF, &[ADVANCE_1, 0xFF]),
        (4 + 0x100, &[ADVANCE_4, 0, 1, 0, 0]),
        (4 + 0x1_2345, &[ADVANCE_4, 0x45, 0x23, 1, 0]),
    ];
    for (at, advance) in places {
        let mut out = Vec::new();
        // `rbx`, `r12` and `r15`, 24, 32 and 40 bytes below the frame pointer, and that is 16 below the end of the frame.
        registers(Saved { registers: 1 << 3 | 1 << 12 | 1 << 15, below: 24, at }, &mut out);
        assert_eq!(out, [advance, &[SAVED | 3, 5, SAVED | 12, 6, SAVED | 15, 7]].concat());
    }
}
