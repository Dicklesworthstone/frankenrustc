//! Debug information: the line of the source that each instruction comes from, and which functions were inlined where.
//!
//! Backtraces, breakpoints and single steps need no more than that. Variables and types are missing. The form is DWARF 4,
//! which rustc also writes for Linux. All functions of an object file are in one compilation unit.

use std::collections::HashMap;
use std::collections::hash_map::Entry;

use frc_export::*;

use crate::is_apart;
use crate::program::{Program, Shown};
use crate::unwind::{Frame, uleb};

/// The code from here to the next row comes from this place.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    pub at: u32,
    pub span: SpanId,
    pub scope: Scope,
}

/// What a field points to that the linker fills in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum To {
    /// Has eight bytes, all others have four.
    Code(u32),
    Text(u32),
    Ranges(u32),
    Lines,
    Kinds,
}

/// The contents of the five sections, and the places of the fields in three of them.
pub struct Sections {
    pub info: Vec<u8>,
    pub info_fields: Vec<(u32, To)>,
    pub lines: Vec<u8>,
    pub lines_fields: Vec<(u32, To)>,
    pub ranges: Vec<u8>,
    pub ranges_fields: Vec<(u32, To)>,
    pub texts: Vec<u8>,
    pub kinds: Vec<u8>,
}

/// The descriptions of functions, in the order of their code. Those in a section of their own come after all others.
pub struct Debug {
    info: Vec<u8>,
    fields: Vec<(u32, To)>,
    ranges: Vec<u8>,
    ranges_fields: Vec<(u32, To)>,
    /// Where the functions with a section of their own are, and their sizes.
    apart: Vec<(u32, u32)>,
    texts: Vec<u8>,
    /// Where the symbols and names of functions are in `texts`.
    symbols: HashMap<StrId, u32>,
    items: HashMap<DefId, u32>,
    /// The entries of the functions that were inlined, by symbol.
    inlined: HashMap<StrId, u32>,
    lines: Lines,
    files: Vec<FileId>,
    by_file: HashMap<FileId, u32>,
    calls: Calls,
}

/// The line program, and what it has set so far.
#[derive(Default)]
struct Lines {
    program: Vec<u8>,
    /// Where it has addresses, and which.
    addresses: Vec<(u32, u32)>,
    address: u32,
    file: u32,
    line: u32,
    column: u32,
}

/// The inlined calls of one function. Each goes by the scope of its code.
#[derive(Default)]
struct Calls {
    /// For each scope the innermost call that it belongs to.
    around: Vec<Option<Scope>>,
    /// The code of each call, with everything that was inlined further into it.
    pieces: Vec<(Scope, u32, u32)>,
    /// The call around each call, the call, and its range in `pieces`. In this order.
    tree: Vec<(Option<Scope>, Scope, usize, usize)>,
}

const UNIT: u8 = 1;
/// A unit that is not in one piece.
const UNIT_IN_PIECES: u8 = 11;
const INLINED_FUNCTION: u8 = 2;
/// Without and with inlined calls. The second pair is for the main function.
const FUNCTION: [[u8; 2]; 2] = [[3, 4], [5, 6]];
/// The same, for a call in one piece and for one in several.
const CALL: [[u8; 2]; 2] = [[7, 8], [9, 10]];

/// An attribute and the form of its value.
type Attribute = [u8; 2];
const NAME: Attribute = [0x03, 0x0E];
const SYMBOL: Attribute = [0x6E, 0x0E];
const MAKER: Attribute = [0x25, 0x0E];
const FOLDER: Attribute = [0x1B, 0x0E];
const LANGUAGE: Attribute = [0x13, 0x05];
const LINES: Attribute = [0x10, 0x17];
const START: Attribute = [0x11, 0x01];
const SIZE: Attribute = [0x12, 0x06];
const PIECES: Attribute = [0x55, 0x17];
const FILE: Attribute = [0x3A, 0x0F];
const LINE: Attribute = [0x3B, 0x0F];
const IS_INLINED: Attribute = [0x20, 0x0B];
/// Has no value.
const IS_MAIN: Attribute = [0x6A, 0x19];
const OF: Attribute = [0x31, 0x13];
const CALL_FILE: Attribute = [0x58, 0x0F];
const CALL_LINE: Attribute = [0x59, 0x0F];
const CALL_COLUMN: Attribute = [0x57, 0x0F];

/// The contents of `.debug_abbrev`: what the entries of each kind consist of.
fn kinds() -> Vec<u8> {
    let (unit, function, call) = (0x11, 0x2E, 0x1D);
    let main = [START, SIZE, SYMBOL, NAME, FILE, LINE, IS_MAIN];
    let whole = [OF, START, SIZE, CALL_FILE, CALL_LINE, CALL_COLUMN];
    let pieces = [OF, PIECES, CALL_FILE, CALL_LINE, CALL_COLUMN];
    let all: [(u8, u8, bool, &[Attribute]); 11] = [
        (UNIT, unit, true, &[MAKER, LANGUAGE, NAME, LINES, FOLDER, START, SIZE]),
        (UNIT_IN_PIECES, unit, true, &[MAKER, LANGUAGE, NAME, LINES, FOLDER, START, PIECES]),
        (INLINED_FUNCTION, function, false, &[SYMBOL, NAME, IS_INLINED]),
        (FUNCTION[0][0], function, false, &main[..6]),
        (FUNCTION[0][1], function, true, &main[..6]),
        (FUNCTION[1][0], function, false, &main),
        (FUNCTION[1][1], function, true, &main),
        (CALL[0][0], call, false, &whole),
        (CALL[0][1], call, true, &whole),
        (CALL[1][0], call, false, &pieces),
        (CALL[1][1], call, true, &pieces),
    ];
    let mut out = Vec::new();
    for (kind, tag, has_children, attributes) in all {
        out.extend([kind, tag, u8::from(has_children)]);
        out.extend(attributes.as_flattened());
        out.extend([0, 0]);
    }
    out.push(0);
    out
}

/// The place of the unit's kind in `info`.
const UNIT_KIND: usize = 11;
/// The place of the unit's size in `info`, or of the number of its ranges.
const UNIT_SIZE: usize = 38;

impl Debug {
    pub fn new(p: &Program<'_>, about: &frc_export::Debug) -> Debug {
        let mut new = Debug {
            info: Vec::new(),
            fields: Vec::new(),
            ranges: Vec::new(),
            ranges_fields: Vec::new(),
            apart: Vec::new(),
            texts: vec![0],
            symbols: HashMap::new(),
            items: HashMap::new(),
            inlined: HashMap::new(),
            lines: Lines::default(),
            files: Vec::new(),
            by_file: HashMap::new(),
            calls: Calls::default(),
        };
        new.lines.begin(0);
        // The length comes at the end.
        new.info.extend([0, 0, 0, 0, 4, 0]);
        new.field(To::Kinds);
        new.info.push(8);
        debug_assert_eq!(new.info.len(), UNIT_KIND);
        new.info.push(UNIT);
        // gdb trusts the line table to say where the arguments are in place only if the compiler's name starts like this.
        // rustc has the same reason to call itself `clang`.
        let maker = new.text(&format!("clang LLVM (rustc version {}, code from frc-reflex)", p.str(p.meta.rustc)));
        new.field(maker);
        new.info.extend([0x1C, 0]); // Rust
        let name = new.text(&format!("{}@frc", p.str(about.source)));
        new.field(name);
        new.field(To::Lines);
        let folder = new.text(p.str(about.folder));
        new.field(folder);
        new.field(To::Code(0));
        debug_assert_eq!(new.info.len(), UNIT_SIZE);
        new.info.extend([0; 4]);
        new
    }

    fn field(&mut self, to: To) {
        self.fields.push((self.info.len() as u32, to));
        self.info.extend_from_slice(if matches!(to, To::Code(_)) { &[0; 8] } else { &[0; 4] });
    }

    fn text(&mut self, text: &str) -> To {
        let at = self.texts.len() as u32;
        self.texts.extend(text.bytes().chain([0]));
        To::Text(at)
    }

    /// The symbol and the name of a function.
    fn names(&mut self, p: &Program<'_>, symbol: StrId, def: DefId) {
        let symbol = match self.symbols.get(&symbol) {
            Some(at) => To::Text(*at),
            None => {
                self.symbols.insert(symbol, self.texts.len() as u32);
                self.text(p.symbol(symbol))
            }
        };
        self.field(symbol);
        let name = match self.items.get(&def) {
            Some(at) => To::Text(*at),
            None => {
                self.items.insert(def, self.texts.len() as u32);
                self.text(&p.path(def))
            }
        };
        self.field(name);
    }

    /// The number of a file, from 1.
    fn file(&mut self, id: FileId) -> u32 {
        match self.by_file.entry(id) {
            Entry::Occupied(found) => *found.get(),
            Entry::Vacant(free) => {
                self.files.push(id);
                *free.insert(self.files.len() as u32)
            }
        }
    }

    /// Describes the next function. The first row stands for its prologue.
    pub fn function(&mut self, p: &Program<'_>, inst: InstId, frame: &Frame, rows: &[Row]) {
        let instance = &p.instances[inst.index()];
        if is_apart(p, inst) {
            // The code before the first one is all in one section.
            self.lines.end(self.apart.last().map_or(frame.start, |(start, size)| start + size));
            self.lines.begin(frame.start);
            self.apart.push((frame.start, frame.size));
        }
        let Some(filled) = &instance.filled else { return };
        // Whoever made the code has read the body before.
        let Ok(Some(body)) = &p.body(filled.body) else { return };
        for (index, row) in rows.iter().enumerate() {
            let shown = p.shown(row.span, body.span);
            let file = shown.file.map_or(self.lines.file, |file| self.file(file));
            self.lines.row(frame.start + row.at, file, shown, index == 1);
        }
        self.find_calls(body, frame, rows);
        let calls = std::mem::take(&mut self.calls);
        for (_, call, ..) in &calls.tree {
            let Some((symbol, def)) = inlined(body, filled, *call) else { continue };
            if !self.inlined.contains_key(&symbol) {
                self.inlined.insert(symbol, self.info.len() as u32);
                self.info.push(INLINED_FUNCTION);
                self.names(p, symbol, def);
                self.info.push(1);
            }
        }
        let is_main = p.meta.entry.as_ref().is_some_and(|entry| entry.main == inst);
        self.info.push(FUNCTION[usize::from(is_main)][usize::from(!calls.tree.is_empty())]);
        self.field(To::Code(frame.start));
        self.info.extend(frame.size.to_le_bytes());
        self.names(p, instance.symbol.unwrap_or(StrId(0)), instance.code.def());
        let shown = p.shown(body.span, body.span);
        let file = shown.file.map_or(0, |file| self.file(file));
        uleb(file, &mut self.info);
        uleb(shown.line, &mut self.info);
        if !calls.tree.is_empty() {
            self.calls_in(p, body, filled, &calls, None);
        }
        self.calls = calls;
    }

    /// Finds out which code comes from inlined calls, and how these are nested.
    fn find_calls(&mut self, body: &Body, frame: &Frame, rows: &[Row]) {
        let Calls { around, pieces, tree } = &mut self.calls;
        around.clear();
        pieces.clear();
        tree.clear();
        if body.scopes.iter().all(|scope| scope.inlined.is_none()) {
            return;
        }
        let outside = |around: &[Option<Scope>], scope: Scope| {
            let parent = body.scopes.get(scope.index())?.parent?;
            around.get(parent.index()).copied().flatten()
        };
        for (scope, data) in (0..).map(Scope).zip(&body.scopes) {
            // The scopes around this one come before it.
            let call = if data.inlined.is_some() { Some(scope) } else { outside(around, scope) };
            around.push(call);
        }
        let ends = rows.iter().skip(1).map(|row| row.at).chain([frame.size]);
        for (row, end) in rows.iter().zip(ends) {
            let mut call = around.get(row.scope.index()).copied().flatten();
            while let Some(scope) = call {
                pieces.push((scope, frame.start + row.at, frame.start + end));
                call = outside(around, scope);
            }
        }
        pieces.sort_unstable();
        pieces.dedup_by(|next, last| {
            let continues = (last.0, last.2) == (next.0, next.1);
            if continues {
                last.2 = next.2;
            }
            continues
        });
        for (index, (call, ..)) in pieces.iter().enumerate() {
            match tree.last_mut() {
                Some((_, last, _, end)) if last == call => *end = index + 1,
                _ => tree.push((outside(around, *call), *call, index, index + 1)),
            }
        }
        tree.sort_unstable();
    }

    /// Writes the calls that were inlined directly into this one, or into the function itself.
    fn calls_in(&mut self, p: &Program<'_>, body: &Body, filled: &Filled, calls: &Calls, call: Option<Scope>) {
        let inside = |call: Option<Scope>| {
            let start = calls.tree.partition_point(|(around, ..)| *around < call);
            calls.tree[start..].iter().take_while(move |(around, ..)| *around == call)
        };
        for (_, call, start, end) in inside(call) {
            let of = inlined(body, filled, *call).and_then(|(symbol, _)| self.inlined.get(&symbol));
            let (Some(of), Some(data)) = (of.copied(), body.scopes[call.index()].inlined) else { continue };
            let pieces = &calls.pieces[*start..*end];
            let has_calls = inside(Some(*call)).next().is_some();
            self.info.push(CALL[usize::from(pieces.len() > 1)][usize::from(has_calls)]);
            self.info.extend(of.to_le_bytes());
            if let [(_, start, end)] = pieces {
                self.field(To::Code(*start));
                self.info.extend((end - start).to_le_bytes());
            } else {
                self.field(To::Ranges(self.ranges.len() as u32));
                let base = self.apart.last().copied().map_or(0, |(start, _)| self.count_from(start));
                for (_, start, end) in pieces {
                    self.range(start - base, end - base);
                }
                self.range(0, 0);
            }
            let shown = p.shown(data.call, body.span);
            let file = shown.file.map_or(0, |file| self.file(file));
            for number in [file, shown.line, shown.column] {
                uleb(number, &mut self.info);
            }
            if has_calls {
                self.calls_in(p, body, filled, calls, Some(*call));
            }
        }
        self.info.push(0);
    }

    /// Adds a range to a list. Two zeros end the list.
    fn range(&mut self, start: u32, end: u32) {
        self.ranges.extend(u64::from(start).to_le_bytes());
        self.ranges.extend(u64::from(end).to_le_bytes());
    }

    /// The ranges after this one in the list count from this place, and not from the start of the unit.
    fn count_from(&mut self, start: u32) -> u32 {
        self.ranges.extend([0xFF; 8]);
        self.ranges_fields.push((self.ranges.len() as u32, To::Code(start)));
        self.ranges.extend([0; 8]);
        start
    }

    /// Ends the unit. This is the size of its code without the functions that have a section of their own.
    pub fn finish(mut self, p: &Program<'_>, size: u32) -> Sections {
        self.info.push(0);
        let apart = std::mem::take(&mut self.apart);
        if apart.is_empty() {
            self.info[UNIT_SIZE..][..4].copy_from_slice(&size.to_le_bytes());
        } else {
            self.info[UNIT_KIND] = UNIT_IN_PIECES;
            self.fields.push((UNIT_SIZE as u32, To::Ranges(self.ranges.len() as u32)));
            if size > 0 {
                self.range(0, size);
            }
            for (start, size) in &apart {
                self.count_from(*start);
                self.range(0, *size);
            }
            self.range(0, 0);
        }
        let length = self.info.len() as u32 - 4;
        self.info[..4].copy_from_slice(&length.to_le_bytes());

        self.lines.end(apart.last().map_or(size, |(start, size)| start + size));
        // The lengths come at the end. An instruction can start at every byte, and every row is a place to stop at.
        let mut lines = vec![0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 1, 1];
        lines.extend([LINE_BASE as u8, LINE_RANGE as u8, FIRST_SPECIAL as u8]);
        lines.extend([0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
        // No folders. The names of files count from the folder of the unit.
        lines.push(0);
        for file in &self.files {
            lines.extend(p.files.get(file.index()).map_or("", |file| p.str(file.shown)).bytes().chain([0, 0, 0, 0]));
        }
        lines.push(0);
        let start = lines.len() as u32;
        lines[6..10].copy_from_slice(&(start - 10).to_le_bytes());
        lines.extend(self.lines.program);
        let length = lines.len() as u32 - 4;
        lines[..4].copy_from_slice(&length.to_le_bytes());
        Sections {
            info: self.info,
            info_fields: self.fields,
            lines,
            lines_fields: self.lines.addresses.iter().map(|&(at, to)| (start + at, To::Code(to))).collect(),
            ranges: self.ranges,
            ranges_fields: self.ranges_fields,
            texts: self.texts,
            kinds: kinds(),
        }
    }
}

/// The function whose code an inlined call consists of.
fn inlined(body: &Body, filled: &Filled, call: Scope) -> Option<(StrId, DefId)> {
    let data = body.scopes.get(call.index())?.inlined?;
    match filled.links.get(data.link?.index())? {
        Link::Name { symbol } => Some((*symbol, data.def)),
        _ => None,
    }
}

/// One byte can advance the line by a number from `LINE_BASE` on, out of `LINE_RANGE`, and the address by a few bytes.
const LINE_BASE: i32 = -5;
const LINE_RANGE: i32 = 14;
/// The smallest of these bytes.
const FIRST_SPECIAL: i32 = 13;

impl Lines {
    /// The rows from here on are about the code that starts at this address.
    fn begin(&mut self, start: u32) {
        self.program.extend([0, 9, 2]);
        self.addresses.push((self.program.len() as u32, start));
        self.program.extend([0; 8]);
        (self.address, self.file, self.line, self.column) = (start, 1, 1, 0);
    }

    /// The code ends at this address.
    fn end(&mut self, address: u32) {
        self.advance(address);
        self.program.extend([0, 1, 1]);
    }

    fn advance(&mut self, address: u32) {
        if address != self.address {
            self.program.push(2);
            uleb(address - self.address, &mut self.program);
            self.address = address;
        }
    }

    /// The code from this address on comes from this place. `is_ready` says that the arguments are in place here.
    fn row(&mut self, address: u32, file: u32, to: Shown, is_ready: bool) {
        if file != self.file {
            self.program.push(4);
            uleb(file, &mut self.program);
        }
        if to.column != self.column {
            self.program.push(5);
            uleb(to.column, &mut self.program);
        }
        if is_ready {
            self.program.push(10);
        }
        let mut lines = to.line.wrapping_sub(self.line) as i32;
        if !(LINE_BASE..LINE_BASE + LINE_RANGE).contains(&lines) {
            self.program.push(3);
            sleb(lines, &mut self.program);
            lines = 0;
        }
        // One byte for both steps, if they are small.
        let special =
            |bytes: u32| i64::from(bytes) * i64::from(LINE_RANGE) + i64::from(lines - LINE_BASE + FIRST_SPECIAL);
        if special(address - self.address) > 255 {
            self.advance(address);
        }
        self.program.push(special(address - self.address) as u8);
        (self.address, self.file, self.line, self.column) = (address, file, to.line, to.column);
    }
}

fn sleb(mut number: i32, out: &mut Vec<u8>) {
    // The last byte has to repeat the sign.
    while !(-0x40..0x40).contains(&number) {
        out.push(number as u8 | 0x80);
        number >>= 7;
    }
    out.push(number as u8 & 0x7F);
}

#[test]
fn signed_numbers_repeat_the_sign() {
    let all: [(i32, &[u8]); 6] =
        [(2, &[2]), (-2, &[0x7E]), (127, &[0xFF, 0]), (-127, &[0x81, 0x7F]), (128, &[0x80, 1]), (-129, &[0xFF, 0x7E])];
    for (number, bytes) in all {
        let mut out = Vec::new();
        sleb(number, &mut out);
        assert_eq!(out, bytes, "{number}");
    }
}
