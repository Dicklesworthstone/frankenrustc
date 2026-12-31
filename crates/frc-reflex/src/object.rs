//! Object files in the ELF format, with the functions, statics and constants of one crate.

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};

use frc_export::*;

use crate::debug::{self, Debug};
use crate::machine::{Relocation, RelocationKind, Symbol};
use crate::program::Program;
use crate::unwind::{self, Frame, To};
use crate::{Text, is_apart};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    X64,
    A64,
}

impl Target {
    pub fn of(triple: &str) -> Option<Target> {
        match triple.split('-').next()? {
            "x86_64" => Some(Target::X64),
            "aarch64" => Some(Target::A64),
            _ => None,
        }
    }

    fn machine(self) -> u16 {
        match self {
            Target::X64 => 62,
            Target::A64 => 183,
        }
    }

    /// The relocation for the distance from the field, in four bytes.
    fn relative(self) -> u32 {
        match self {
            Target::X64 => 2,
            Target::A64 => 261,
        }
    }

    /// The relocation for the address itself, in four bytes.
    fn short(self) -> u32 {
        match self {
            Target::X64 => 10,
            Target::A64 => 258,
        }
    }

    /// The relocation for the address itself, in eight bytes.
    fn absolute(self) -> u32 {
        match self {
            Target::X64 => 1,
            Target::A64 => 257,
        }
    }
}

fn number(kind: RelocationKind) -> u32 {
    match kind {
        RelocationKind::X64Call => 4,
        RelocationKind::X64Relative => 2,
        RelocationKind::X64Table => 42,
        RelocationKind::X64ThreadLocal => 23,
        RelocationKind::X64ThreadLocalTable => 22,
        RelocationKind::X64ThreadLocalFinder => 34,
        RelocationKind::X64ThreadLocalFind => 35,
        RelocationKind::A64Call => 283,
        RelocationKind::A64Page => 275,
        RelocationKind::A64PageOffset => 277,
        RelocationKind::A64TablePage => 311,
        RelocationKind::A64TablePageOffset => 312,
        RelocationKind::A64ThreadLocalHigh => 549,
        RelocationKind::A64ThreadLocalLow => 551,
        RelocationKind::A64ThreadLocalTablePage => 541,
        RelocationKind::A64ThreadLocalTableOffset => 542,
        RelocationKind::A64ThreadLocalFinderPage => 562,
        RelocationKind::A64ThreadLocalFinderLoad => 563,
        RelocationKind::A64ThreadLocalFinderAdd => 564,
        RelocationKind::A64ThreadLocalFind => 569,
    }
}

const PROGBITS: u32 = 1;
const SYMTAB: u32 = 2;
const STRTAB: u32 = 3;
const RELA: u32 = 4;
const WRITE: u64 = 1;
const ALLOC: u64 = 2;
const EXECUTE: u64 = 4;
/// Texts that end with a zero. The linker keeps only one of each.
const TEXTS: u64 = 0x30;
const TLS: u64 = 0x400;
/// The linker keeps it even if nothing refers to it. Only GNU's variant of the format knows this flag.
const RETAIN: u64 = 0x20_0000;

#[derive(Default)]
struct Section {
    name: String,
    flags: u64,
    align: u64,
    data: Vec<u8>,
    /// Place, type, symbol and addend.
    relocations: Vec<(u64, u32, u32, i64)>,
}

impl Section {
    /// The end of the section, where something with this alignment goes next. The section itself is aligned no more than
    /// its contents, because some sections are lists that the linker puts together from all files without gaps.
    fn end(&mut self, align: u64) -> usize {
        self.align = self.align.max(align);
        let end = self.data.len().next_multiple_of(align as usize);
        self.data.resize(end, 0);
        end
    }

    fn kind(&self) -> u32 {
        match self.name.split('.').nth(1) {
            Some("init_array") => 14,
            Some("fini_array") => 15,
            Some("preinit_array") => 16,
            Some("note") => 7,
            _ => PROGBITS,
        }
    }
}

const LOCAL: u8 = 0;
const GLOBAL: u8 = 1;
const WEAK: u8 = 2;

#[derive(Default)]
struct Name {
    name: String,
    /// The section and place where it is defined, if here.
    at: Option<(u16, u64)>,
    size: u64,
    binding: u8,
    visibility: u8,
    function: bool,
    thread_local: bool,
    /// It stands for a whole section.
    section: bool,
}

struct Writer<'p> {
    p: &'p Program<'p>,
    target: Target,
    sections: Vec<Section>,
    by_name: HashMap<(String, u64), u16>,
    names: Vec<Name>,
    symbols: HashMap<Symbol, u32>,
    /// Memory that something points to and that has no place yet.
    waiting: Vec<(Symbol, u32)>,
    equal: Equal<'p>,
    /// The names of source files that have a place, each with a zero at its end.
    files: HashMap<StrId, u32>,
}

impl<'p> Writer<'p> {
    fn new(p: &'p Program<'p>, target: Target) -> Self {
        Writer {
            p,
            target,
            sections: Vec::new(),
            by_name: HashMap::new(),
            names: Vec::new(),
            symbols: HashMap::new(),
            waiting: Vec::new(),
            equal: Equal::new(&p.export, &p.allocs),
            files: HashMap::new(),
        }
    }

    fn section(&mut self, name: &str, flags: u64) -> u16 {
        match self.by_name.entry((name.to_string(), flags)) {
            Entry::Occupied(found) => *found.get(),
            Entry::Vacant(free) => {
                let (data, relocations) = (Vec::new(), Vec::new());
                self.sections.push(Section { name: name.to_string(), flags, align: 1, data, relocations });
                *free.insert(self.sections.len() as u16 - 1)
            }
        }
    }

    fn symbol(&mut self, symbol: Symbol) -> u32 {
        let symbol = match symbol {
            Symbol::Memory(alloc) => Symbol::Memory(self.equal.find(alloc)),
            other => other,
        };
        if let Some(found) = self.symbols.get(&symbol) {
            return *found;
        }
        let id = self.names.len() as u32;
        let mut new = Name { binding: GLOBAL, ..Name::default() };
        match symbol {
            Symbol::Function(inst) => {
                new.name = self.p.instances[inst.index()].symbol.map_or("", |name| self.p.str(name)).to_string();
            }
            Symbol::Static(def) => match self.p.statics.get(&def) {
                Some(Static { memory: None, linkage: Some(_), .. }) => {
                    new.binding = LOCAL;
                    self.waiting.push((symbol, id));
                }
                Some(found) => {
                    new.name = self.p.str(found.symbol).to_string();
                    new.thread_local = found.thread_local;
                }
                None => {}
            },
            Symbol::Named(name) => new.name = self.p.str(name).to_string(),
            Symbol::Runtime(name) => new.name = name.to_string(),
            Symbol::Memory(_) | Symbol::Caller(_) => {
                new.binding = LOCAL;
                self.waiting.push((symbol, id));
            }
        }
        // For LLVM this says that the name is complete.
        if let Some(plain) = new.name.strip_prefix('\u{1}') {
            new.name = plain.to_string();
        }
        self.names.push(new);
        self.symbols.insert(symbol, id);
        id
    }

    fn define(&mut self, id: u32, section: u16, at: u64, size: u64) {
        let name = &mut self.names[id as usize];
        (name.at, name.size) = (Some((section, at)), size);
    }

    /// Appends the bytes of an allocation to a section. Returns where they start and how many there are.
    fn memory(&mut self, alloc: &'p Alloc, section: u16) -> (u64, u64) {
        let Alloc::Memory { data, align, pointers, .. } = alloc else { return (0, 0) };
        let bytes = self.p.export.bytes(*data).unwrap_or(&[]);
        let target = &mut self.sections[usize::from(section)];
        let start = target.end(*align);
        target.data.extend_from_slice(bytes);
        for Pointer { at, to } in pointers {
            let mut offset = [0; 8];
            offset.copy_from_slice(&bytes[*at as usize..][..8]);
            let symbol = match self.p.allocs[to.index()] {
                // Memory without a single byte is nowhere. `rustc` takes its alignment for the address, and programs can
                // see that.
                Alloc::Memory { data: Bytes { len: 0, .. }, align, .. } => {
                    let number = u64::from_le_bytes(offset).wrapping_add(align).to_le_bytes();
                    let data = &mut self.sections[usize::from(section)].data;
                    data[start + *at as usize..][..8].copy_from_slice(&number);
                    continue;
                }
                Alloc::Memory { .. } => Symbol::Memory(*to),
                Alloc::Vtable { memory, .. } => Symbol::Memory(memory),
                Alloc::Function { inst } => Symbol::Function(inst),
                Alloc::Static { def } => Symbol::Static(def),
                // Only its number counts, and that is there already.
                Alloc::TypeId { .. } => continue,
            };
            let id = self.symbol(symbol);
            let one = (start as u64 + at, self.target.absolute(), id, i64::from_le_bytes(offset));
            self.sections[usize::from(section)].relocations.push(one);
        }
        (start as u64, bytes.len() as u64)
    }

    fn statics(&mut self, needed: Option<&HashSet<DefId>>) {
        let p = self.p;
        let is_needed = |one: &&Static| one.memory.is_some() && needed.is_none_or(|needed| needed.contains(&one.def));
        let mut all: Vec<&Static> = p.statics.values().filter(is_needed).collect();
        all.sort_by_key(|one| one.def);
        for one in all {
            let Some(alloc) = one.memory.map(|id| &p.allocs[id.index()]) else { continue };
            let changes = one.mutable || matches!(alloc, Alloc::Memory { mutable: true, .. });
            // `#[used(compiler)]`, which is unstable, asks for less and gets the same.
            let flags = if one.used { ALLOC | WRITE | RETAIN } else { ALLOC | WRITE };
            let section = match one.section {
                Some(name) => self.section(p.str(name), flags),
                None if one.thread_local => self.section(".tdata", flags | TLS),
                None if changes => self.section(".data", flags),
                None => self.section(".data.rel.ro", flags),
            };
            let (at, size) = self.memory(alloc, section);
            let id = self.symbol(Symbol::Static(one.def));
            self.define(id, section, at, size);
        }
    }

    /// The `Location` of a call: name of the file, line and column.
    fn caller(&mut self, span: SpanId, id: u32) {
        let (Some(at), Some(ty)) = (self.p.callers.get(&span), self.p.meta.location) else { return };
        let Some(Layout { size, shape: Shape::Struct { fields }, .. }) = self.p.layout(ty) else { return };
        let [file, line, column, ..] = fields[..] else { return };
        let name = self.p.str(at.file);
        let text = match self.files.get(&at.file) {
            Some(found) => *found,
            None => {
                let texts = self.section(".rodata", ALLOC);
                let start = self.sections[usize::from(texts)].data.len() as u64;
                // `Location::file_as_c_str` counts on the zero.
                self.sections[usize::from(texts)].data.extend(name.bytes().chain([0]));
                let text = self.names.len() as u32;
                self.names.push(Name { at: Some((texts, start)), size: name.len() as u64, ..Name::default() });
                self.files.insert(at.file, text);
                text
            }
        };
        let section = self.section(".data.rel.ro", ALLOC | WRITE);
        let kind = self.target.absolute();
        let target = &mut self.sections[usize::from(section)];
        let start = target.end(8);
        target.data.resize(start + *size as usize, 0);
        let mut put = |offset: u64, bytes: &[u8]| {
            target.data[start + offset as usize..][..bytes.len()].copy_from_slice(bytes);
        };
        put(file.offset + 8, &(name.len() as u64).to_le_bytes());
        put(line.offset, &at.line.to_le_bytes());
        put(column.offset, &at.column.to_le_bytes());
        target.relocations.push((start as u64 + file.offset, kind, text, 0));
        self.define(id, section, start as u64, *size);
    }

    /// Who sees the functions and statics that are defined here, as rustc decided it. Every crate has its own copy of a
    /// small function under the same name, so most of them stay private. If another object file has the rest of this
    /// crate, it needs these too.
    fn bind(&mut self, shared: bool) -> Result<(), Fault> {
        for unit in self.p.export.table::<Unit>().iter() {
            for one in unit?.items {
                let symbol = match one.item {
                    Item::Fn { inst } => Symbol::Function(inst),
                    Item::Static { def } => Symbol::Static(def),
                    Item::Asm { .. } => continue,
                };
                let Some(id) = self.symbols.get(&symbol) else { continue };
                let name = &mut self.names[*id as usize];
                if name.at.is_none() {
                    continue; // it was left out
                }
                if one.linkage == Linkage::AvailableExternally {
                    name.at = None; // a copy to inline from, which another file defines
                    continue;
                }
                name.binding = match one.linkage {
                    Linkage::External | Linkage::AvailableExternally => GLOBAL,
                    Linkage::LinkOnceAny | Linkage::LinkOnceOdr => WEAK,
                    Linkage::WeakAny | Linkage::WeakOdr | Linkage::ExternalWeak => WEAK,
                    Linkage::Internal if shared => WEAK,
                    Linkage::Internal => LOCAL,
                };
                name.visibility = match one.visibility {
                    _ if name.binding == LOCAL => 0,
                    _ if one.linkage == Linkage::Internal => 2,
                    Visibility::Default => 0,
                    Visibility::Hidden => 2,
                    Visibility::Protected => 3,
                };
            }
        }
        Ok(())
    }

    /// Stands for the start of a section.
    fn start(&mut self, section: u16) -> u32 {
        self.names.push(Name { at: Some((section, 0)), section: true, ..Name::default() });
        self.names.len() as u32 - 1
    }

    /// Tells an unwinder about all functions.
    fn frames(&mut self, pieces: &Pieces, tables: &[u8], all: &[Frame]) {
        let (mut table, mut personality) = (0, 0);
        if let (false, Some(name)) = (tables.is_empty(), self.p.meta.personality) {
            let section = self.section(".gcc_except_table", ALLOC);
            let sites = &mut self.sections[usize::from(section)];
            (sites.align, sites.data) = (4, tables.to_vec());
            table = self.start(section);
            // The function may be in another library, so its address waits in memory.
            let to = self.symbol(Symbol::Named(name));
            let section = self.section(".data.rel.ro", ALLOC | WRITE);
            let cells = &mut self.sections[usize::from(section)];
            let at = cells.end(8);
            cells.data.resize(at + 8, 0);
            let kind = self.target.absolute();
            self.sections[usize::from(section)].relocations.push((at as u64, kind, to, 0));
            personality = self.names.len() as u32;
            self.names.push(Name { at: Some((section, at as u64)), size: 8, ..Name::default() });
        }
        let (bytes, fields) = unwind::frames(self.target, all);
        let kind = self.target.relative();
        let section = self.section(".eh_frame", ALLOC);
        let section = &mut self.sections[usize::from(section)];
        (section.data, section.align) = (bytes, 8);
        section.relocations.extend(fields.into_iter().map(|(at, to, offset)| {
            let (symbol, offset) = match to {
                To::Code => pieces.named(offset),
                To::Table => (table, offset.into()),
                To::Personality => (personality, offset.into()),
            };
            (at.into(), kind, symbol, offset)
        }));
    }

    /// Tells debuggers where the code comes from. All of it that is in `.text` has this size.
    fn debug(&mut self, pieces: &Pieces, size: u32, debug: Debug) {
        let parts = debug.finish(self.p, size);
        let mut add = |name: &str, flags: u64, data: Vec<u8>| {
            let section = self.section(name, flags);
            self.sections[usize::from(section)].data = data;
            (section, self.start(section))
        };
        let (info, _) = add(".debug_info", 0, parts.info);
        let (lines, to_lines) = add(".debug_line", 0, parts.lines);
        let (_, to_kinds) = add(".debug_abbrev", 0, parts.kinds);
        let (ranges, to_ranges) = add(".debug_ranges", 0, parts.ranges);
        let (_, to_texts) = add(".debug_str", TEXTS, parts.texts);
        let (short, long) = (self.target.short(), self.target.absolute());
        let fields = [(info, parts.info_fields), (lines, parts.lines_fields), (ranges, parts.ranges_fields)];
        for (section, fields) in fields {
            self.sections[usize::from(section)].relocations.extend(fields.into_iter().map(|(at, to)| {
                let (kind, (symbol, offset)) = match to {
                    debug::To::Code(offset) => (long, pieces.named(offset)),
                    debug::To::Text(offset) => (short, (to_texts, offset.into())),
                    debug::To::Ranges(offset) => (short, (to_ranges, offset.into())),
                    debug::To::Lines => (short, (to_lines, 0)),
                    debug::To::Kinds => (short, (to_kinds, 0)),
                };
                (at.into(), kind, symbol, offset)
            }));
        }
    }

    /// Gives every constant a place that something points to.
    fn constants(&mut self) {
        while let Some((symbol, id)) = self.waiting.pop() {
            match symbol {
                Symbol::Memory(alloc) => {
                    let alloc = &self.p.allocs[alloc.index()];
                    let plain = matches!(alloc, Alloc::Memory { pointers, .. } if pointers.is_empty());
                    let changes = matches!(alloc, Alloc::Memory { mutable: true, .. });
                    let section = match (changes, plain) {
                        (true, _) => self.section(".data", ALLOC | WRITE),
                        (_, true) => self.section(".rodata", ALLOC),
                        _ => self.section(".data.rel.ro", ALLOC | WRITE),
                    };
                    let (at, size) = self.memory(alloc, section);
                    self.define(id, section, at, size);
                }
                Symbol::Caller(span) => self.caller(span, id),
                Symbol::Static(def) => self.import(def, id),
                _ => {}
            }
        }
    }

    /// The variable for an item of another library that has a linkage of its own. Its value is where that item is, or zero if
    /// the linkage is weak and nobody has the item.
    fn import(&mut self, def: DefId, id: u32) {
        let Some(one) = self.p.statics.get(&def) else { return };
        let name = self.p.symbol(one.symbol).to_string();
        let binding = if one.linkage == Some(Linkage::External) { GLOBAL } else { WEAK };
        let item = self.names.len() as u32;
        self.names.push(Name { name, binding, ..Name::default() });
        let section = self.section(".data.rel.ro", ALLOC | WRITE);
        let kind = self.target.absolute();
        let target = &mut self.sections[usize::from(section)];
        let at = target.end(8);
        target.data.resize(at + 8, 0);
        target.relocations.push((at as u64, kind, item, 0));
        self.define(id, section, at as u64, 8);
    }
}

/// Where the code of a [`Text`] is in the object file, in the order of the text. What `rustc` adds to a program counts as
/// if it stood at the end of the text.
struct Pieces(Vec<Piece>);

struct Piece {
    /// Its place in the text.
    start: u32,
    /// Its place in the file.
    section: u16,
    at: u64,
    /// Stands for the start of the section.
    symbol: u32,
}

impl Pieces {
    fn find(&self, place: u32) -> (&Piece, u64) {
        let piece = &self.0[self.0.partition_point(|piece| piece.start <= place) - 1];
        (piece, piece.at + u64::from(place - piece.start))
    }

    /// The section that a place of the text has gone to, and the place there.
    fn place(&self, place: u32) -> (u16, u64) {
        let (piece, at) = self.find(place);
        (piece.section, at)
    }

    /// The same as a symbol and the distance from it, which is how relocations name a place.
    fn named(&self, place: u32) -> (u32, i64) {
        let (piece, at) = self.find(place);
        (piece.symbol, at as i64)
    }
}

/// Machine code beside the instances: what rustc adds to a program.
pub struct Extra {
    pub symbol: String,
    pub code: Vec<u8>,
    pub relocations: Vec<Relocation>,
    /// See [`Machine::above`](crate::machine::Machine::above).
    pub above: u32,
}

/// Writes a relocatable object file. It is `shared` if another one has the functions that were left out. If somebody
/// knows which statics are `needed`, it has no others.
pub fn write<'p>(
    p: &'p Program<'p>,
    target: Target,
    text: &mut Text,
    extra: &[Extra],
    shared: bool,
    needed: Option<&HashSet<DefId>>,
) -> Result<Vec<u8>, Fault> {
    let mut w = Writer::new(p, target);
    let code = w.section(".text", ALLOC | EXECUTE);
    let apart = text.functions.iter().filter(|one| is_apart(p, one.inst));
    let size = apart.clone().next().map_or(text.code.len(), |first| first.frame.start as usize);
    w.sections[usize::from(code)].data = text.code[..size].to_vec();
    w.sections[usize::from(code)].align = text.align.max(16);
    let of_code = w.start(code);
    let mut pieces = Pieces(vec![Piece { start: 0, section: code, at: 0, symbol: of_code }]);
    for one in apart {
        let attributes = &p.instances[one.inst.index()].attributes;
        let section = w.section(attributes.section.map_or(".text", |name| p.str(name)), ALLOC | EXECUTE);
        let to = &mut w.sections[usize::from(section)];
        let at = to.end(attributes.align.unwrap_or(1).max(16)) as u64;
        to.data.extend_from_slice(&text.code[one.frame.start as usize..][..one.frame.size as usize]);
        let symbol = w.start(section);
        pieces.0.push(Piece { start: one.frame.start, section, at, symbol });
    }
    for function in &text.functions {
        let id = w.symbol(Symbol::Function(function.inst));
        let (section, at) = pieces.place(function.frame.start);
        w.define(id, section, at, function.frame.size.into());
        w.names[id as usize].function = true;
    }
    let mut frames: Vec<Frame> = text.functions.iter().map(|one| one.frame).collect();
    for one in &text.relocations {
        let id = w.symbol(one.to);
        let (section, at) = pieces.place(one.at);
        w.sections[usize::from(section)].relocations.push((at, number(one.kind), id, one.addend));
    }
    let mut start = text.code.len() as u32;
    for one in extra {
        let to = &mut w.sections[usize::from(code)];
        let at = to.end(16) as u64;
        to.data.extend_from_slice(&one.code);
        pieces.0.push(Piece { start, section: code, at, symbol: of_code });
        let size = one.code.len() as u32;
        frames.push(Frame { start, size, above: one.above, table: None, saved: None });
        start += size;
        w.names.push(Name {
            name: one.symbol.clone(),
            at: Some((code, at)),
            size: size.into(),
            binding: GLOBAL,
            function: true,
            ..Name::default()
        });
        for relocation in &one.relocations {
            let id = w.symbol(relocation.to);
            let place = at + u64::from(relocation.at);
            w.sections[usize::from(code)].relocations.push((place, number(relocation.kind), id, relocation.addend));
        }
    }
    w.statics(needed);
    w.frames(&pieces, &text.tables, &frames);
    w.constants();
    w.bind(shared)?;
    if let Some(debug) = text.debug.take() {
        w.debug(&pieces, size as u32, debug);
    }
    // Says that the stack needs no permission to execute.
    w.section(".note.GNU-stack", 0);
    Ok(file(&w))
}

/// A table of strings, each with a zero at its end.
struct Strings(Vec<u8>);

impl Strings {
    fn add(&mut self, text: &str) -> u32 {
        if text.is_empty() {
            return 0;
        }
        let at = self.0.len() as u32;
        self.0.extend(text.bytes().chain([0]));
        at
    }
}

#[derive(Default)]
struct Header {
    name: u32,
    kind: u32,
    flags: u64,
    at: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    each: u64,
}

fn file(w: &Writer<'_>) -> Vec<u8> {
    let mut out = vec![0; 64];
    let (mut titles, mut strings) = (Strings(vec![0]), Strings(vec![0]));
    let mut headers = vec![Header::default()];
    let mut append = |mut header: Header, bytes: &[u8]| {
        out.resize(out.len().next_multiple_of(header.align as usize), 0);
        (header.at, header.size) = (out.len() as u64, bytes.len() as u64);
        out.extend_from_slice(bytes);
        headers.push(header);
    };
    for section in &w.sections {
        let align = if section.data.is_empty() { 1 } else { section.align };
        let name = titles.add(&section.name);
        let (kind, flags, each) = (section.kind(), section.flags, u64::from(section.flags == TEXTS));
        append(Header { name, kind, flags, align, each, ..Header::default() }, &section.data);
    }
    // Local symbols come first, so all symbols get new numbers.
    let mut order: Vec<usize> = (0..w.names.len()).collect();
    order.sort_by_key(|id| w.names[*id].binding != LOCAL);
    let mut place = vec![0u32; w.names.len()];
    let mut symbols = vec![0u8; 24];
    for (position, id) in (1..).zip(order) {
        place[id] = position;
        let name = &w.names[id];
        let kind = match name {
            Name { section: true, .. } => 3,
            Name { thread_local: true, .. } => 6,
            Name { function: true, .. } => 2,
            Name { at: Some(_), .. } => 1,
            _ => 0,
        };
        let (section, value) = name.at.map_or((0, 0), |(section, at)| (section + 1, at));
        symbols.extend(strings.add(&name.name).to_le_bytes());
        symbols.extend([name.binding << 4 | kind, name.visibility]);
        symbols.extend(section.to_le_bytes());
        symbols.extend(value.to_le_bytes());
        symbols.extend(name.size.to_le_bytes());
    }
    let locals = 1 + w.names.iter().filter(|name| name.binding == LOCAL).count() as u32;
    let tables = w.sections.iter().filter(|section| !section.relocations.is_empty()).count();
    let table = (1 + w.sections.len() + tables) as u32;
    for (index, section) in (1..).zip(&w.sections).filter(|(_, section)| !section.relocations.is_empty()) {
        let mut bytes = Vec::with_capacity(24 * section.relocations.len());
        for (at, kind, symbol, addend) in &section.relocations {
            bytes.extend(at.to_le_bytes());
            bytes.extend((u64::from(place[*symbol as usize]) << 32 | u64::from(*kind)).to_le_bytes());
            bytes.extend(addend.to_le_bytes());
        }
        let name = titles.add(&format!(".rela{}", section.name));
        // The flag says that `info` names a section.
        let header =
            Header { name, kind: RELA, flags: 0x40, link: table, info: index, align: 8, each: 24, ..Header::default() };
        append(header, &bytes);
    }
    let name = titles.add(".symtab");
    let header = Header { name, kind: SYMTAB, link: table + 1, info: locals, align: 8, each: 24, ..Header::default() };
    append(header, &symbols);
    let (strtab, shstrtab) = (titles.add(".strtab"), titles.add(".shstrtab"));
    append(Header { name: strtab, kind: STRTAB, align: 1, ..Header::default() }, &strings.0);
    append(Header { name: shstrtab, kind: STRTAB, align: 1, ..Header::default() }, &titles.0);

    out.resize(out.len().next_multiple_of(8), 0);
    let start = out.len() as u64;
    for header in &headers {
        out.extend(header.name.to_le_bytes());
        out.extend(header.kind.to_le_bytes());
        out.extend(header.flags.to_le_bytes());
        out.extend(0u64.to_le_bytes());
        out.extend(header.at.to_le_bytes());
        out.extend(header.size.to_le_bytes());
        out.extend(header.link.to_le_bytes());
        out.extend(header.info.to_le_bytes());
        out.extend(header.align.to_le_bytes());
        out.extend(header.each.to_le_bytes());
    }
    let mut head = Vec::with_capacity(64);
    let is_gnu = w.sections.iter().any(|section| section.flags & RETAIN != 0);
    head.extend(*b"\x7fELF\x02\x01\x01");
    head.extend([if is_gnu { 3 } else { 0 }, 0, 0, 0, 0, 0, 0, 0, 0]);
    head.extend(1u16.to_le_bytes());
    head.extend(w.target.machine().to_le_bytes());
    head.extend(1u32.to_le_bytes());
    // Neither an entry point nor segments.
    head.extend([0; 16]);
    head.extend(start.to_le_bytes());
    head.extend(0u32.to_le_bytes());
    for half in [64, 0, 0, 64, headers.len() as u16, headers.len() as u16 - 1] {
        head.extend(half.to_le_bytes());
    }
    out[..64].copy_from_slice(&head);
    out
}
