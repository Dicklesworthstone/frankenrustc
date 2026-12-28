//! Relocatable ELF objects, read in place: what `rustc` and C compilers leave behind for a linker.
//!
//! The format is that of the System V ABI with the additions of GNU. Such files come from anywhere, so every offset, size
//! and number is checked before it is used, and nothing here panics or takes more memory than the file is long. What an
//! object asks for is not judged here: unknown types of sections, flags and relocations are passed on as numbers.

use crate::elf::Processor;
use std::fmt;

/// Why a file cannot be used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// It ends too early or contradicts itself.
    Broken(&'static str),
    /// It may be right, but another linker has to read it.
    Unsupported(&'static str),
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fault::Broken(why) => write!(f, "the file is broken: {why}"),
            Fault::Unsupported(what) => write!(f, "not supported yet: {what}"),
        }
    }
}

/// The types of sections that mean something to a linker.
pub(crate) mod section_type {
    pub const BITS: u32 = 1;
    pub const SYMBOLS: u32 = 2;
    pub const STRINGS: u32 = 3;
    pub const RELOCATIONS: u32 = 4;
    pub const DYNAMIC: u32 = 6;
    pub const NOTE: u32 = 7;
    pub const NO_BITS: u32 = 8;
    pub const SHORT_RELOCATIONS: u32 = 9;
    pub const LOADER_SYMBOLS: u32 = 11;
    pub const INIT_ARRAY: u32 = 14;
    pub const FINI_ARRAY: u32 = 15;
    pub const PREINIT_ARRAY: u32 = 16;
    pub const GROUP: u32 = 17;
    pub const WIDE_NUMBERS: u32 = 18;
    /// `SHT_CREL` of LLVM.
    pub const COMPACT_RELOCATIONS: u32 = 0x4000_0014;
    /// `SHT_LLVM_ADDRSIG`: the functions whose addresses matter.
    pub const ADDRESSES_TAKEN: u32 = 0x6fff_4c03;
    pub const LOADER_HASH: u32 = 0x6fff_fff6;
    pub const VERSIONS_DEFINED: u32 = 0x6fff_fffd;
    pub const VERSIONS_NEEDED: u32 = 0x6fff_fffe;
    pub const VERSIONS: u32 = 0x6fff_ffff;
    pub const UNWIND_X64: u32 = 0x7000_0001;
}

/// Numbers of sections from here on mean something else.
const RESERVED: u16 = 0xff00;
/// The number of the section does not fit here and is elsewhere.
const ELSEWHERE: u16 = 0xffff;

/// An object. The names in it are bytes, because nobody promises UTF-8.
#[derive(Clone, Debug)]
pub struct Object<'a> {
    /// What its code is for.
    pub processor: Processor,
    /// All sections by number. The first one is always empty.
    pub sections: Vec<Section<'a>>,
    symbols: &'a [[u8; 24]],
    names: &'a [u8],
    /// The numbers of sections that did not fit into a symbol.
    wide: &'a [[u8; 4]],
    /// How many of the symbols are local. They are the first ones.
    pub locals: u32,
}

/// A part of an object that a linker moves as a whole.
#[derive(Clone, Copy, Debug)]
pub struct Section<'a> {
    pub name: &'a [u8],
    /// `sh_type`.
    pub kind: u32,
    /// `sh_flags`.
    pub flags: u64,
    /// How long it is in memory. Only a section without contents in the file is longer than `bytes`.
    pub size: u64,
    pub bytes: &'a [u8],
    /// A power of two.
    pub align: u64,
    /// `sh_link` and `sh_info`, whose meaning depends on the type.
    pub link: u32,
    pub info: u32,
    /// How long an entry is, if it consists of equal ones.
    pub entry: u64,
    /// The number of the section with its relocations.
    pub relocations: Option<u32>,
    /// Whether these are in the order of their places.
    is_ordered: bool,
}

/// Where the thing is that a symbol names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// In another file.
    Undefined,
    /// Nowhere: the value is not an address and does not move.
    Absolute,
    /// Wherever the linker puts it, filled with zeros. The value is its alignment.
    Common,
    /// In the section with this number. The value is the distance from its start.
    Section(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binding {
    Local,
    Global,
    Weak,
    /// One for the whole process, even if several shared libraries define it.
    Unique,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Unknown,
    Data,
    Function,
    Section,
    File,
    Common,
    ThreadLocal,
    /// A function that returns the address of the function to use.
    Indirect,
}

impl Binding {
    /// Its number in a symbol.
    pub fn number(self) -> u8 {
        match self {
            Binding::Local => 0,
            Binding::Global => 1,
            Binding::Weak => 2,
            Binding::Unique => 10,
        }
    }

    fn read(number: u8) -> Result<Binding, Fault> {
        let all = [Binding::Local, Binding::Global, Binding::Weak, Binding::Unique];
        let binding = all.into_iter().find(|binding| binding.number() == number);
        binding.ok_or(Fault::Unsupported("a symbol with an unknown binding"))
    }
}

impl SymbolKind {
    /// Its number in a symbol.
    pub fn number(self) -> u8 {
        match self {
            SymbolKind::Unknown => 0,
            SymbolKind::Data => 1,
            SymbolKind::Function => 2,
            SymbolKind::Section => 3,
            SymbolKind::File => 4,
            SymbolKind::Common => 5,
            SymbolKind::ThreadLocal => 6,
            SymbolKind::Indirect => 10,
        }
    }

    pub(crate) fn read(number: u8) -> Result<SymbolKind, Fault> {
        use SymbolKind::{Common, Data, File, Function, Indirect, Section, ThreadLocal, Unknown};
        let all = [Unknown, Data, Function, Section, File, Common, ThreadLocal, Indirect];
        let kind = all.into_iter().find(|kind| kind.number() == number);
        kind.ok_or(Fault::Unsupported("a symbol of an unknown type"))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Symbol<'a> {
    pub name: &'a [u8],
    pub place: Place,
    pub value: u64,
    pub size: u64,
    pub binding: Binding,
    pub kind: SymbolKind,
    /// `st_other`: the visibility in the lowest two bits, and bits with a meaning for one processor.
    pub other: u8,
}

/// A field that depends on the address of a symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Relocation {
    /// Where the field is in its section.
    pub at: u64,
    /// The number of its kind in the ABI of the processor.
    pub kind: u32,
    /// The number of the symbol. 0 is none.
    pub symbol: u32,
    pub addend: i64,
}

/// Sections that a program contains together or not at all.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group<'a> {
    pub name: &'a [u8],
    /// Whether a program contains only one of all groups with this name.
    pub is_shared: bool,
    /// The numbers of the sections.
    pub sections: Vec<u32>,
}

/// The sections of an ELF file, and what its code is for. `kind` is the type of file that it should be (`e_type`), and
/// `otherwise` the message if it is another one.
pub(crate) fn sections<'a>(
    file: &'a [u8],
    kind: u16,
    otherwise: &'static str,
) -> Result<(Processor, Vec<Section<'a>>), Fault> {
    use Fault::{Broken, Unsupported};
    match file.first_chunk() {
        Some(b"\x7fELF") => {}
        Some(b"BC\xc0\xde" | b"\xde\xc0\x17\x0b") => return Err(Unsupported("LLVM bitcode")),
        _ => return Err(Unsupported("not an ELF file")),
    }
    let head: &[u8; 64] = file.first_chunk().ok_or(Broken("the file ends inside of its header"))?;
    if head[4] != 2 || head[5] != 1 {
        return Err(Unsupported("not for a little-endian processor with 64 bits"));
    }
    if head[6] != 1 || u16_at(head, 16) != kind {
        return Err(Unsupported(otherwise));
    }
    let processor = match u16_at(head, 18) {
        62 => Processor::X64,
        183 => Processor::A64,
        _ => return Err(Unsupported("for another processor")),
    };
    if u32_at(head, 48) != 0 {
        return Err(Unsupported("flags for the processor"));
    }
    let table = u64_at(head, 40);
    if table == 0 {
        return Ok((processor, Vec::new()));
    }
    if u16_at(head, 58) != 64 {
        return Err(Broken("entries of the section table have another length"));
    }
    // If there are too many sections for the header, the first one has the numbers.
    let first = part(file, table, 64).ok_or(Broken("the section table is not in the file"))?;
    let count = match u16_at(head, 60) {
        0 => u64_at(first, 32),
        count => count.into(),
    };
    let names = match u16_at(head, 62) {
        ELSEWHERE => u32_at(first, 40),
        number => number.into(),
    };
    let table = count.checked_mul(64).and_then(|len| part(file, table, len));
    let table = table.ok_or(Broken("the section table is not in the file"))?.as_chunks::<64>().0;

    let contents = |head: &[u8; 64]| {
        let (kind, offset, len) = (u32_at(head, 4), u64_at(head, 24), u64_at(head, 32));
        // The first section is no section, and its length may be the number of all of them.
        if matches!(kind, 0 | section_type::NO_BITS) {
            return Ok(&[][..]);
        }
        part(file, offset, len).ok_or(Broken("a section is not in the file"))
    };
    let names = match table.get(names as usize) {
        Some(names) => contents(names)?,
        None => return Err(Broken("there is no section with the names of sections")),
    };
    let mut sections = Vec::with_capacity(table.len());
    for head in table {
        let align = u64_at(head, 48).max(1);
        if !align.is_power_of_two() {
            return Err(Broken("an alignment is not a power of two"));
        }
        sections.push(Section {
            name: name_at(names, u32_at(head, 0))?,
            kind: u32_at(head, 4),
            flags: u64_at(head, 8),
            size: if u32_at(head, 4) == 0 { 0 } else { u64_at(head, 32) },
            bytes: contents(head)?,
            align,
            link: u32_at(head, 40),
            info: u32_at(head, 44),
            entry: u64_at(head, 56),
            relocations: None,
            is_ordered: false,
        });
    }
    Ok((processor, sections))
}

impl<'a> Object<'a> {
    /// Finds the sections, and checks all that belongs to them alone.
    pub fn read(file: &'a [u8]) -> Result<Object<'a>, Fault> {
        let (processor, sections) = sections(file, 1, "not a relocatable object")?;
        let mut object = Object { processor, sections, symbols: &[], names: &[], wide: &[], locals: 0 };
        object.find_tables()?;
        Ok(object)
    }

    /// Finds the symbols, and the relocations of each section.
    fn find_tables(&mut self) -> Result<(), Fault> {
        use Fault::{Broken, Unsupported};
        let mut symbols = None;
        let mut wide = None;
        for number in 0..self.sections.len() {
            let section = self.sections[number];
            match section.kind {
                section_type::SYMBOLS => {
                    if symbols.replace(number).is_some() {
                        return Err(Unsupported("two tables of symbols"));
                    }
                    if section.entry != 24 {
                        return Err(Broken("symbols have another length"));
                    }
                    let names = self.sections.get(section.link as usize);
                    self.names = names.ok_or(Broken("there is no section with the names of symbols"))?.bytes;
                    self.symbols = whole(section.bytes, "the table of symbols ends inside of one")?;
                    self.locals = section.info;
                }
                section_type::WIDE_NUMBERS => {
                    if wide.replace(section.link).is_some() {
                        return Err(Unsupported("two tables of numbers of sections"));
                    }
                    self.wide = whole(section.bytes, "the table of numbers of sections ends inside of one")?;
                }
                section_type::RELOCATIONS => {
                    if section.entry != 24 {
                        return Err(Broken("relocations have another length"));
                    }
                    let entries: &[[u8; 24]] = whole(section.bytes, "a table of relocations ends inside of one")?;
                    let target = self.sections.get_mut(section.info as usize).filter(|_| section.info != 0);
                    let target = target.ok_or(Broken("relocations for a section that does not exist"))?;
                    if target.relocations.replace(number as u32).is_some() {
                        return Err(Unsupported("two tables of relocations for one section"));
                    }
                    target.is_ordered = entries.is_sorted_by_key(|entry| u64_at(entry, 0));
                }
                section_type::SHORT_RELOCATIONS | section_type::COMPACT_RELOCATIONS => {
                    return Err(Unsupported("relocations in another form"));
                }
                _ => {}
            }
        }
        if self.locals as usize > self.symbols.len() {
            return Err(Broken("more local symbols than symbols"));
        }
        if let Some(of) = wide
            && (symbols != Some(of as usize) || self.wide.len() != self.symbols.len())
        {
            return Err(Broken("the table of numbers of sections does not fit the symbols"));
        }
        let mut tables = self.sections.iter().filter(|section| section.kind == section_type::RELOCATIONS);
        if tables.any(|table| !table.bytes.is_empty() && symbols != Some(table.link as usize)) {
            return Err(Broken("relocations for symbols that do not exist"));
        }
        Ok(())
    }

    /// How many symbols there are. The first one is none.
    pub fn symbol_count(&self) -> usize {
        self.symbols.len()
    }

    /// Where the symbol with this number is, its value and its kind.
    pub fn place(&self, number: u32) -> Result<(Place, u64, SymbolKind), Fault> {
        use Fault::{Broken, Unsupported};
        let symbol = self.symbols.get(number as usize).ok_or(Broken("there is no symbol with this number"))?;
        let place = match u16_at(symbol, 6) {
            0 => Place::Undefined,
            0xfff1 => Place::Absolute,
            0xfff2 => Place::Common,
            ELSEWHERE => {
                let place = self.wide.get(number as usize);
                Place::Section(u32::from_le_bytes(*place.ok_or(Broken("a symbol without its section"))?))
            }
            RESERVED.. => return Err(Unsupported("a symbol in a special place")),
            section => Place::Section(section.into()),
        };
        if matches!(place, Place::Section(section) if section as usize >= self.sections.len()) {
            return Err(Broken("a symbol in a section that does not exist"));
        }
        Ok((place, u64_at(symbol, 8), SymbolKind::read(symbol[4] & 15)?))
    }

    /// The symbol with this number. Finding the end of its name takes longer than [`place`](Self::place).
    pub fn symbol(&self, number: u32) -> Result<Symbol<'a>, Fault> {
        let (place, value, kind) = self.place(number)?;
        let symbol = &self.symbols[number as usize];
        let binding = Binding::read(symbol[4] >> 4)?;
        if (binding == Binding::Local) != (number < self.locals) {
            return Err(Fault::Broken("a local symbol among the others"));
        }
        let (name, size, other) = (name_at(self.names, u32_at(symbol, 0))?, u64_at(symbol, 16), symbol[5]);
        Ok(Symbol { name, place, value, size, binding, kind, other })
    }

    /// The relocations of the section with this number. Each names a symbol that exists, and a place in the section.
    pub fn relocations(&self, section: usize) -> impl ExactSizeIterator<Item = Result<Relocation, Fault>> {
        let size = self.sections.get(section).map_or(0, |section| section.size);
        self.relocation_table(section).iter().map(move |entry| self.relocation(entry, size))
    }

    /// Those that change something from one place in the section up to another one.
    pub fn relocations_in(
        &self,
        section: usize,
        range: std::ops::Range<u64>,
    ) -> impl Iterator<Item = Result<Relocation, Fault>> {
        let mut table = self.relocation_table(section);
        let mut size = 0;
        if let Some(section) = self.sections.get(section) {
            size = section.size;
            if section.is_ordered {
                let place = |at: u64| table.partition_point(|entry| u64_at(entry, 0) < at);
                table = &table[place(range.start)..place(range.end)];
            }
        }
        let is_in = move |entry: &&[u8; 24]| range.contains(&u64_at(*entry, 0));
        table.iter().filter(is_in).map(move |entry| self.relocation(entry, size))
    }

    /// Those with these numbers. Nothing has to go through the ones before them.
    pub(crate) fn relocations_by_number(
        &self,
        section: u32,
        numbers: std::ops::Range<u32>,
    ) -> impl Iterator<Item = Result<Relocation, Fault>> {
        let section = section as usize;
        let size = self.sections.get(section).map_or(0, |section| section.size);
        let table = self.relocation_table(section).get(numbers.start as usize..numbers.end as usize);
        table.unwrap_or_default().iter().map(move |entry| self.relocation(entry, size))
    }

    fn relocation_table(&self, section: usize) -> &'a [[u8; 24]] {
        // The length of the table has been checked.
        let table = self.sections.get(section).and_then(|section| section.relocations);
        table.map_or(&[], |table| self.sections[table as usize].bytes.as_chunks().0)
    }

    fn relocation(&self, entry: &[u8; 24], size: u64) -> Result<Relocation, Fault> {
        let info = u64_at(entry, 8);
        let (at, kind, symbol, addend) = (u64_at(entry, 0), info as u32, (info >> 32) as u32, u64_at(entry, 16) as i64);
        if symbol as usize >= self.symbols.len() {
            return Err(Fault::Broken("a relocation for a symbol that does not exist"));
        }
        // How long the field is depends on the kind. One of length 0 may stand at the end.
        if at > size {
            return Err(Fault::Broken("a relocation behind the end of its section"));
        }
        Ok(Relocation { at, kind, symbol, addend })
    }

    /// The groups of sections.
    pub fn groups(&self) -> impl Iterator<Item = Result<Group<'a>, Fault>> {
        self.sections.iter().filter(|section| section.kind == section_type::GROUP).map(|group| {
            let words: &[[u8; 4]] = whole(group.bytes, "a group ends inside of a number")?;
            let (&flags, sections) = words.split_first().ok_or(Fault::Broken("a group without flags"))?;
            let is_shared = match u32::from_le_bytes(flags) {
                0 => false,
                1 => true,
                _ => return Err(Fault::Unsupported("a group with unknown flags")),
            };
            let sections: Vec<u32> = sections.iter().map(|&section| u32::from_le_bytes(section)).collect();
            if sections.iter().any(|&section| section == 0 || section as usize >= self.sections.len()) {
                return Err(Fault::Broken("a group with a section that does not exist"));
            }
            let symbol = self.symbol(group.info)?;
            // Older assemblers name a group after a section.
            let name = match symbol.place {
                Place::Section(section) if symbol.kind == SymbolKind::Section && symbol.name.is_empty() => {
                    self.sections[section as usize].name
                }
                _ => symbol.name,
            };
            Ok(Group { name, is_shared, sections })
        })
    }
}

/// `len` bytes from `offset` on, if the file has them.
pub(crate) fn part(file: &[u8], offset: u64, len: u64) -> Option<&[u8]> {
    file.get(usize::try_from(offset).ok()?..)?.get(..usize::try_from(len).ok()?)
}

/// The entries of a table that must not have half of one at its end.
pub(crate) fn whole<'a, const N: usize>(table: &'a [u8], why: &'static str) -> Result<&'a [[u8; N]], Fault> {
    match table.as_chunks() {
        (entries, []) => Ok(entries),
        _ => Err(Fault::Broken(why)),
    }
}

/// The name that starts there and ends with a zero.
pub(crate) fn name_at(names: &[u8], offset: u32) -> Result<&[u8], Fault> {
    // A file without any names may have no table.
    if offset == 0 && names.is_empty() {
        return Ok(&[]);
    }
    let name = names.get(offset as usize..).and_then(|rest| std::ffi::CStr::from_bytes_until_nul(rest).ok());
    Ok(name.ok_or(Fault::Broken("a name without an end"))?.to_bytes())
}

// The places are constants inside of entries with a fixed length.
pub(crate) fn u16_at(entry: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([entry[at], entry[at + 1]])
}

pub(crate) fn u32_at(entry: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(entry[at..at + 4].try_into().unwrap())
}

pub(crate) fn u64_at(entry: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(entry[at..at + 8].try_into().unwrap())
}
