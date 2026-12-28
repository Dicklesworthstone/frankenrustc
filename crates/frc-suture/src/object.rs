//! Relocatable ELF objects, read in place: what `rustc` and C compilers leave behind for a linker.
//!
//! The format is that of the System V ABI with the additions of GNU. Such files come from anywhere, so every offset, size
//! and number is checked before it is used, and nothing here panics or takes more memory than the file is long. What an
//! object asks for is not judged here: unknown types of sections, flags and relocations are passed on as numbers.

use crate::elf::Processor;

/// Why a file cannot be used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// It ends too early or contradicts itself.
    Broken(&'static str),
    /// It may be right, but another linker has to read it.
    Unsupported(&'static str),
}

/// The types of sections that this module looks into.
mod section_type {
    pub const SYMBOLS: u32 = 2;
    pub const RELOCATIONS: u32 = 4;
    pub const NO_BITS: u32 = 8;
    pub const SHORT_RELOCATIONS: u32 = 9;
    pub const GROUP: u32 = 17;
    pub const WIDE_NUMBERS: u32 = 18;
    /// `SHT_CREL` of LLVM.
    pub const COMPACT_RELOCATIONS: u32 = 0x4000_0014;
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

impl<'a> Object<'a> {
    /// Finds the sections, and checks all that belongs to them alone.
    pub fn read(file: &'a [u8]) -> Result<Object<'a>, Fault> {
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
        if head[6] != 1 || u16_at(head, 16) != 1 {
            return Err(Unsupported("not a relocatable object"));
        }
        let processor = match u16_at(head, 18) {
            62 => Processor::X64,
            183 => Processor::A64,
            _ => return Err(Unsupported("for another processor")),
        };
        if u32_at(head, 48) != 0 {
            return Err(Unsupported("flags for the processor"));
        }
        let mut object = Object { processor, sections: Vec::new(), symbols: &[], names: &[], wide: &[], locals: 0 };
        let table = u64_at(head, 40);
        if table == 0 {
            return Ok(object);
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
        object.sections.reserve_exact(table.len());
        for head in table {
            let align = u64_at(head, 48).max(1);
            if !align.is_power_of_two() {
                return Err(Broken("an alignment is not a power of two"));
            }
            object.sections.push(Section {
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
            });
        }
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
                    whole::<24>(section.bytes, "a table of relocations ends inside of one")?;
                    let target = self.sections.get_mut(section.info as usize).filter(|_| section.info != 0);
                    let target = target.ok_or(Broken("relocations for a section that does not exist"))?;
                    if target.relocations.replace(number as u32).is_some() {
                        return Err(Unsupported("two tables of relocations for one section"));
                    }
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

    /// The symbol with this number.
    pub fn symbol(&self, number: u32) -> Result<Symbol<'a>, Fault> {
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
        let binding = match symbol[4] >> 4 {
            0 => Binding::Local,
            1 => Binding::Global,
            2 => Binding::Weak,
            10 => Binding::Unique,
            _ => return Err(Unsupported("a symbol with an unknown binding")),
        };
        if (binding == Binding::Local) != (number < self.locals) {
            return Err(Broken("a local symbol among the others"));
        }
        Ok(Symbol {
            name: name_at(self.names, u32_at(symbol, 0))?,
            place,
            value: u64_at(symbol, 8),
            size: u64_at(symbol, 16),
            binding,
            kind: match symbol[4] & 15 {
                0 => SymbolKind::Unknown,
                1 => SymbolKind::Data,
                2 => SymbolKind::Function,
                3 => SymbolKind::Section,
                4 => SymbolKind::File,
                5 => SymbolKind::Common,
                6 => SymbolKind::ThreadLocal,
                10 => SymbolKind::Indirect,
                _ => return Err(Unsupported("a symbol of an unknown type")),
            },
            other: symbol[5],
        })
    }

    /// The relocations of the section with this number. Each names a symbol that exists, and a place in the section.
    pub fn relocations(&self, section: usize) -> impl ExactSizeIterator<Item = Result<Relocation, Fault>> {
        let section = self.sections.get(section);
        let table = section.and_then(|section| section.relocations).map_or(&[][..], |table| {
            // The length of the table has been checked.
            self.sections[table as usize].bytes.as_chunks::<24>().0
        });
        let size = section.map_or(0, |section| section.size);
        table.iter().map(move |entry| {
            let info = u64_at(entry, 8);
            let relocation = Relocation {
                at: u64_at(entry, 0),
                kind: info as u32,
                symbol: (info >> 32) as u32,
                addend: u64_at(entry, 16) as i64,
            };
            if relocation.symbol as usize >= self.symbols.len() {
                return Err(Fault::Broken("a relocation for a symbol that does not exist"));
            }
            // How long the field is depends on the kind. One of length 0 may stand at the end.
            if relocation.at > size {
                return Err(Fault::Broken("a relocation behind the end of its section"));
            }
            Ok(relocation)
        })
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
fn whole<'a, const N: usize>(table: &'a [u8], why: &'static str) -> Result<&'a [[u8; N]], Fault> {
    match table.as_chunks() {
        (entries, []) => Ok(entries),
        _ => Err(Fault::Broken(why)),
    }
}

/// The name that starts there and ends with a zero.
fn name_at(names: &[u8], offset: u32) -> Result<&[u8], Fault> {
    // A file without any names may have no table.
    if offset == 0 && names.is_empty() {
        return Ok(&[]);
    }
    let name = names.get(offset as usize..).and_then(|rest| std::ffi::CStr::from_bytes_until_nul(rest).ok());
    Ok(name.ok_or(Fault::Broken("a name without an end"))?.to_bytes())
}

// The places are constants inside of entries with a fixed length.
fn u16_at(entry: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([entry[at], entry[at + 1]])
}

fn u32_at(entry: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(entry[at..at + 4].try_into().unwrap())
}

fn u64_at(entry: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(entry[at..at + 8].try_into().unwrap())
}
