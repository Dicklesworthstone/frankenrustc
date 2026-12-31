//! The container: a header, a table of sections, and the sections, each aligned to 64 bytes.
//!
//! The header follows Appendix C of the plan. All numbers are little-endian and all offsets count from the start of the
//! file, so a file can be mapped and read in place.
//!
//! | Offset | Size | Field |
//! |---|---|---|
//! | 0 | 4 | magic `FRCX` |
//! | 4 | 2 | format version |
//! | 6 | 2 | object kind, 1 |
//! | 8 | 8 | rustc's stable crate identity |
//! | 16 | 24 | zero until the store defines its content hash |
//! | 40 | 8 | payload length: everything after the header |
//! | 48 | 4 | number of sections |
//! | 52 | 4 | offset of the section table |
//! | 56 | 8 | zero |
//!
//! A section entry holds its kind (4 bytes), its part (4: 0 for contents, 1 for the index), its offset (8) and its
//! length in bytes (8). The index of a table holds one word offset per record, plus the end.

use std::marker::PhantomData;

use crate::record::*;
use crate::wire::{Cursor, Fault, Space, StrId, Wire, word_at};

pub const MAGIC: u32 = u32::from_le_bytes(*b"FRCX");
pub const VERSION: u16 = 6;
const KIND: u16 = 1;
const HEADER: usize = 64;
const ENTRY: usize = 24;
const ALIGN: usize = 64;

/// The tables of a file, in section order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Section {
    Strings = 0,
    Bytes,
    Meta,
    Rejections,
    Files,
    Spans,
    Defs,
    Types,
    Adts,
    Layouts,
    Consts,
    Allocs,
    Statics,
    Abis,
    Bodies,
    Instances,
    Units,
    Callers,
}
const SECTIONS: usize = Section::Callers as usize + 1;
#[rustfmt::skip]
const SECTION_NAMES: [&str; SECTIONS] = [
    "strings", "bytes", "meta", "rejections", "files", "spans", "defs", "types", "adts", "layouts", "consts", "allocs",
    "statics", "abis", "bodies", "instances", "units", "callers",
];

/// A record type with a table of its own.
pub trait Record: Wire {
    const SECTION: Section;
    const NAME: &'static str;
}

macro_rules! records {
    ($($record:ident in $section:ident),* $(,)?) => { $(
        impl Record for $record {
            const SECTION: Section = Section::$section;
            const NAME: &'static str = stringify!($record);
        }
    )* };
}
records! {
    Meta in Meta, Rejection in Rejections, File in Files, Span in Spans, Def in Defs, Type in Types, Adt in Adts,
    Layout in Layouts, Const in Consts, Alloc in Allocs, Static in Statics, Abi in Abis, Body in Bodies,
    Instance in Instances, Unit in Units, Caller in Callers,
}

#[derive(Clone, Default)]
struct Pending {
    index: Vec<u32>,
    words: Vec<u32>,
}

/// Collects the tables of a file.
pub struct Builder {
    tables: Vec<Pending>,
    strings: Vec<u8>,
    string_index: Vec<u32>,
    bytes: Vec<u8>,
}

impl Default for Builder {
    fn default() -> Self {
        Builder {
            tables: vec![Pending::default(); SECTIONS],
            strings: Vec::new(),
            string_index: Vec::new(),
            bytes: Vec::new(),
        }
    }
}

impl Builder {
    /// Appends a record and returns its number.
    pub fn push<T: Record>(&mut self, record: &T) -> u32 {
        let table = &mut self.tables[T::SECTION as usize];
        table.index.push(u32::try_from(table.words.len()).expect("a table of more than 16 GiB"));
        record.put(&mut table.words);
        table.index.len() as u32 - 1
    }

    pub fn count<T: Record>(&self) -> u32 {
        self.tables[T::SECTION as usize].index.len() as u32
    }

    /// Appends a string without looking for an equal one.
    pub fn push_str(&mut self, text: &str) -> StrId {
        self.string_index.push(u32::try_from(self.strings.len()).expect("more than 4 GiB of strings"));
        self.strings.extend_from_slice(text.as_bytes());
        StrId(self.string_index.len() as u32 - 1)
    }

    /// Appends constant memory.
    pub fn push_bytes(&mut self, bytes: &[u8]) -> Bytes {
        let start = self.bytes.len() as u64;
        self.bytes.extend_from_slice(bytes);
        Bytes { start, len: bytes.len() as u64 }
    }

    /// Lays the file out.
    pub fn finish(mut self, crate_id: u64) -> Vec<u8> {
        self.string_index.push(self.strings.len() as u32);
        let mut parts: Vec<((u32, u32), Vec<u8>)> = vec![
            ((Section::Strings as u32, 0), std::mem::take(&mut self.strings)),
            ((Section::Strings as u32, 1), to_bytes(&self.string_index)),
            ((Section::Bytes as u32, 0), std::mem::take(&mut self.bytes)),
        ];
        for (section, table) in self.tables.iter_mut().enumerate().skip(Section::Meta as usize) {
            table.index.push(table.words.len() as u32);
            parts.push(((section as u32, 0), to_bytes(&table.words)));
            parts.push(((section as u32, 1), to_bytes(&table.index)));
        }

        let mut out = vec![0u8; HEADER + parts.len() * ENTRY];
        for (number, ((section, part), bytes)) in parts.iter().enumerate() {
            out.resize(out.len().next_multiple_of(ALIGN), 0);
            let entry = HEADER + number * ENTRY;
            let offset = out.len() as u64;
            out[entry..entry + 4].copy_from_slice(&section.to_le_bytes());
            out[entry + 4..entry + 8].copy_from_slice(&part.to_le_bytes());
            out[entry + 8..entry + 16].copy_from_slice(&offset.to_le_bytes());
            out[entry + 16..entry + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
            out.extend_from_slice(bytes);
        }
        let payload = (out.len() - HEADER) as u64;
        out[0..4].copy_from_slice(&MAGIC.to_le_bytes());
        out[4..6].copy_from_slice(&VERSION.to_le_bytes());
        out[6..8].copy_from_slice(&KIND.to_le_bytes());
        out[8..16].copy_from_slice(&crate_id.to_le_bytes());
        out[40..48].copy_from_slice(&payload.to_le_bytes());
        out[48..52].copy_from_slice(&(parts.len() as u32).to_le_bytes());
        out[52..56].copy_from_slice(&(HEADER as u32).to_le_bytes());
        out
    }
}

fn to_bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

/// An export file, read in place.
#[derive(Clone, Copy)]
pub struct Export<'a> {
    contents: [&'a [u8]; SECTIONS],
    index: [&'a [u8]; SECTIONS],
    pub crate_id: u64,
}

impl<'a> Export<'a> {
    /// Checks header and section table. Records are checked when read, or all at once by [`Export::check`].
    pub fn open(file: &'a [u8]) -> Result<Self, Fault> {
        let header = file.get(..HEADER).ok_or(Fault::Header("shorter than a header"))?;
        let word = |at: usize| word_at(header, at / 4).unwrap_or(0);
        let long = |at: usize| u64::from(word(at)) | u64::from(word(at + 4)) << 32;
        if word(0) != MAGIC {
            return Err(Fault::Header("wrong magic number"));
        }
        let version = word(4) as u16;
        if version != VERSION {
            return Err(Fault::Version { found: version, expected: VERSION });
        }
        if word(4) >> 16 != u32::from(KIND) {
            return Err(Fault::Header("another kind of object"));
        }
        if long(40) != (file.len() - HEADER) as u64 {
            return Err(Fault::Header("the length does not match, the file may be cut off"));
        }
        let mut export = Export { contents: [&[]; SECTIONS], index: [&[]; SECTIONS], crate_id: long(8) };
        let mut seen = [[false; 2]; SECTIONS];
        let table = word(52) as usize;
        for number in 0..word(48) as usize {
            let entry = number
                .checked_mul(ENTRY)
                .and_then(|offset| table.checked_add(offset))
                .and_then(|start| file.get(start..start.checked_add(ENTRY)?))
                .ok_or(Fault::Header("the section table ends early"))?;
            let mut fields = Cursor::new(entry);
            let (section, part) = (u32::get(&mut fields)? as usize, u32::get(&mut fields)? as usize);
            let (offset, len) = (u64::get(&mut fields)?, u64::get(&mut fields)?);
            let bytes = usize::try_from(offset)
                .ok()
                .zip(usize::try_from(len).ok())
                .and_then(|(start, len)| file.get(start..start.checked_add(len)?))
                .ok_or(Fault::Header("a section reaches past the end"))?;
            let seen = seen.get_mut(section).and_then(|parts| parts.get_mut(part));
            match seen {
                Some(seen) if !*seen => *seen = true,
                Some(_) => return Err(Fault::Header("a section occurs twice")),
                None => return Err(Fault::Header("unknown section")),
            }
            if part == 0 { export.contents[section] = bytes } else { export.index[section] = bytes }
        }
        Ok(export)
    }

    /// Bytes per section, contents and index together.
    pub fn sizes(&self) -> impl Iterator<Item = (&'static str, usize)> {
        let sizes = std::array::from_fn::<_, SECTIONS, _>(|section| {
            (SECTION_NAMES[section], self.contents[section].len() + self.index[section].len())
        });
        sizes.into_iter()
    }

    pub fn table<T: Record>(&self) -> Table<'a, T> {
        Table { contents: self.contents[T::SECTION as usize], index: self.index[T::SECTION as usize], of: PhantomData }
    }

    /// Decodes a whole table.
    pub fn all<T: Record>(&self) -> Result<Vec<T>, Fault> {
        self.table().iter().collect()
    }

    pub fn meta(&self) -> Result<Meta, Fault> {
        self.table::<Meta>().get(0)
    }

    pub fn str(&self, id: StrId) -> Result<&'a str, Fault> {
        let index = self.index[Section::Strings as usize];
        let limit = self.strings();
        let range = Fault::Range { what: "string", id: id.0, limit };
        let bounds = word_at(index, id.index()).zip(word_at(index, id.index() + 1));
        let (start, end) = bounds.ok_or(range.clone())?;
        let bytes = self.contents[Section::Strings as usize].get(start as usize..end as usize).ok_or(range)?;
        std::str::from_utf8(bytes).map_err(|_| Fault::Text { id: id.0 })
    }

    pub fn strings(&self) -> u32 {
        (self.index[Section::Strings as usize].len() as u32 / 4).saturating_sub(1)
    }

    pub fn bytes(&self, range: Bytes) -> Result<&'a [u8], Fault> {
        let all = self.contents[Section::Bytes as usize];
        let start = usize::try_from(range.start).ok();
        let len = usize::try_from(range.len).ok();
        start
            .zip(len)
            .and_then(|(start, len)| all.get(start..start.checked_add(len)?))
            .ok_or(Fault::End { at: all.len() / 4 })
    }

    /// Validates the whole file: every record decodes, uses exactly its own words, and names only things that exist.
    /// Instances must have as many slots as their body.
    pub fn check(&self) -> Result<(), Fault> {
        let meta = self.table::<Meta>().len();
        if meta != 1 {
            return Err(Fault::Header("there is not exactly one crate record"));
        }
        for id in 0..self.strings() {
            self.str(StrId(id))?;
        }
        self.check_table::<Meta>()?;
        self.check_table::<Rejection>()?;
        self.check_table::<File>()?;
        self.check_table::<Span>()?;
        self.check_table::<Def>()?;
        self.check_table::<Type>()?;
        self.check_table::<Adt>()?;
        self.check_table::<Layout>()?;
        self.check_table::<Const>()?;
        self.check_table::<Static>()?;
        self.check_table::<Abi>()?;
        self.check_table::<Unit>()?;
        for (index, alloc) in (0..).zip(self.table::<Alloc>().iter()) {
            let alloc = alloc?;
            self.check_ids(&alloc, index, None)?;
            if let Alloc::Memory { data, .. } = alloc {
                self.bytes(data)?;
            }
        }
        let bodies = self.table::<Body>();
        let mut slots = Vec::with_capacity(bodies.len() as usize);
        for (index, body) in (0..).zip(bodies.iter()) {
            let body = body?;
            self.check_ids(&body, index, Some(&body))?;
            slots.push([body.types.len(), body.consts.len(), body.links.len(), body.blocks.len()]);
        }
        for (index, instance) in (0..).zip(self.table::<Instance>().iter()) {
            let instance = instance?;
            self.check_ids(&instance, index, None)?;
            let Some(filled) = instance.filled else { continue };
            let expected = slots[filled.body.index()];
            let found = [filled.types.len(), filled.consts.len(), filled.links.len()];
            if let Some(kind) = (0..3).find(|&kind| found[kind] != expected[kind]) {
                let (id, limit) = (found[kind] as u32, expected[kind] as u32);
                return Err(Fault::Range { what: "number of slots", id, limit });
            }
            if let Some(block) = filled.dead.iter().find(|block| block.index() >= expected[3]) {
                return Err(Fault::Range { what: "dead block", id: block.0, limit: expected[3] as u32 });
            }
        }
        Ok(())
    }

    fn check_table<T: Record>(&self) -> Result<(), Fault> {
        (0..).zip(self.table::<T>().iter()).try_for_each(|(index, record)| self.check_ids(&record?, index, None))
    }

    fn check_ids<T: Record>(&self, record: &T, index: u32, body: Option<&Body>) -> Result<(), Fault> {
        let mut fault = None;
        record.walk(&mut |space, id| {
            let limit = match (space, body) {
                (Space::Str, _) => self.strings(),
                (Space::File, _) => self.table::<File>().len(),
                (Space::Span, _) => self.table::<Span>().len(),
                (Space::Def, _) => self.table::<Def>().len(),
                (Space::Ty, _) => self.table::<Type>().len(),
                (Space::Const, _) => self.table::<Const>().len(),
                (Space::Alloc, _) => self.table::<Alloc>().len(),
                (Space::Abi, _) => self.table::<Abi>().len(),
                (Space::Body, _) => self.table::<Body>().len(),
                (Space::Inst, _) => self.table::<Instance>().len(),
                (Space::Local, Some(body)) => body.locals.len() as u32,
                (Space::Block, Some(body)) => body.blocks.len() as u32,
                (Space::Scope, Some(body)) => body.scopes.len() as u32,
                (Space::TySlot, Some(body)) => body.types.len() as u32,
                (Space::ConstSlot, Some(body)) => body.consts.len() as u32,
                (Space::LinkSlot, Some(body)) => body.links.len() as u32,
                // The blocks an instance lists are checked against its body by the caller.
                (Space::Local | Space::Block | Space::Scope, None) => u32::MAX,
                (Space::TySlot | Space::ConstSlot | Space::LinkSlot, None) => u32::MAX,
            };
            if id >= limit && fault.is_none() {
                fault = Some(Fault::Dangling { record: T::NAME, index, to: space, id, limit });
            }
        });
        fault.map_or(Ok(()), Err)
    }
}

/// One table of an export.
pub struct Table<'a, T> {
    contents: &'a [u8],
    index: &'a [u8],
    of: PhantomData<T>,
}

impl<T> Clone for Table<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Table<'_, T> {}

impl<'a, T: Record> Table<'a, T> {
    pub fn len(&self) -> u32 {
        (self.index.len() as u32 / 4).saturating_sub(1)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, id: u32) -> Result<T, Fault> {
        let range = Fault::Range { what: T::NAME, id, limit: self.len() };
        let bounds = word_at(self.index, id as usize).zip(word_at(self.index, id as usize + 1));
        let (start, end) = bounds.ok_or(range.clone())?;
        let words = self.contents.get(start as usize * 4..end as usize * 4).ok_or(range)?;
        let mut cursor = Cursor::new(words);
        let record = T::get(&mut cursor)?;
        if cursor.left() > 0 {
            let expected = words.len() / 4;
            return Err(Fault::Length { what: T::NAME, index: id, expected, used: cursor.at() });
        }
        Ok(record)
    }

    pub fn iter(self) -> impl Iterator<Item = Result<T, Fault>> + use<'a, T> {
        (0..self.len()).map(move |id| self.get(id))
    }
}
