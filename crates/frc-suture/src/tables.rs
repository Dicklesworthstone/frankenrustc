//! What the loader of Linux reads: names, versions, their hash table and the dynamic section.

use crate::link::Known;
use crate::object::SymbolKind;
use crate::sections::{Output, find};
use std::collections::BTreeMap;

/// A name that the loader looks up.
pub(crate) struct Imported<'a> {
    /// The number of the name.
    pub number: u32,
    pub name: &'a [u8],
    pub is_weak: bool,
    pub kind: SymbolKind,
    pub version: Option<Version<'a>>,
}

/// A version of a library.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Version<'a> {
    pub library: &'a [u8],
    pub name: &'a [u8],
}

/// A name that libraries can use.
pub(crate) struct Exported<'a> {
    pub number: u32,
    pub name: &'a [u8],
    pub is_weak: bool,
    pub kind: SymbolKind,
    pub size: u64,
    pub other: u8,
}

/// The tables that do not depend on addresses, and what the others need.
pub(crate) struct Tables<'a> {
    /// Names of symbols, libraries and versions, each with a zero at its end.
    pub names: Vec<u8>,
    /// For each symbol the number of its version, if one of them has a version.
    pub versions: Vec<u8>,
    pub versions_needed: Vec<u8>,
    pub libraries_with_versions: u32,
    pub hash: Vec<u8>,
    /// The libraries that the program needs.
    pub libraries: Vec<&'a [u8]>,
    imports: Vec<Imported<'a>>,
    exports: Vec<Exported<'a>>,
    /// Where the names of the symbols are, and those of the libraries.
    name_places: Vec<u32>,
    library_places: Vec<u32>,
    run_path: Option<u32>,
    /// Whether these are the tables of a shared library, and where the name is that it has for others.
    is_library: bool,
    own_name: Option<u32>,
    /// Whether it needs a place right before the thread pointer. The loader has little room there for libraries that it
    /// loads later.
    pub has_fixed_threads: bool,
    /// The numbers of the symbols by the numbers of their names, ascending.
    by_number: Vec<(u32, u32)>,
}

impl<'a> Tables<'a> {
    /// `own_name` is for shared libraries alone, and empty if one has none.
    pub fn new(
        imports: Vec<Imported<'a>>,
        mut exports: Vec<Exported<'a>>,
        libraries: Vec<&'a [u8]>,
        run_path: &[u8],
        own_name: Option<&[u8]>,
    ) -> Self {
        // The hash table wants the names of a bucket next to each other. Names from elsewhere come first and are not in
        // it.
        let buckets = (exports.len() as u32 / 4).max(1);
        exports.sort_by_key(|export| (gnu_hash(export.name) % buckets, export.number));
        let first = 1 + imports.len() as u32;
        let hash = hash_table(&exports, buckets, first);

        let mut names = Names { bytes: vec![0], places: BTreeMap::new() };
        let mut versions = vec![0_u16];
        let mut needed: BTreeMap<&[u8], Vec<(&[u8], u16)>> = BTreeMap::new();
        let mut next = 2;
        for import in &imports {
            versions.push(import.version.map_or(1, |Version { library, name }| {
                let versions = needed.entry(library).or_default();
                match versions.iter().find(|(one, _)| *one == name) {
                    Some(&(_, number)) => number,
                    None => {
                        versions.push((name, next));
                        next += 1;
                        next - 1
                    }
                }
            }));
        }
        versions.extend(exports.iter().map(|_| 1));
        if needed.is_empty() {
            // The loader of glibc takes this table as a promise that there are versions, and crashes if there are none.
            versions.clear();
        }
        let mut versions_needed = Vec::new();
        for (n, (library, versions)) in needed.iter().enumerate() {
            let is_last = |n: usize, len: usize| n + 1 == len;
            let len = 16 * (1 + versions.len() as u32);
            // `Verneed`: version 1, how many, whose, where they are, and where the next one is.
            versions_needed.extend([1, versions.len() as u16].map(u16::to_le_bytes).concat());
            let step = if is_last(n, needed.len()) { 0 } else { len };
            versions_needed.extend([names.add(library), 16, step].map(u32::to_le_bytes).concat());
            for (n, (name, number)) in versions.iter().enumerate() {
                versions_needed.extend(old_hash(name).to_le_bytes());
                versions_needed.extend([0, *number].map(u16::to_le_bytes).concat());
                let step = if is_last(n, versions.len()) { 0 } else { 16 };
                versions_needed.extend([names.add(name), step].map(u32::to_le_bytes).concat());
            }
        }
        let symbols = imports.iter().map(|import| import.name).chain(exports.iter().map(|export| export.name));
        let name_places = symbols.map(|name| names.add(name)).collect();
        let library_places = libraries.iter().map(|name| names.add(name)).collect();
        let run_path = (!run_path.is_empty()).then(|| names.add(run_path));
        let is_library = own_name.is_some();
        let own_name = own_name.filter(|name| !name.is_empty()).map(|name| names.add(name));
        let numbers = imports.iter().map(|import| import.number).chain(exports.iter().map(|export| export.number));
        let mut by_number: Vec<_> = numbers.zip(1..).collect();
        by_number.sort_unstable();
        Tables {
            names: names.bytes,
            versions: versions.into_iter().flat_map(u16::to_le_bytes).collect(),
            versions_needed,
            libraries_with_versions: needed.len() as u32,
            hash,
            libraries,
            imports,
            exports,
            name_places,
            library_places,
            run_path,
            is_library,
            own_name,
            has_fixed_threads: false,
            by_number,
        }
    }

    /// How long the table of symbols is.
    pub fn symbols_len(&self) -> u64 {
        24 * (1 + self.imports.len() + self.exports.len()) as u64
    }

    /// The number of the symbol for a name.
    pub fn number(&self, name: u32) -> u32 {
        let place = self.by_number.binary_search_by_key(&name, |(name, _)| *name);
        self.by_number[place.expect("all names for the loader are in its table")].1
    }

    /// The table of symbols. `place_of` says where an exported name is: its address and the number of its section.
    pub fn symbols(&self, place_of: impl Fn(u32) -> (u64, u16)) -> Vec<u8> {
        let mut bytes = vec![0; 24];
        let (of_imports, of_exports) = self.name_places.split_at(self.imports.len());
        for (import, &name) in self.imports.iter().zip(of_imports) {
            let info = binding(import.is_weak) | import.kind.number();
            Symbol { name, info, other: 0, section: 0, value: 0, size: 0 }.write(&mut bytes);
        }
        for (export, &name) in self.exports.iter().zip(of_exports) {
            let (value, section) = place_of(export.number);
            let info = binding(export.is_weak) | export.kind.number();
            Symbol { name, info, other: export.other, section, value, size: export.size }.write(&mut bytes);
        }
        bytes
    }

    /// The dynamic section. Its length does not depend on the addresses.
    pub fn dynamic(&self, outputs: &[Output<'_>], known: &Known, addresses: &[u64], relative: u64) -> Vec<u8> {
        let mut entries: Vec<[u64; 2]> = self.library_places.iter().map(|&name| [1, name.into()]).collect();
        // `DT_SONAME` and `DT_RUNPATH`.
        entries.extend(self.own_name.map(|name| [14, name.into()]));
        entries.extend(self.run_path.map(|path| [29, path.into()]));
        // `DT_FLAGS` and `DT_FLAGS_1`: everything is looked up at the start (`BIND_NOW`), there are thread-local variables
        // with a fixed place (`STATIC_TLS`), and this is a program (`PIE`).
        let flags = 8 | if self.has_fixed_threads { 0x10 } else { 0 };
        let flags_1 = 1 | if self.is_library { 0 } else { 0x0800_0000 };
        entries.extend([[30, flags], [0x6fff_fffb, flags_1]]);
        if !self.is_library {
            // `DT_DEBUG`: a place where the loader leaves a note for debuggers.
            entries.push([21, 0]);
        }
        let mut table = |name: &[u8], tags: [Option<u64>; 3]| {
            let Some(output) = find(outputs, name) else { return };
            let values = [output.address, output.size, output.entry];
            entries.extend(tags.iter().zip(values).filter_map(|(tag, value)| Some([(*tag)?, value])));
        };
        table(b".rela.dyn", [Some(7), Some(8), Some(9)]);
        table(b".dynsym", [Some(6), None, Some(11)]);
        table(b".dynstr", [Some(5), Some(10), None]);
        table(b".gnu.hash", [Some(0x6fff_fef5), None, None]);
        table(b".preinit_array", [Some(32), Some(33), None]);
        table(b".init_array", [Some(25), Some(27), None]);
        table(b".fini_array", [Some(26), Some(28), None]);
        table(b".gnu.version", [Some(0x6fff_fff0), None, None]);
        table(b".gnu.version_r", [Some(0x6fff_fffe), None, None]);
        let address = |name: Option<u32>| name.map(|name| addresses.get(name as usize).copied().unwrap_or(0));
        entries.extend(address(known.init).map(|address| [12, address]));
        entries.extend(address(known.fini).map(|address| [13, address]));
        if self.libraries_with_versions > 0 {
            entries.push([0x6fff_ffff, self.libraries_with_versions.into()]);
        }
        entries.push([0x6fff_fff9, relative]);
        entries.push([0, 0]);
        entries.into_iter().flatten().flat_map(u64::to_le_bytes).collect()
    }
}

/// An entry of a table of symbols.
pub(crate) struct Symbol {
    pub name: u32,
    /// The binding in the upper half and the type in the lower one.
    pub info: u8,
    pub other: u8,
    pub section: u16,
    pub value: u64,
    pub size: u64,
}

impl Symbol {
    pub fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.name.to_le_bytes());
        out.extend([self.info, self.other]);
        out.extend(self.section.to_le_bytes());
        out.extend([self.value, self.size].map(u64::to_le_bytes).concat());
    }
}

fn binding(is_weak: bool) -> u8 {
    if is_weak { 2 << 4 } else { 1 << 4 }
}

/// A table of names in which each is only once.
struct Names<'a> {
    bytes: Vec<u8>,
    places: BTreeMap<&'a [u8], u32>,
}

impl<'a> Names<'a> {
    fn add(&mut self, name: &'a [u8]) -> u32 {
        *self.places.entry(name).or_insert_with(|| {
            let place = self.bytes.len() as u32;
            self.bytes.extend_from_slice(name);
            self.bytes.push(0);
            place
        })
    }
}

/// `DT_GNU_HASH`: a filter that says for most names that they are not here, buckets, and the hashes of all names. The
/// lowest bit of a hash marks the last one of its bucket.
fn hash_table(exports: &[Exported<'_>], buckets: u32, first: u32) -> Vec<u8> {
    const SHIFT: u32 = 26;
    let words = (exports.len() / 8).next_power_of_two();
    let mut filter = vec![0_u64; words];
    let mut starts = vec![0_u32; buckets as usize];
    let mut hashes = Vec::with_capacity(exports.len());
    for (n, export) in exports.iter().enumerate() {
        let hash = gnu_hash(export.name);
        filter[hash as usize / 64 % words] |= 1_u64 << (hash % 64) | 1_u64 << ((hash >> SHIFT) % 64);
        let start = &mut starts[(hash % buckets) as usize];
        if *start == 0 {
            *start = first + n as u32;
        }
        let is_last = exports.get(n + 1).is_none_or(|next| gnu_hash(next.name) % buckets != hash % buckets);
        hashes.push(hash & !1 | u32::from(is_last));
    }
    let mut bytes = [buckets, first, words as u32, SHIFT].map(u32::to_le_bytes).concat();
    bytes.extend(filter.into_iter().flat_map(u64::to_le_bytes));
    bytes.extend(starts.into_iter().chain(hashes).flat_map(u32::to_le_bytes));
    bytes
}

pub(crate) fn gnu_hash(name: &[u8]) -> u32 {
    name.iter().fold(5381, |hash: u32, &byte| hash.wrapping_mul(33).wrapping_add(byte.into()))
}

/// The hash function of the System V ABI, which versions still use.
fn old_hash(name: &[u8]) -> u32 {
    name.iter().fold(0, |hash: u32, &byte| {
        let hash = (hash << 4).wrapping_add(byte.into());
        let high = hash & 0xf000_0000;
        (hash ^ high >> 24) & !high
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hashes_are_those_of_the_specifications() {
        // From the description of the GNU format, and from the versions of glibc in any program.
        assert_eq!(gnu_hash(b""), 0x1505);
        assert_eq!(gnu_hash(b"printf"), 0x156b_2bb8);
        assert_eq!(gnu_hash(b"syscall"), 0xbac2_12a0);
        assert_eq!(old_hash(b"GLIBC_2.2.5"), 0x0969_1a75);
        assert_eq!(old_hash(b"GCC_3.0"), 0x0b79_2650);
    }

    #[test]
    fn the_loader_finds_every_name() {
        let names: Vec<String> = (0..100).map(|n| format!("name{n}")).collect();
        let export = |(number, name): (u32, &'_ String)| (number, name.clone());
        let list: Vec<(u32, String)> = (0..).zip(&names).map(export).collect();
        for count in [0, 1, 2, 7, 8, 9, 100] {
            let exports = list[..count].iter().map(|(number, name)| Exported {
                number: *number,
                name: name.as_bytes(),
                is_weak: false,
                kind: SymbolKind::Function,
                size: 0,
                other: 0,
            });
            let import =
                Imported { number: 1000, name: b"else", is_weak: false, kind: SymbolKind::Data, version: None };
            let tables = Tables::new(vec![import], exports.collect(), vec![], b"", None);
            let word = |at: usize| u32::from_le_bytes(tables.hash[at..at + 4].try_into().unwrap());
            let (buckets, first, words) = (word(0), word(4), word(8) as usize);
            // As in `do_lookup_x` of glibc.
            let look_up = |name: &[u8]| {
                let hash = gnu_hash(name);
                let at = 16 + 8 * (hash as usize / 64 % words);
                let filter = u64::from(word(at)) | u64::from(word(at + 4)) << 32;
                if filter >> (hash % 64) & filter >> ((hash >> word(12)) % 64) & 1 == 0 {
                    return None;
                }
                let buckets_at = 16 + 8 * words;
                let mut symbol = word(buckets_at + 4 * (hash % buckets) as usize);
                if symbol == 0 {
                    return None;
                }
                loop {
                    let entry = word(buckets_at + 4 * (buckets + symbol - first) as usize);
                    let place = tables.name_places[symbol as usize - 1] as usize;
                    if entry | 1 == hash | 1 && tables.names[place..].starts_with(&[name, b"\0"].concat()) {
                        return Some(symbol);
                    }
                    if entry & 1 == 1 {
                        return None;
                    }
                    symbol += 1;
                }
            };
            for (number, name) in &list {
                let wanted = ((*number as usize) < count).then(|| tables.number(*number));
                assert_eq!(look_up(name.as_bytes()), wanted, "{name} of {count}");
            }
            assert_eq!(look_up(b"else"), None);
        }
    }
}
