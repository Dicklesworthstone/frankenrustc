//! Shared libraries for Linux, as far as a linker looks into them: what the loader calls them, and what they define and
//! need.

use crate::elf::Processor;
use crate::object::{Fault, SymbolKind, name_at, section_type, sections, u16_at, u32_at, u64_at, whole};

/// A shared library.
#[derive(Clone, Debug)]
pub struct Library<'a> {
    /// What its code is for.
    pub processor: Processor,
    /// The name that a program asks the loader for. Without one it is the name of the file.
    pub name: Option<&'a [u8]>,
    /// The names of the libraries that the loader loads for this one.
    pub needed: Vec<&'a [u8]>,
    /// The names that other files can see, in the order of the file.
    pub symbols: Vec<LibrarySymbol<'a>>,
}

/// A name that a library defines or needs.
#[derive(Clone, Copy, Debug)]
pub struct LibrarySymbol<'a> {
    pub name: &'a [u8],
    /// Whether the library has it. Otherwise it needs it from another file.
    pub is_defined: bool,
    pub is_weak: bool,
    pub kind: SymbolKind,
    /// The version that a program gets which does not ask for one.
    pub version: Option<&'a [u8]>,
}

/// A symbol with this bit in its version is only for programs that ask for the version.
const HIDDEN: u16 = 0x8000;

impl<'a> Library<'a> {
    /// Reads the tables for the loader.
    pub fn read(file: &'a [u8]) -> Result<Library<'a>, Fault> {
        use Fault::Broken;
        let (processor, sections) = sections(file, 3, "not a shared library")?;
        let find = |kind| sections.iter().find(|section| section.kind == kind);
        let names_of = |link: u32| sections.get(link as usize).map(|section| section.bytes);
        let no_names = Broken("there is no section with the names of a library");

        let mut library = Library { processor, name: None, needed: Vec::new(), symbols: Vec::new() };
        if let Some(dynamic) = find(section_type::DYNAMIC) {
            let entries: &[[u8; 16]] = whole(dynamic.bytes, "the dynamic section ends inside of an entry")?;
            // The table ends with an empty entry.
            for entry in entries.iter().take_while(|entry| u64_at(&entry[..], 0) != 0) {
                let name = || {
                    let offset = u32::try_from(u64_at(entry, 8)).map_err(|_| Broken("a name without an end"))?;
                    name_at(names_of(dynamic.link).ok_or(no_names)?, offset)
                };
                match u64_at(entry, 0) {
                    // `DT_NEEDED` and `DT_SONAME`.
                    1 => library.needed.push(name()?),
                    14 => library.name = Some(name()?),
                    _ => {}
                }
            }
        }
        let versions = match find(section_type::VERSIONS_DEFINED) {
            Some(section) => defined_versions(section.bytes, names_of(section.link).ok_or(no_names)?)?,
            None => Vec::new(),
        };
        let Some(table) = find(section_type::LOADER_SYMBOLS) else { return Ok(library) };
        let names = names_of(table.link).ok_or(no_names)?;
        let symbols: &[[u8; 24]] = whole(table.bytes, "the table of symbols ends inside of one")?;
        let numbers: Option<&[[u8; 2]]> = match find(section_type::VERSIONS) {
            Some(section) => Some(whole(section.bytes, "the versions of symbols end inside of one")?),
            None => None,
        };
        if numbers.is_some_and(|numbers| numbers.len() != symbols.len()) {
            return Err(Broken("the versions do not fit the symbols"));
        }
        library.symbols.reserve(symbols.len());
        for (n, symbol) in symbols.iter().enumerate().skip(table.info as usize) {
            let is_defined = u16_at(symbol, 6) != 0;
            let number = numbers.map_or(1, |numbers| u16::from_le_bytes(numbers[n]));
            // 0 is for names that nobody else should see, 1 for names without a version.
            if is_defined && (number == 0 || number & HIDDEN != 0) {
                continue;
            }
            let version = match number {
                2.. if is_defined => {
                    let version = versions.get(usize::from(number)).copied().flatten();
                    Some(version.ok_or(Broken("a version that does not exist"))?)
                }
                _ => None,
            };
            library.symbols.push(LibrarySymbol {
                name: name_at(names, u32_at(symbol, 0))?,
                is_defined,
                is_weak: symbol[4] >> 4 == 2,
                kind: SymbolKind::read(symbol[4] & 15)?,
                version,
            });
        }
        Ok(library)
    }
}

/// The names of the versions that a library defines, by their numbers.
fn defined_versions<'a>(table: &[u8], names: &'a [u8]) -> Result<Vec<Option<&'a [u8]>>, Fault> {
    let entry = |at: usize, len: usize| {
        let entry = at.checked_add(len).and_then(|end| table.get(at..end));
        entry.ok_or(Fault::Broken("the versions of a library end inside of one"))
    };
    let mut versions = Vec::new();
    let mut at = 0;
    // Every step goes forward, so this ends.
    while at < table.len() {
        let version = entry(at, 20)?;
        let number = usize::from(u16_at(version, 4) & !HIDDEN);
        let name = entry(at.saturating_add(u32_at(version, 12) as usize), 8)?;
        if versions.len() <= number {
            versions.resize(number + 1, None);
        }
        versions[number] = Some(name_at(names, u32_at(name, 0))?);
        match u32_at(version, 16) {
            0 => break,
            step => at = at.saturating_add(step as usize),
        }
    }
    Ok(versions)
}
