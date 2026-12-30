//! A position-independent program or a shared library for Linux, made from objects and other shared libraries.
//!
//! [`link`] decides where everything is and makes the tables for the loader. The contents of the sections stay in the
//! files that they came in. [`Program`] copies and relocates them when a part of the program is written.
//!
//! What is said here about programs holds for shared libraries too, unless it says something else.

use crate::elf::Processor;
use crate::image::overlay;
use crate::layout::place;
use crate::object::{Fault, Place, SymbolKind, section_type};
use crate::parts::{Role, flags, section_in, select};
use crate::places::{CALL, Class, Places, Slot, Who, class_in};
use crate::resolve::{Choice, File, Input, Name, Names, Problem};
use crate::sections::{Output, Provided, Segment, find, head, output_name, place_outputs, segment_count, threads};
use crate::tables::{Exported, Imported, Tables, Version};
use crate::{Contents, Error};
use frc_spark::{Worker, par_map};
use std::collections::{BTreeMap, BTreeSet};

/// What the linker makes.
#[derive(Clone, Copy, Debug)]
pub enum Product<'o> {
    /// A program: the name of the function that the system calls, and the path of the loader.
    Program { entry: &'o [u8], interpreter: &'o [u8] },
    /// A shared library: what those who need it call it, or nothing, and the names that they can use. Without a list
    /// these are all that are not hidden.
    Library { name: &'o [u8], exports: Option<&'o [&'o [u8]]> },
}

/// What the program should be like.
#[derive(Clone, Debug)]
pub struct Options<'o> {
    pub product: Product<'o>,
    /// Names that are in the program even if nobody needs them.
    pub kept: &'o [&'o [u8]],
    /// Whether sections that nobody needs are in the program too.
    pub keeps_all: bool,
    /// What the program does not say to debuggers.
    pub strip: Strip,
    /// Where the loader looks for libraries first, with `:` between folders.
    pub run_path: &'o [u8],
    /// Whether it is an error if a library needs a name that nobody has.
    pub checks_libraries: bool,
    /// Whether there is a place for a digest of the contents.
    pub has_identifier: bool,
}

/// What is left out of a program, because it runs without it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strip {
    Nothing,
    /// The sections with debug information.
    Debug,
    /// These, and the table of symbols.
    All,
}

/// A program that can be written to a file, in any order.
pub struct Program<'a> {
    places: Places<'a>,
    /// Ascending, without overlaps.
    pieces: Vec<Piece>,
    /// The code in the file, to fill the gaps between functions with traps.
    code: std::ops::Range<u64>,
    len: u64,
    /// Where in the file the 20 bytes for a digest are, if the options ask for one.
    pub identifier: Option<u64>,
    /// The libraries that the loader loads first.
    pub needed: Vec<String>,
}

/// A part of the file.
struct Piece {
    offset: u64,
    len: u64,
    address: u64,
    source: Source,
}

enum Source {
    Made(Vec<u8>),
    Section { file: u32, section: u32 },
}

/// Names with a meaning for the linker.
pub(crate) struct Known {
    pub entry: Option<u32>,
    pub init: Option<u32>,
    pub fini: Option<u32>,
    /// Those that the options want to keep.
    pub kept: Vec<u32>,
    /// Names that the linker defines if nobody else does.
    pub provided: BTreeMap<u32, Provided>,
}

impl Known {
    fn find(inputs: &[Input<'_>], names: &Names<'_>, options: &Options<'_>) -> Known {
        let mut known = Known { entry: None, init: None, fini: None, kept: Vec::new(), provided: BTreeMap::new() };
        let is_here = |section: &[u8]| {
            inputs.iter().zip(&names.is_used).any(|(input, &is_used)| match &input.file {
                File::Object { object, .. } => is_used && object.sections.iter().any(|one| one.name == section),
                File::Library { .. } => false,
            })
        };
        let entry = match options.product {
            Product::Program { entry, .. } => Some(entry),
            Product::Library { .. } => None,
        };
        for (number, name) in (0..).zip(&names.names) {
            if options.kept.contains(&name.name) && matches!(name.choice, Choice::Object { .. }) {
                known.kept.push(number);
            }
            match name.choice {
                // Without the section, `__start_name` is a name like any other. If it is weak, its address is zero.
                Choice::Undefined if section_in(name.name).is_some_and(|section| !is_here(section)) => {}
                Choice::Undefined => {
                    known.provided.extend(Provided::by_name(name.name).map(|provided| (number, provided)));
                }
                Choice::Object { .. } if Some(name.name) == entry => known.entry = Some(number),
                Choice::Object { .. } if name.name == b"_init" => known.init = Some(number),
                Choice::Object { .. } if name.name == b"_fini" => known.fini = Some(number),
                _ => {}
            }
        }
        known
    }
}

/// Links a program. The names come from [`resolve`](crate::resolve::resolve).
pub fn link<'a>(
    w: &Worker,
    inputs: &'a [Input<'a>],
    names: &'a Names<'a>,
    options: &Options<'_>,
) -> Result<Program<'a>, Problem> {
    if let Some(input) = inputs.iter().find(|input| input.processor() != Processor::X64) {
        let fault = Fault::Unsupported("linking for this processor");
        return Err(Problem::File { file: input.name.clone(), fault });
    }
    let known = Known::find(inputs, names, options);
    let (is_library, interpreter) = match options.product {
        Product::Program { interpreter, .. } => (false, interpreter),
        Product::Library { .. } => (true, &b""[..]),
    };
    if !is_library && known.entry.is_none() {
        return Err(Problem::Program("nobody defines the entry point"));
    }
    if options.checks_libraries {
        check_libraries(inputs, names, &known)?;
    }
    let numbers: Vec<u32> = (0..names.names.len() as u32).collect();
    let files: Vec<u32> = (0..inputs.len() as u32).collect();

    // Others can use these names, so nobody knows whether they are needed.
    let list = match options.product {
        Product::Library { exports, .. } => exports.map(|names| names.iter().copied().collect::<BTreeSet<_>>()),
        Product::Program { .. } => None,
    };
    let mut missing = list.clone().unwrap_or_default();
    let mut is_exported = vec![false; names.names.len()];
    for (name, is_exported) in names.names.iter().zip(&mut is_exported) {
        if matches!(name.choice, Choice::Object { .. }) {
            let is_open =
                if is_library { list.as_ref().is_none_or(|list| list.contains(name.name)) } else { name.is_shared };
            *is_exported = is_open && matches!(name.visibility, 0 | 3);
            if is_open && list.is_some() {
                missing.remove(name.name);
            }
        }
    }
    if let Some(name) = missing.first() {
        let (name, file) = (String::from_utf8_lossy(name).into_owned(), "the list of exported names".to_owned());
        return Err(Problem::Undefined { name, by: None, file });
    }
    let exports: Vec<u32> = numbers.iter().filter(|&&number| is_exported[number as usize]).copied().collect();
    let mut roots = exports.clone();
    roots.extend([known.entry, known.init, known.fini].into_iter().flatten());
    roots.extend(&known.kept);
    let selection = select(w, inputs, names, &roots, options)?;

    let has_libraries = inputs.iter().any(|input| matches!(input.file, File::Library { .. }));
    let classes = par_map(
        w,
        &numbers,
        |_| 20,
        |_, number| {
            let name = &names.names[*number as usize];
            match name.choice {
                Choice::Object { file, symbol } => {
                    let class = class_in(inputs, &selection, file as usize, symbol)?;
                    // The program or a library before this one may have the name too, and then theirs counts for all.
                    let is_open = is_library && is_exported[*number as usize] && name.visibility == 0;
                    Ok(if is_open { Class::Import } else { class })
                }
                Choice::Library { .. } => Ok(Class::Import),
                Choice::Undefined if known.provided.get(number) == Some(&Provided::Threads) => Ok(Class::ThreadLocal),
                Choice::Undefined if known.provided.contains_key(number) => Ok(Class::Placed),
                // Whoever loads the library may have it.
                Choice::Undefined if is_library && name.visibility == 0 => Ok(Class::Import),
                // A newer version of a library may have it when the program runs.
                Choice::Undefined if name.is_weak && name.visibility == 0 && has_libraries => Ok(Class::Import),
                Choice::Undefined => Ok(Class::Absolute),
            }
        },
    );
    let mut places = Places {
        inputs,
        names,
        selection,
        classes: classes.into_iter().collect::<Result<_, Problem>>()?,
        is_library,
        is_exported,
        has_list: list.is_some(),
        addresses: Vec::new(),
        sections: Vec::new(),
        slots: Vec::new(),
        calls: Vec::new(),
        got: 0,
        plt: 0,
        threads: (0, 0),
    };

    // What the code needs from us and from the loader.
    let sections = |file: u32| places.selection.parts[file as usize].roles.len() as u32;
    let uses = par_map(w, &files, |&file| 100 + 200 * sections(file), |_, &file| places.uses(file, &known));
    let uses = uses.into_iter().collect::<Result<Vec<_>, Problem>>()?;
    let mut calls: Vec<u32> = uses.iter().flat_map(|uses| &uses.calls).copied().collect();
    calls.sort_unstable();
    calls.dedup();
    let mut slots: Vec<Slot> = uses.iter().flat_map(|uses| &uses.slots).copied().collect();
    slots.extend(calls.iter().map(|&name| Slot::Address(Who::Name(name))));
    slots.sort_unstable();
    slots.dedup();
    let dynamic: Vec<_> = uses.into_iter().flat_map(|uses| uses.dynamic).collect();
    let mut imports: BTreeSet<u32> = dynamic.iter().filter_map(|one| one.import).collect();
    imports.extend(slots.iter().filter_map(|slot| slot.who()?.name()).filter(|&name| places.is_import(name)));
    // The loader has these names from us, even if it looks for them elsewhere first.
    imports.retain(|&name| !places.is_exported[name as usize]);
    (places.slots, places.calls) = (slots, calls);
    let tables = tables(&places, &imports, &exports, options);

    // The sections of the program, and how long the ones are that we make.
    let cost = |&file: &u32| 100 + 40 * places.selection.parts[file as usize].roles.len() as u32;
    let frames = par_map(w, &files, cost, |_, &file| places.selection.frames(file as usize));
    let kept = |file: usize| {
        let all = &places.selection.parts[file].frames;
        frames[file].iter().map(move |&n| &all[n as usize])
    };
    let frame_sizes: Vec<u64> =
        (0..inputs.len()).map(|file| kept(file).map(|frame| u64::from(frame.len)).sum()).collect();
    let functions = (0..inputs.len()).flat_map(kept).filter(|frame| frame.function.is_some()).count() as u64;
    let records = frame_sizes.iter().sum::<u64>() + 4;
    let loads = dynamic.len() as u64 + places.slots.iter().map(|&slot| places.loads(slot)).sum::<u64>();
    let words = places.slots.iter().map(|slot| slot.words()).sum::<u64>();
    let calls = places.calls.len() as u64;
    let (read, run, write) = (flags::ALLOC, flags::ALLOC | flags::EXECUTE, flags::ALLOC | flags::WRITE);
    let mut outputs = join_sections(w, &places, &files);
    let interpreter_len = if is_library { 0 } else { interpreter.len() as u64 + 1 };
    let made = [
        Output::new(b".interp", section_type::BITS, read, 1, 0, interpreter_len),
        Output::new(b".note.gnu.build-id", section_type::NOTE, read, 4, 0, if options.has_identifier { 36 } else { 0 }),
        Output::new(b".dynsym", section_type::LOADER_SYMBOLS, read, 8, 24, tables.symbols_len()),
        Output::new(b".gnu.version", section_type::VERSIONS, read, 2, 2, tables.versions.len() as u64),
        Output::new(b".gnu.version_r", section_type::VERSIONS_NEEDED, read, 8, 0, tables.versions_needed.len() as u64),
        Output::new(b".gnu.hash", section_type::LOADER_HASH, read, 8, 0, tables.hash.len() as u64),
        Output::new(b".dynstr", section_type::STRINGS, read, 1, 0, tables.names.len() as u64),
        Output::new(b".rela.dyn", section_type::RELOCATIONS, read, 8, 24, 24 * loads),
        Output::new(b".eh_frame_hdr", section_type::BITS, read, 4, 0, 12 + 8 * functions),
        Output::new(b".eh_frame", section_type::BITS, read, 8, 0, records),
        Output::new(b".plt", section_type::BITS, run, 16, CALL, CALL * calls),
        // How long this one is depends on which of the others there are.
        Output::new(b".dynamic", section_type::DYNAMIC, write, 8, 16, 16),
        Output::new(b".got", section_type::BITS, write, 8, 8, 8 * words),
    ];
    outputs.extend(made.into_iter().filter(|output| output.size > 0));
    outputs.sort_by_key(Output::rank);
    let len = tables.dynamic(&outputs, &known, &[], 0).len() as u64;
    outputs.iter_mut().filter(|output| output.name == b".dynamic").for_each(|output| output.size = len);

    // The addresses.
    let headers = 64 + 56 * segment_count(&outputs);
    let mut offset = place_outputs(&mut outputs, headers);
    places.got = find(&outputs, b".got").map_or(0, |output| output.address);
    places.plt = find(&outputs, b".plt").map_or(0, |output| output.address);
    places.threads = threads(&outputs);
    let count = places.selection.parts.iter().map(|parts| parts.roles.len()).sum();
    let mut addresses = vec![0; count];
    let mut output_of = vec![0_u32; count];
    for (n, output) in (1..).zip(&outputs) {
        for (&(file, section), place) in output.chunks.iter().zip(&output.places) {
            let number = places.number_of(file, section);
            (addresses[number], output_of[number]) = (output.address + place, n);
        }
    }
    places.sections = addresses;
    places.addresses = par_map(
        w,
        &numbers,
        |_| 20,
        |_, number| match (names.names[*number as usize].choice, known.provided.get(number)) {
            (Choice::Object { file, symbol }, _) => places.address_in(file, symbol),
            (Choice::Undefined, Some(provided)) => provided.address(&outputs),
            _ => 0,
        },
    );

    // The contents of everything that depends on them. Debuggers get their symbols at the end of the file.
    let has_symbols = options.strip != Strip::All;
    let cost = |&file: &u32| 100 + 60 * places.object(file).map_or(0, |object| object.symbol_count() as u32);
    let of_files: &[u32] = if has_symbols { &files } else { &[] };
    let symbols = par_map(w, of_files, cost, |_, &file| places.symbols(file, &output_of, &outputs));
    let (symbol_table, symbol_names, locals) = join_symbols(&symbols);
    if has_symbols {
        outputs.push(Output::new(b".symtab", section_type::SYMBOLS, 0, 8, 24, symbol_table.len() as u64));
        outputs.push(Output::new(b".strtab", section_type::STRINGS, 0, 1, 0, symbol_names.len() as u64));
    }
    outputs.push(Output::new(b".shstrtab", section_type::STRINGS, 0, 1, 0, 0));
    let mut section_names = vec![0];
    let mut name_places = Vec::with_capacity(outputs.len());
    for output in &outputs {
        name_places.push(section_names.len() as u32);
        section_names.extend_from_slice(output.name);
        section_names.push(0);
    }
    for output in &mut outputs {
        if output.name == b".shstrtab" {
            output.size = section_names.len() as u64;
        }
        if matches!(output.name, b".symtab" | b".strtab" | b".shstrtab") {
            output.offset = offset.next_multiple_of(output.align);
            offset = output.offset + output.size;
        }
    }
    let section_table = offset.next_multiple_of(8);

    let frame_table = find(&outputs, b".eh_frame").map_or(0, |output| output.address);
    let mut start = frame_table;
    let mut starts = Vec::with_capacity(files.len());
    for (&file, size) in files.iter().zip(&frame_sizes) {
        starts.push((file, start));
        start += size;
    }
    let cost = |&(file, _): &(u32, u64)| 100 + 50 * frames[file as usize].len() as u32;
    let parts = par_map(w, &starts, cost, |_, &(file, start)| places.frames(file, &frames[file as usize], start));
    let mut frame_bytes = Vec::with_capacity(records as usize);
    let mut index = Vec::with_capacity(functions as usize);
    for part in parts {
        let part = part?;
        frame_bytes.extend(part.bytes);
        index.extend(part.functions);
    }
    // The end of the table.
    frame_bytes.extend([0; 4]);
    let index_at = find(&outputs, b".eh_frame_hdr").map_or(0, |output| output.address);
    let index = frame_index(index_at, frame_table, index);
    let index = index.ok_or(Problem::Program("the unwind tables are too far from the code"))?;

    let exported = |name: u32| {
        let Choice::Object { file, symbol } = names.names[name as usize].choice else { return (0, 0) };
        let address = places.addresses[name as usize];
        let Some(object) = places.object(file) else { return (0, 0) };
        let Ok((Place::Section(section), ..)) = object.place(symbol) else { return (address, 0xfff1) };
        let is_thread_local = object.sections[section as usize].flags & flags::THREAD_LOCAL != 0;
        let start = if is_thread_local { places.threads.0 } else { 0 };
        (address - start, output_of[places.number_of(file, section)] as u16)
    };
    let (got, of_slots) = places.got(&tables);
    let (loads, relative) = places.loader_table(&dynamic, of_slots, &tables);
    let plt = places.plt().ok_or(Problem::Program("the table of addresses is too far from the code"))?;
    let identifier = [&[4, 20, 3].map(u32::to_le_bytes).concat()[..], b"GNU\0", &[0; 20]].concat();
    let contents: [(&[u8], Vec<u8>); 16] = [
        (b".interp", [interpreter, b"\0"].concat()),
        (b".note.gnu.build-id", identifier),
        (b".dynsym", tables.symbols(exported)),
        (b".gnu.version", tables.versions.clone()),
        (b".gnu.version_r", tables.versions_needed.clone()),
        (b".gnu.hash", tables.hash.clone()),
        (b".dynstr", tables.names.clone()),
        (b".rela.dyn", loads),
        (b".eh_frame_hdr", index),
        (b".eh_frame", frame_bytes),
        (b".plt", plt),
        (b".dynamic", tables.dynamic(&outputs, &known, &places.addresses, relative)),
        (b".got", got),
        (b".symtab", symbol_table),
        (b".strtab", symbol_names),
        (b".shstrtab", section_names),
    ];

    let number_of = |name: &[u8]| outputs.iter().position(|output| output.name == name).map_or(0, |n| n as u32 + 1);
    let mut headers = vec![0; 64];
    for (output, name) in outputs.iter().zip(&name_places) {
        let (link, info) = match output.name {
            b".dynsym" => (number_of(b".dynstr"), 1),
            b".gnu.version" | b".gnu.hash" | b".rela.dyn" => (number_of(b".dynsym"), 0),
            b".gnu.version_r" => (number_of(b".dynstr"), tables.libraries_with_versions),
            b".dynamic" => (number_of(b".dynstr"), 0),
            b".symtab" => (number_of(b".strtab"), locals),
            _ => (0, 0),
        };
        headers.extend([*name, output.kind].map(u32::to_le_bytes).concat());
        // Groups and the rest are for linkers.
        let flags = output.flags & (flags::WRITE | flags::ALLOC | flags::EXECUTE | flags::THREAD_LOCAL);
        headers.extend([flags, output.address, output.offset, output.size].map(u64::to_le_bytes).concat());
        headers.extend([link, info].map(u32::to_le_bytes).concat());
        headers.extend([output.align, output.entry].map(u64::to_le_bytes).concat());
    }
    let entry = known.entry.map_or(0, |entry| places.addresses[entry as usize]);
    let head = head(&outputs, entry, section_table, number_of(b".shstrtab"));

    let len = section_table + headers.len() as u64;
    let mut pieces = Vec::new();
    let mut add = |offset, address, bytes: Vec<u8>| {
        pieces.push(Piece { offset, len: bytes.len() as u64, address, source: Source::Made(bytes) });
    };
    add(0, 0, head);
    add(section_table, 0, headers);
    for (name, bytes) in contents {
        if let Some(output) = find(&outputs, name) {
            assert_eq!(output.size, bytes.len() as u64, "{}", String::from_utf8_lossy(name));
            add(output.offset, output.address, bytes);
        }
    }
    for output in outputs.iter().filter(|output| !output.is_empty_in_file()) {
        for (&(file, section), place) in output.chunks.iter().zip(&output.places) {
            let len = places.object(file).map_or(0, |object| object.sections[section as usize].size);
            let source = Source::Section { file, section };
            pieces.push(Piece { offset: output.offset + place, len, address: output.address + place, source });
        }
    }
    pieces.retain(|piece| piece.len > 0);
    pieces.sort_unstable_by_key(|piece| piece.offset);
    let code = outputs.iter().filter(|output| output.segment() == Segment::Execute);
    let start = code.clone().map(|output| output.offset).min().unwrap_or(0);
    let code = start..code.map(|output| output.offset + output.size).max().unwrap_or(0);
    let identifier = find(&outputs, b".note.gnu.build-id").filter(|_| options.has_identifier);
    let identifier = identifier.map(|output| output.offset + 16);
    let needed = tables.libraries.iter().map(|name| String::from_utf8_lossy(name).into_owned()).collect();
    Ok(Program { places, pieces, code, len, identifier, needed })
}

/// What the loader calls a library: the name in it, or that of its file.
fn loader_name<'a>(input: &'a Input<'a>) -> &'a [u8] {
    let path = input.name.as_bytes();
    let file_name = path.rsplit(|&byte| byte == b'/').next().unwrap_or(path);
    match &input.file {
        File::Library { library, .. } => library.name.unwrap_or(file_name),
        File::Object { .. } => file_name,
    }
}

/// Libraries need names too. If all the libraries that one of them needs are here, somebody must have its names.
fn check_libraries(inputs: &[Input<'_>], names: &Names<'_>, known: &Known) -> Result<(), Problem> {
    let libraries = || inputs.iter().enumerate().filter(|(_, input)| matches!(input.file, File::Library { .. }));
    let all: BTreeSet<&[u8]> = libraries().map(|(_, input)| loader_name(input)).collect();
    // The names that some library has. The loader finds them there, whatever the program does.
    let mut is_there = vec![false; names.names.len()];
    for (file, input) in libraries() {
        let File::Library { library, .. } = &input.file else { continue };
        for (symbol, &number) in library.symbols.iter().zip(&names.numbers[file]) {
            is_there[number as usize] |= symbol.is_defined;
        }
    }
    for (file, input) in libraries() {
        let File::Library { library, .. } = &input.file else { continue };
        if !library.needed.iter().all(|needed| all.contains(needed)) {
            continue;
        }
        for (symbol, number) in library.symbols.iter().zip(&names.numbers[file]) {
            if symbol.is_defined || symbol.is_weak || is_there[*number as usize] {
                continue;
            }
            let name = &names.names[*number as usize];
            let text = || String::from_utf8_lossy(name.name).into_owned();
            match name.choice {
                Choice::Undefined if !name.is_weak && !known.provided.contains_key(number) => {
                    return Err(Problem::Undefined { name: text(), by: None, file: input.name.clone() });
                }
                Choice::Object { file: owner, .. } if matches!(name.visibility, 1 | 2) => {
                    let files = [owner as usize, file].map(|file| inputs[file].name.clone());
                    return Err(Problem::Hidden { name: text(), files });
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// The names for the loader, with their libraries and versions.
fn tables<'a>(places: &Places<'a>, imports: &BTreeSet<u32>, exports: &[u32], options: &Options<'_>) -> Tables<'a> {
    let library = |file: usize| match &places.inputs[file].file {
        File::Library { library, as_needed } => Some((library, *as_needed)),
        File::Object { .. } => None,
    };
    let name_of = |file: usize| loader_name(&places.inputs[file]);
    // A library is needed if somebody cannot do without something in it, or if the command line says so.
    let mut is_needed: Vec<bool> =
        (0..places.inputs.len()).map(|file| library(file).is_some_and(|(_, as_needed)| !as_needed)).collect();
    for &name in imports {
        let Name { choice, is_weak, .. } = places.names.names[name as usize];
        if let (Choice::Library { file, .. }, false) = (choice, is_weak) {
            is_needed[file as usize] = true;
        }
    }
    let mut libraries: Vec<&'a [u8]> = Vec::new();
    for file in (0..places.inputs.len()).filter(|&file| is_needed[file]) {
        if !libraries.contains(&name_of(file)) {
            libraries.push(name_of(file));
        }
    }
    let imports = imports.iter().map(|&number| {
        let Name { name, choice, is_weak, .. } = places.names.names[number as usize];
        let mut import = Imported { number, name, is_weak, kind: SymbolKind::Unknown, version: None };
        if let Choice::Library { file, symbol } = choice
            && let Some((library, _)) = library(file as usize)
        {
            let symbol = &library.symbols[symbol as usize];
            // Whether the library chooses the function when it is loaded is its own business.
            import.kind = if symbol.kind == SymbolKind::Indirect { SymbolKind::Function } else { symbol.kind };
            // A library that is not loaded still tells what the name is, but no version of it can be asked for.
            if is_needed[file as usize] {
                import.version = symbol.version.map(|name| Version { library: name_of(file as usize), name });
            }
        }
        import
    });
    let exports = exports.iter().filter_map(|&number| {
        let Name { name, choice, is_weak, visibility, .. } = places.names.names[number as usize];
        let Choice::Object { file, symbol } = choice else { return None };
        let symbol = places.object(file)?.symbol(symbol).ok()?;
        Some(Exported { number, name, is_weak, kind: symbol.kind, size: symbol.size, other: visibility })
    });
    let own_name = match options.product {
        Product::Program { .. } => None,
        Product::Library { name, .. } => Some(name),
    };
    let mut tables = Tables::new(imports.collect(), exports.collect(), libraries, options.run_path, own_name);
    tables.has_fixed_threads = places.is_library && places.slots.iter().any(|slot| matches!(slot, Slot::Offset(_)));
    tables
}

/// The sections of the program that come from files. They have sizes but no addresses yet.
fn join_sections<'a>(w: &Worker, places: &Places<'a>, files: &[u32]) -> Vec<Output<'a>> {
    let cost = |&file: &u32| 100 + 40 * places.selection.parts[file as usize].roles.len() as u32;
    let per_file = par_map(w, files, cost, |_, &file| {
        let mut outputs: Vec<Output<'a>> = Vec::new();
        let Some(object) = places.object(file) else { return outputs };
        for (n, section) in object.sections.iter().enumerate() {
            let role = places.selection.parts[file as usize].roles[n];
            if matches!(role, Role::Nothing | Role::Frames) || !places.selection.has(file as usize, n as u32) {
                continue;
            }
            let name = output_name(section.name);
            let place = outputs.iter().position(|output| output.name == name).unwrap_or_else(|| {
                outputs.push(Output::new(name, section.kind, section.flags, 1, section.entry, 0));
                outputs.len() - 1
            });
            outputs[place].join(section.kind, section.flags, section.align, section.entry);
            outputs[place].chunks.push((file, n as u32));
        }
        outputs
    });
    let mut outputs: Vec<Output<'a>> = Vec::new();
    let mut by_name: BTreeMap<&[u8], usize> = BTreeMap::new();
    for part in per_file.into_iter().flatten() {
        let place = *by_name.entry(part.name).or_insert_with(|| {
            outputs.push(Output::new(part.name, part.kind, part.flags, 1, part.entry, 0));
            outputs.len() - 1
        });
        outputs[place].join(part.kind, part.flags, part.align, part.entry);
        outputs[place].chunks.extend(part.chunks);
    }
    let section = |&(file, section): &(u32, u32)| {
        &places.object(file).expect("only objects have sections").sections[section as usize]
    };
    for output in &mut outputs {
        if matches!(output.kind, section_type::INIT_ARRAY | section_type::FINI_ARRAY | section_type::PREINIT_ARRAY) {
            // The number in the name says when: low ones first, and those without one last.
            output.chunks.sort_by_key(|chunk| {
                let number = section(chunk).name.rsplit(|&byte| byte == b'.').next();
                number.and_then(|number| str::from_utf8(number).ok()?.parse().ok()).unwrap_or(u32::MAX)
            });
        }
        let layout = place(w, 0, &output.chunks, |chunk| (section(chunk).size, section(chunk).align));
        (output.places, output.size) = (layout.addresses, layout.end);
    }
    outputs
}

/// Joins the symbols of all files. Returns the table, the names, and how many symbols are local.
fn join_symbols(parts: &[[Vec<u8>; 3]]) -> (Vec<u8>, Vec<u8>, u32) {
    let len = |n: usize| parts.iter().map(|part| part[n].len()).sum::<usize>();
    let mut table = Vec::with_capacity(24 + len(0) + len(1));
    let mut names = Vec::with_capacity(1 + len(2));
    table.extend([0; 24]);
    for n in [0, 1] {
        // An empty name comes first.
        let mut first = 1;
        for part in parts {
            let start = table.len();
            table.extend(&part[n]);
            for symbol in table[start..].as_chunks_mut::<24>().0 {
                let name = u32::from_le_bytes([symbol[0], symbol[1], symbol[2], symbol[3]]) + first;
                symbol[..4].copy_from_slice(&name.to_le_bytes());
            }
            first += part[2].len() as u32;
        }
    }
    names.push(0);
    parts.iter().for_each(|part| names.extend(&part[2]));
    (table, names, 1 + len(0) as u32 / 24)
}

/// `.eh_frame_hdr` at the address `at`: for each function, where it starts and where its record is, sorted.
fn frame_index(at: u64, records: u64, mut functions: Vec<(u64, u64)>) -> Option<Vec<u8>> {
    functions.sort_unstable();
    let distance = |to: u64, from: u64| Some(i32::try_from(to.wrapping_sub(from) as i64).ok()?.to_le_bytes());
    // Version 1, then how the numbers are written: the distance from the field, how many in 32 bits, and distances from
    // the start of this table.
    let mut bytes = vec![1, 0x1b, 0x03, 0x3b];
    bytes.extend(distance(records, at + 4)?);
    bytes.extend((functions.len() as u32).to_le_bytes());
    for (function, record) in functions {
        bytes.extend(distance(function, at)?);
        bytes.extend(distance(record, at)?);
    }
    Some(bytes)
}

impl Contents for Program<'_> {
    fn size(&self) -> u64 {
        self.len
    }

    fn fill(&self, offset: u64, out: &mut [u8]) -> Result<(), Error> {
        let end = offset + out.len() as u64;
        out.fill(0);
        let (from, to) = (self.code.start.max(offset), self.code.end.min(end));
        if from < to {
            // `int3`, so that a jump to nowhere stops there.
            out[(from - offset) as usize..(to - offset) as usize].fill(0xcc);
        }
        let first = self.pieces.partition_point(|piece| piece.offset + piece.len <= offset);
        for piece in self.pieces[first..].iter().take_while(|piece| piece.offset < end) {
            match piece.source {
                Source::Made(ref bytes) => overlay(piece.offset, bytes, offset, out),
                Source::Section { file, section } => self
                    .section(file, section, piece, offset, out)
                    .map_err(|(at, why)| Error::Link(self.places.relocation_problem(file, section, at, why)))?,
            }
        }
        Ok(())
    }
}

impl Program<'_> {
    /// Writes the part of a section that lies in `out`, which starts at `offset` in the file.
    fn section(
        &self,
        file: u32,
        number: u32,
        piece: &Piece,
        offset: u64,
        out: &mut [u8],
    ) -> Result<(), (u64, &'static str)> {
        let Some(object) = self.places.object(file) else { return Ok(()) };
        let section = &object.sections[number as usize];
        overlay(piece.offset, section.bytes, offset, out);
        // Two zeros would end a list of ranges, so there a missing function is at 1.
        let is_debug = section.flags & flags::ALLOC == 0;
        let gone = is_debug.then(|| u64::from(matches!(section.name, b".debug_ranges" | b".debug_loc")));
        // The bytes of the section that lie in `out`. A field may start up to seven bytes before.
        let from = offset.saturating_sub(piece.offset);
        let to = (offset + out.len() as u64 - piece.offset).min(section.size);
        for relocation in object.relocations_in(number as usize, from.saturating_sub(7)..to) {
            let relocation = relocation.map_err(|_| (0, "a broken relocation"))?;
            let at = relocation.at;
            // The field may lie across the border, so it is changed in a copy.
            let bytes = section.bytes.get(at as usize..).unwrap_or_default();
            let len = bytes.len().min(8);
            let mut field = [0; 8];
            field[..len].copy_from_slice(&bytes[..len]);
            let len = self
                .places
                .relocate(file, object, relocation, piece.address + at, &mut field[..len], gone)
                .map_err(|why| (at, why))?;
            overlay(piece.offset + at, &field[..len], offset, out);
        }
        Ok(())
    }
}
