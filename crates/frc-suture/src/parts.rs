//! Which parts of the objects a program contains.
//!
//! A section is in if something needs it, starting from the entry point. What nobody needs is left out, and with it the
//! unwind tables for it.

use crate::link::{Options, Strip};
use crate::object::{Fault, Object, Place, Relocation, Section, section_type, u32_at};
use crate::resolve::{Choice, File, Input, Names, Problem};
use frc_spark::{Worker, par_map};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};

/// `sh_flags`.
pub(crate) mod flags {
    pub const WRITE: u64 = 1;
    pub const ALLOC: u64 = 2;
    pub const EXECUTE: u64 = 4;
    pub const GROUP: u64 = 0x200;
    pub const THREAD_LOCAL: u64 = 0x400;
    pub const RETAIN: u64 = 0x20_0000;
    pub const EXCLUDE: u64 = 0x8000_0000;
    /// Those above, and `MERGE`, `STRINGS`, `INFO_LINK` and `LINK_ORDER`. We join sections that could be merged as they
    /// are, which is right and takes more space.
    pub const KNOWN: u64 =
        WRITE | ALLOC | EXECUTE | 0x10 | 0x20 | 0x40 | 0x80 | GROUP | THREAD_LOCAL | RETAIN | EXCLUDE;
}

/// What a linker does with a section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Role {
    /// It is for the linker, or another linker has no use for it either.
    Nothing,
    /// It is in the program if something needs it.
    Wanted,
    /// It is in every program that contains the object.
    Always,
    /// `.eh_frame`: each record is in if its function is.
    Frames,
    /// For debuggers. The program does not load it.
    Debug,
}

fn role(section: &Section<'_>) -> Result<Role, Fault> {
    use Fault::Unsupported;
    let Section { name, kind, flags, .. } = *section;
    match kind {
        0 | section_type::SYMBOLS | section_type::STRINGS | section_type::RELOCATIONS => return Ok(Role::Nothing),
        section_type::GROUP | section_type::WIDE_NUMBERS | section_type::ADDRESSES_TAKEN => return Ok(Role::Nothing),
        section_type::BITS | section_type::NO_BITS | section_type::NOTE | section_type::UNWIND_X64 => {}
        section_type::INIT_ARRAY | section_type::FINI_ARRAY | section_type::PREINIT_ARRAY => {}
        _ => return Err(Unsupported("a section of an unknown type")),
    }
    if flags & flags::EXCLUDE != 0 || matches!(name, b".note.GNU-stack" | b".note.gnu.property") {
        // The second one lists features of the processor that all files must support. Without it, none is used.
        return Ok(Role::Nothing);
    }
    if flags & !flags::KNOWN != 0 {
        return Err(Unsupported("a section with unknown flags"));
    }
    if flags & flags::ALLOC == 0 {
        return Ok(Role::Debug);
    }
    if name == b".eh_frame" {
        return Ok(Role::Frames);
    }
    if [&b".ctors"[..], b".dtors"].iter().any(|old| name.starts_with(old)) {
        return Err(Unsupported("constructors in the old form"));
    }
    let is_note = kind == section_type::NOTE && flags & flags::GROUP == 0;
    let is_array = matches!(kind, section_type::INIT_ARRAY | section_type::FINI_ARRAY | section_type::PREINIT_ARRAY);
    let is_kept = is_note || is_array || flags & flags::RETAIN != 0 || matches!(name, b".init" | b".fini");
    Ok(if is_kept { Role::Always } else { Role::Wanted })
}

/// A record of `.eh_frame`: how to unwind one function (FDE), or what several of those share (CIE).
#[derive(Clone, Debug)]
pub(crate) struct Frame {
    /// The number of the section that it is in.
    pub section: u32,
    /// Where it starts there, and how long it is.
    pub at: u32,
    pub len: u32,
    /// The relocations in it, as a part of those of the section.
    pub relocations: std::ops::Range<u32>,
    /// The number of the record it refers to, and the section of its function. `None` if it is a shared one itself.
    pub function: Option<(u32, u32)>,
}

/// What a linker has to know about an object besides its symbols.
#[derive(Debug, Default)]
pub(crate) struct Parts {
    pub roles: Vec<Role>,
    /// The records, those of a section together and in their order.
    pub frames: Vec<Frame>,
    /// The section of a function and the number of its record, ascending.
    of_function: Vec<(u32, u32)>,
    /// For each group its sections, to keep them together.
    groups: Vec<Vec<u32>>,
    /// A section and the number of its group, ascending.
    of_member: Vec<(u32, u32)>,
}

/// The second numbers of all pairs that start with `key`.
fn look_up(pairs: &[(u32, u32)], key: u32) -> impl Iterator<Item = usize> {
    let first = pairs.partition_point(|(one, _)| *one < key);
    pairs[first..].iter().take_while(move |(one, _)| *one == key).map(|(_, number)| *number as usize)
}

impl Parts {
    fn read(object: &Object<'_>) -> Result<Parts, Fault> {
        let roles = object.sections.iter().map(role).collect::<Result<Vec<_>, _>>()?;
        let mut parts = Parts { roles, ..Parts::default() };
        for (n, section) in object.sections.iter().enumerate() {
            if parts.roles[n] == Role::Frames {
                parts.read_frames(object, n as u32, section.bytes)?;
            }
        }
        let functions = parts.frames.iter().enumerate();
        parts.of_function = functions.filter_map(|(n, frame)| Some((frame.function?.1, n as u32))).collect();
        parts.of_function.sort_unstable();
        parts.groups = object.groups().map(|group| Ok(group?.sections)).collect::<Result<_, Fault>>()?;
        let members = (0..).zip(&parts.groups).flat_map(|(n, group)| group.iter().map(move |&member| (member, n)));
        parts.of_member = members.collect();
        parts.of_member.sort_unstable();
        Ok(parts)
    }

    fn read_frames(&mut self, object: &Object<'_>, section: u32, bytes: &[u8]) -> Result<(), Fault> {
        use Fault::{Broken, Unsupported};
        // Where the shared records start, and their numbers. There are few of them.
        let mut shared_ones: Vec<(usize, u32)> = Vec::new();
        let relocations: Vec<Relocation> = object.relocations(section as usize).collect::<Result<_, _>>()?;
        if !relocations.is_sorted_by_key(|relocation| relocation.at) {
            return Err(Unsupported("unwind tables with unsorted relocations"));
        }
        let (mut at, mut next) = (0, 0);
        while let Some(head) = bytes.get(at..at + 4) {
            let len = u32_at(head, 0) as usize;
            if len == 0 {
                // The end of the table. Only the last file of a program has it, and nothing after it.
                break;
            }
            let end = at + 4 + len;
            if len == 0xffff_ffff || len < 4 {
                return Err(Unsupported("a record of the unwind table with an unusual length"));
            }
            let record = bytes.get(at..end).ok_or(Broken("a record of the unwind table is too long"))?;
            let start = next;
            next += relocations[start..].iter().take_while(|relocation| relocation.at < end as u64).count();
            let function = match u32_at(record, 4) as usize {
                0 => {
                    shared_ones.push((at, self.frames.len() as u32));
                    None
                }
                back => {
                    let shared = shared_ones.iter().rev().find(|(place, _)| place + back == at + 4);
                    let (_, shared) = *shared.ok_or(Broken("a record of the unwind table refers to no other"))?;
                    let place = relocations[start..next].first().filter(|relocation| relocation.at == at as u64 + 8);
                    let place = place.ok_or(Unsupported("a record of the unwind table without a function"))?;
                    match object.place(place.symbol)?.0 {
                        Place::Section(function) => Some((shared, function)),
                        _ => return Err(Unsupported("a record of the unwind table for a function elsewhere")),
                    }
                }
            };
            let relocations = start as u32..next as u32;
            self.frames.push(Frame { section, at: at as u32, len: end as u32 - at as u32, relocations, function });
            at = end;
        }
        Ok(())
    }

    /// The records of the functions in a section.
    fn frames_of(&self, section: u32) -> impl Iterator<Item = &Frame> {
        look_up(&self.of_function, section).map(|n| &self.frames[n])
    }
}

/// Which sections are in the program.
pub(crate) struct Selection {
    /// For each file. Libraries and objects that nobody needs have no parts.
    pub parts: Vec<Parts>,
    /// The number of the first section of each file, if all sections of all files are counted.
    pub first: Vec<usize>,
    is_in: Vec<AtomicBool>,
}

impl Selection {
    pub fn has(&self, file: usize, section: u32) -> bool {
        self.is_in[self.first[file] + section as usize].load(Ordering::Relaxed)
    }

    /// Adds a section, and says whether it is new.
    fn add(&self, file: usize, section: u32) -> bool {
        let is_in = &self.is_in[self.first[file] + section as usize];
        !is_in.load(Ordering::Relaxed) && !is_in.swap(true, Ordering::Relaxed)
    }

    /// The numbers of the records of `.eh_frame` that are in the program, in their order.
    pub fn frames(&self, file: usize) -> Vec<u32> {
        let frames = &self.parts[file].frames;
        let mut is_in = vec![false; frames.len()];
        for (n, frame) in frames.iter().enumerate() {
            if let Some((shared, function)) = frame.function
                && self.has(file, function)
            {
                is_in[n] = true;
                is_in[shared as usize] = true;
            }
        }
        (0..frames.len() as u32).filter(|&n| is_in[n as usize]).collect()
    }
}

/// Finds everything that the names in `roots` need, or takes all if the options say so.
pub(crate) fn select<'a>(
    w: &Worker,
    inputs: &[Input<'a>],
    names: &Names<'a>,
    roots: &[u32],
    options: &Options<'_>,
) -> Result<Selection, Problem> {
    let files: Vec<usize> = (0..inputs.len()).collect();
    let object = |file: usize| match &inputs[file].file {
        File::Object { object, .. } if names.is_used[file] => Some(object),
        _ => None,
    };
    let cost = |&file: &usize| 100 + object(file).map_or(0, |object| 100 * object.sections.len() as u32);
    let parts = par_map(w, &files, cost, |_, &file| {
        let parts = object(file).map_or(Ok(Parts::default()), Parts::read);
        parts.map_err(|fault| Problem::File { file: inputs[file].name.clone(), fault })
    });
    let parts = parts.into_iter().collect::<Result<Vec<_>, _>>()?;
    let mut first = Vec::with_capacity(inputs.len());
    let mut count = 0;
    for parts in &parts {
        first.push(count);
        count += parts.roles.len();
    }
    let mut is_in = Vec::new();
    is_in.resize_with(count, || AtomicBool::new(false));
    let selection = Selection { parts, first, is_in };

    // Sections that a program finds by their name: `__start_name` is where they begin.
    let mut by_name: BTreeMap<&[u8], Vec<(u32, u32)>> = BTreeMap::new();
    let mut found = Vec::new();
    for (file, parts) in selection.parts.iter().enumerate() {
        let Some(object) = object(file) else { continue };
        for (n, (section, role)) in object.sections.iter().zip(&parts.roles).enumerate() {
            let is_dropped = || names.dropped[file].binary_search(&(n as u32)).is_ok();
            let is_root = match role {
                Role::Always => true,
                Role::Debug => options.strip == Strip::Nothing || !section.name.starts_with(b".debug"),
                Role::Wanted => options.keeps_all,
                Role::Nothing | Role::Frames => false,
            };
            if is_root && !is_dropped() && selection.add(file, n as u32) {
                found.push((file as u32, n as u32));
            }
            if *role == Role::Wanted && is_identifier(section.name) {
                by_name.entry(section.name).or_default().push((file as u32, n as u32));
            }
        }
    }

    let search = Search { inputs, names, selection: &selection, by_name: &by_name };
    for &root in roots {
        search.need_name(root, &mut found);
    }
    // Round by round: everything that the sections of the last round need.
    while !found.is_empty() {
        let cost = |&(file, section): &(u32, u32)| {
            let table = object(file as usize).and_then(|object| object.sections[section as usize].relocations);
            100 + table.map_or(0, |table| {
                object(file as usize).map_or(0, |object| object.sections[table as usize].size as u32 / 2)
            })
        };
        let next = par_map(w, &found, cost, |_, &(file, section)| {
            let mut found = Vec::new();
            let result = search.need_all_of(file as usize, section, &mut found);
            result.map(|()| found).map_err(|fault| (file, fault))
        });
        let next = next.into_iter().collect::<Result<Vec<_>, _>>();
        let next = next.map_err(|(file, fault)| Problem::File { file: inputs[file as usize].name.clone(), fault })?;
        found = next.concat();
    }
    Ok(selection)
}

struct Search<'s, 'a> {
    inputs: &'s [Input<'a>],
    names: &'s Names<'a>,
    selection: &'s Selection,
    by_name: &'s BTreeMap<&'a [u8], Vec<(u32, u32)>>,
}

impl Search<'_, '_> {
    /// Adds what a section refers to, and what must be with it.
    fn need_all_of(&self, file: usize, section: u32, found: &mut Vec<(u32, u32)>) -> Result<(), Fault> {
        let File::Object { object, .. } = &self.inputs[file].file else { return Ok(()) };
        let parts = &self.selection.parts[file];
        if parts.roles[section as usize] == Role::Debug {
            // A debugger can do without what is not there.
            return Ok(());
        }
        for relocation in object.relocations(section as usize) {
            self.need_symbol(file, object, relocation?.symbol, found)?;
        }
        for frame in parts.frames_of(section) {
            // The first relocation is the function. The others are its table of handlers, and a shared record has the
            // routine that reads this table.
            let shared = frame.function.map(|(shared, _)| &parts.frames[shared as usize]);
            for (frame, skip) in [(Some(frame), 1), (shared, 0)] {
                let Some(frame) = frame else { continue };
                let numbers = frame.relocations.start + skip..frame.relocations.end;
                for relocation in object.relocations_by_number(frame.section, numbers) {
                    self.need_symbol(file, object, relocation?.symbol, found)?;
                }
            }
        }
        for group in look_up(&parts.of_member, section) {
            parts.groups[group].iter().for_each(|&member| self.need(file, member, found));
        }
        Ok(())
    }

    fn need_symbol(
        &self,
        file: usize,
        object: &Object<'_>,
        symbol: u32,
        found: &mut Vec<(u32, u32)>,
    ) -> Result<(), Fault> {
        match symbol.checked_sub(object.locals) {
            Some(n) => self.need_name(self.names.numbers[file][n as usize], found),
            None => {
                if let (Place::Section(section), ..) = object.place(symbol)? {
                    self.need(file, section, found);
                }
            }
        }
        Ok(())
    }

    fn need_name(&self, number: u32, found: &mut Vec<(u32, u32)>) {
        let name = &self.names.names[number as usize];
        match name.choice {
            Choice::Object { file, symbol } => {
                if let File::Object { object, .. } = &self.inputs[file as usize].file
                    && let Ok((Place::Section(section), ..)) = object.place(symbol)
                {
                    self.need(file as usize, section, found);
                }
            }
            Choice::Undefined => {
                let sections = section_in(name.name).and_then(|section| self.by_name.get(section));
                for &(file, section) in sections.into_iter().flatten() {
                    self.need(file as usize, section, found);
                }
            }
            Choice::Library { .. } => {}
        }
    }

    fn need(&self, file: usize, section: u32, found: &mut Vec<(u32, u32)>) {
        let is_part = matches!(self.selection.parts[file].roles[section as usize], Role::Wanted | Role::Always);
        let is_dropped = || self.names.dropped[file].binary_search(&section).is_ok();
        if is_part && !is_dropped() && self.selection.add(file, section) {
            found.push((file as u32, section));
        }
    }
}

/// The section that `__start_name` or `__stop_name` is about.
pub(crate) fn section_in(name: &[u8]) -> Option<&[u8]> {
    name.strip_prefix(b"__start_").or_else(|| name.strip_prefix(b"__stop_")).filter(|rest| is_identifier(rest))
}

/// Whether C could use this as a name.
fn is_identifier(name: &[u8]) -> bool {
    let is_letter = |byte: &u8| byte.is_ascii_alphabetic() || *byte == b'_';
    name.first().is_some_and(is_letter) && name.iter().all(|byte| is_letter(byte) || byte.is_ascii_digit())
}
