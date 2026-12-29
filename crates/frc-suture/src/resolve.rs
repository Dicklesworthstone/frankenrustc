//! Which files a program needs, and which definition each name in them gets.
//!
//! The answer depends on the order of the files, in a way that programs rely on. We take the way of `ld.lld`, the linker
//! that `rustc` uses on x86-64 Linux: a member of an archive waits until somebody needs one of its names, no matter
//! whether the archive comes before or after. What happens when is decided one name after another. All that takes long
//! is done before, in parallel: reading the symbols, and giving equal names equal numbers.

use crate::elf::Processor;
use crate::object::{Binding, Fault, Group, Object, Place};
use crate::shared::Library;
use frc_spark::{Worker, par_map};
use std::fmt;

/// A file for the linker, in the order of the command line.
#[derive(Clone, Debug)]
pub struct Input<'a> {
    /// What messages call it: its path, and the name of the member if it comes from an archive.
    pub name: String,
    pub file: File<'a>,
}

#[derive(Clone, Debug)]
pub enum File<'a> {
    Object {
        object: Object<'a>,
        /// Whether it waits until somebody needs it.
        is_lazy: bool,
    },
    Library {
        library: Library<'a>,
        /// Whether the program asks for it only if it uses it.
        as_needed: bool,
    },
}

/// What a name stands for in the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Nobody defines it.
    Undefined,
    /// The symbol with this number, in the object with this number. It may be a common one.
    Object { file: u32, symbol: u32 },
    /// The symbol with this number in the list of a library.
    Library { file: u32, symbol: u32 },
}

/// All that concerns one name.
#[derive(Clone, Copy, Debug)]
pub struct Name<'a> {
    pub name: &'a [u8],
    pub choice: Choice,
    /// Whether everybody who needs it can live without it.
    pub is_weak: bool,
    /// Whether a library defines it or needs it, so that the loader must see our definition.
    pub is_shared: bool,
    /// The visibility that all files agree on: 0 for default, 1 internal, 2 hidden, 3 protected.
    pub visibility: u8,
}

/// The result.
#[derive(Clone, Debug)]
pub struct Names<'a> {
    /// All names of the files. The numbers depend on the files and their order alone.
    pub names: Vec<Name<'a>>,
    /// For each file, the numbers of its names: those of all symbols of an object that are not local, or of the list of
    /// a library.
    pub numbers: Vec<Vec<u32>>,
    /// Whether the program contains the object, or may load the library.
    pub is_used: Vec<bool>,
    /// For each file, the sections that other files with the same groups have already brought, ascending.
    pub dropped: Vec<Vec<u32>>,
}

/// Why there is no program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Problem {
    /// A file cannot be used.
    File { file: String, fault: Fault },
    /// Two files define the same name, and neither gives way.
    DefinedTwice { name: String, files: [String; 2] },
    /// A file needs a name that nobody defines.
    Undefined {
        name: String,
        /// The function or variable that needs it, if the file says so.
        by: Option<String>,
        file: String,
    },
    /// The first file defines a name for the program alone, and the second one, a library, needs it.
    Hidden { name: String, files: [String; 2] },
    /// A field cannot be what it should be.
    Relocation { file: String, section: String, at: u64, why: &'static str },
    /// There is something wrong with the program as a whole.
    Program(&'static str),
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Problem::File { file, fault } => write!(f, "{file}: {fault}"),
            Problem::DefinedTwice { name, files: [one, other] } => {
                write!(f, "`{name}` is defined twice: in {one} and in {other}")
            }
            Problem::Hidden { name, files: [one, other] } => {
                write!(f, "`{name}` is hidden in {one}, and {other} needs it")
            }
            Problem::Undefined { name, by: Some(by), file } => {
                write!(f, "nobody defines `{name}`, which `{by}` in {file} needs")
            }
            Problem::Undefined { name, by: None, file } => write!(f, "nobody defines `{name}`, which {file} needs"),
            Problem::Relocation { file, section, at, why } => write!(f, "{file}: {section}+{at:#x}: {why}"),
            Problem::Program(why) => f.write_str(why),
        }
    }
}

impl std::error::Error for Problem {}

/// A name in the table of a file.
#[derive(Clone, Copy)]
struct Entry<'a> {
    name: &'a [u8],
    hash: u64,
    what: What,
    is_weak: bool,
    visibility: u8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum What {
    Needed,
    /// Defined, in this section if it is in one.
    Defined(Option<u32>),
    Common,
    /// Not a symbol but the name of a group of sections.
    Group,
}

/// The names of a file. Those of its groups come after those of its symbols.
struct Table<'a> {
    entries: Vec<Entry<'a>>,
    groups: Vec<Group<'a>>,
}

/// Finds out which files the program consists of. `needed` are names that it needs in any case, such as `_start`.
pub fn resolve<'a>(w: &Worker, inputs: &[Input<'a>], needed: &[&'a [u8]]) -> Result<Names<'a>, Problem> {
    let tables = par_map(w, inputs, |input| 1000 + 40 * input.file.name_count(), |_, input| Table::read(input));
    let mut tables = tables.into_iter().collect::<Result<Vec<_>, Problem>>()?;
    let of_command_line = needed.iter().map(|&name| Entry::new(name, What::Needed, false, 0)).collect();
    tables.push(Table { entries: of_command_line, groups: Vec::new() });
    let (mut numbers, spellings) = number(w, &tables);

    let mut events = Events {
        inputs,
        tables: &tables,
        numbers: &numbers,
        states: vec![State::NEW; spellings.len()],
        is_used: vec![false; tables.len()],
        dropped: vec![Vec::new(); inputs.len()],
    };
    events.take(inputs.len());
    for (file, input) in inputs.iter().enumerate() {
        match &input.file {
            File::Object { is_lazy: true, .. } => events.offer(file),
            File::Object { .. } => events.take(file),
            File::Library { .. } => events.load(file),
        }
    }
    events.forget_dropped();
    let Events { states, mut is_used, dropped, .. } = events;
    is_used.pop();

    // What a library defines gives way to the program, however strong it is.
    let is_object = |file: usize| matches!(inputs[file].file, File::Object { .. });
    let files: Vec<usize> = (0..inputs.len()).filter(|&file| is_used[file] && is_object(file)).collect();
    let problems = par_map(
        w,
        &files,
        |&file| 100 + 4 * tables[file].entries.len() as u32,
        |_, &file| {
            let twice = |(entry, &number): (&Entry<'_>, &u32)| {
                let State { kind, is_weak, file: other, .. } = states[number as usize];
                let What::Defined(section) = entry.what else { return None };
                let is_dropped = section.is_some_and(|section| dropped[file].binary_search(&section).is_ok());
                let is_twice = kind == Kind::Defined && !entry.is_weak && !is_weak && other as usize != file;
                (is_twice && !is_dropped).then(|| Problem::DefinedTwice {
                    name: String::from_utf8_lossy(entry.name).into_owned(),
                    files: [other as usize, file].map(|file| inputs[file].name.clone()),
                })
            };
            tables[file].entries.iter().zip(&numbers[file]).find_map(twice)
        },
    );
    if let Some(problem) = problems.into_iter().flatten().next() {
        return Err(problem);
    }

    let names = states.iter().zip(spellings).map(|(state, name)| state.name(name)).collect();
    numbers.pop();
    for (numbers, table) in numbers.iter_mut().zip(&tables) {
        numbers.truncate(numbers.len() - table.groups.len());
    }
    Ok(Names { names, numbers, is_used, dropped })
}

impl Input<'_> {
    /// What the code of the file is for.
    pub fn processor(&self) -> Processor {
        match &self.file {
            File::Object { object, .. } => object.processor,
            File::Library { library, .. } => library.processor,
        }
    }
}

impl File<'_> {
    fn name_count(&self) -> u32 {
        match self {
            File::Object { object, .. } => object.symbol_count() as u32 - object.locals,
            File::Library { library, .. } => library.symbols.len() as u32,
        }
    }
}

impl<'a> Entry<'a> {
    fn new(name: &'a [u8], what: What, is_weak: bool, visibility: u8) -> Self {
        // A group may have the name of a symbol and is something else.
        let hash = hash(name) ^ if what == What::Group { 0x9e37_79b9_7f4a_7c15 } else { 0 };
        Entry { name, hash, what, is_weak, visibility }
    }
}

impl<'a> Table<'a> {
    fn read(input: &Input<'a>) -> Result<Table<'a>, Problem> {
        let problem = |fault| Problem::File { file: input.name.clone(), fault };
        match &input.file {
            File::Object { object, .. } => Table::of_object(object).map_err(problem),
            File::Library { library, .. } => {
                let entry = |symbol: &crate::shared::LibrarySymbol<'a>| {
                    let what = if symbol.is_defined { What::Defined(None) } else { What::Needed };
                    Entry::new(symbol.name, what, symbol.is_weak, 0)
                };
                Ok(Table { entries: library.symbols.iter().map(entry).collect(), groups: Vec::new() })
            }
        }
    }

    fn of_object(object: &Object<'a>) -> Result<Table<'a>, Fault> {
        let groups = object.groups().collect::<Result<Vec<_>, _>>()?;
        let mut entries = Vec::with_capacity(object.symbol_count() - object.locals as usize + groups.len());
        for number in object.locals..object.symbol_count() as u32 {
            let symbol = object.symbol(number)?;
            if symbol.name.contains(&b'@') {
                return Err(Fault::Unsupported("a symbol with a version"));
            }
            let what = match symbol.place {
                Place::Undefined => What::Needed,
                Place::Common => What::Common,
                Place::Absolute => What::Defined(None),
                Place::Section(section) => What::Defined(Some(section)),
            };
            // One of all `Unique` symbols with a name is as good as the other.
            let is_weak = matches!(symbol.binding, Binding::Weak | Binding::Unique);
            entries.push(Entry::new(symbol.name, what, is_weak, symbol.other & 3));
        }
        entries.extend(groups.iter().map(|group| Entry::new(group.name, What::Group, false, 0)));
        Ok(Table { entries, groups })
    }

    /// The numbers of the entries for symbols.
    fn symbols(&self) -> std::ops::Range<usize> {
        0..self.entries.len() - self.groups.len()
    }
}

/// What is known about a name at some moment.
#[derive(Clone, Copy)]
struct State {
    kind: Kind,
    is_weak: bool,
    is_shared: bool,
    visibility: u8,
    /// Whether an object has referred to it.
    is_referenced: bool,
    file: u32,
    /// The number in the table of the file.
    entry: u32,
    /// The number of the symbol, which is higher in objects by the number of the local ones.
    symbol: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    New,
    Undefined,
    /// A member of an archive would define it.
    Lazy,
    Shared,
    Common,
    Defined,
}

impl State {
    const NEW: State = State {
        kind: Kind::New,
        is_weak: false,
        is_shared: false,
        visibility: 0,
        is_referenced: false,
        file: 0,
        entry: 0,
        symbol: 0,
    };

    fn name<'a>(&self, name: &'a [u8]) -> Name<'a> {
        let State { file, symbol, is_shared, visibility, .. } = *self;
        let (choice, is_weak) = match self.kind {
            // Whoever needs a lazy symbol after all is weak.
            Kind::New | Kind::Lazy => (Choice::Undefined, true),
            Kind::Undefined => (Choice::Undefined, self.is_weak),
            Kind::Shared => (Choice::Library { file, symbol }, self.is_weak),
            Kind::Common | Kind::Defined => (Choice::Object { file, symbol }, self.is_weak),
        };
        Name { name, choice, is_weak, is_shared, visibility }
    }
}

/// What happens to the names, one after another. The rules are those of `Symbol::resolve` in `lld/ELF/Symbols.cpp`.
struct Events<'e, 'a> {
    inputs: &'e [Input<'a>],
    tables: &'e [Table<'a>],
    numbers: &'e [Vec<u32>],
    states: Vec<State>,
    is_used: Vec<bool>,
    dropped: Vec<Vec<u32>>,
}

impl Events<'_, '_> {
    /// An object becomes a part of the program, and with it all that it needs from archives so far.
    fn take(&mut self, file: usize) {
        self.define(file);
        // Whoever is taken comes first, before the rest of the names that the one before needs.
        let mut open = vec![(file, self.tables[file].symbols())];
        while let Some((file, entries)) = open.last_mut() {
            let file = *file;
            let Some(entry) = entries.next() else {
                open.pop();
                continue;
            };
            if self.tables[file].entries[entry].what == What::Needed
                && let Some(member) = self.refer(file, entry, true)
            {
                self.define(member);
                open.push((member, self.tables[member].symbols()));
            }
        }
    }

    /// Takes what a file defines. Definitions come before references, so that their order in the file does not matter.
    fn define(&mut self, file: usize) {
        self.is_used[file] = true;
        let table = &self.tables[file];
        let symbols = table.symbols().end;
        for (group, &number) in table.groups.iter().zip(&self.numbers[file][symbols..]) {
            let owner = &mut self.states[number as usize];
            if !group.is_shared {
                continue;
            }
            if owner.kind == Kind::New {
                owner.kind = Kind::Defined;
            } else {
                self.dropped[file].extend(&group.sections);
            }
        }
        if let Some(dropped) = self.dropped.get_mut(file) {
            dropped.sort_unstable();
        }
        for (n, entry) in table.entries[..symbols].iter().enumerate() {
            let number = self.numbers[file][n] as usize;
            let mut state = self.states[number];
            let replaces = match (entry.what, state.kind) {
                (What::Needed | What::Group, _) => continue,
                (What::Defined(_), Kind::Defined) => state.is_weak && !entry.is_weak,
                (What::Defined(_), Kind::Common) => !entry.is_weak,
                (What::Common, Kind::Defined) => state.is_weak,
                // The largest one of them all counts.
                (What::Common, Kind::Common) => self.common_size(&state) < self.common_size_of(file, n),
                _ => true,
            };
            state.see(entry.visibility);
            if replaces {
                let kind = if entry.what == What::Common { Kind::Common } else { Kind::Defined };
                state.set(kind, file, n, self.symbol_of(file, n), entry.is_weak);
            }
            self.states[number] = state;
        }
    }

    /// A definition in a section that another file brought is none, even if that file does not define the name.
    fn forget_dropped(&mut self) {
        for (file, dropped) in self.dropped.iter().enumerate().filter(|(_, dropped)| !dropped.is_empty()) {
            for (entry, &number) in self.tables[file].entries.iter().zip(&self.numbers[file]) {
                let state = &mut self.states[number as usize];
                let is_ours = state.kind == Kind::Defined && state.file as usize == file;
                if let What::Defined(Some(section)) = entry.what
                    && is_ours
                    && dropped.binary_search(&section).is_ok()
                {
                    state.kind = Kind::Undefined;
                }
            }
        }
    }

    /// A file needs a name. Returns the member of an archive that has to come in for it.
    fn refer(&mut self, file: usize, entry: usize, is_object: bool) -> Option<usize> {
        let Entry { is_weak, visibility, .. } = self.tables[file].entries[entry];
        let symbol = self.symbol_of(file, entry);
        let state = &mut self.states[self.numbers[file][entry] as usize];
        if is_object {
            state.see(visibility);
        }
        let was_referenced = state.is_referenced;
        state.is_referenced |= is_object;
        match state.kind {
            Kind::New => state.set(Kind::Undefined, file, entry, symbol, is_weak),
            // Someone who can live without it brings no member in.
            Kind::Lazy if is_weak => state.is_weak = true,
            Kind::Lazy => return Some(state.file as usize),
            // A name that others must not see cannot come from a library.
            Kind::Shared if state.visibility != 0 => state.set(Kind::Undefined, file, entry, symbol, is_weak),
            // It stays weak only if all are.
            Kind::Undefined | Kind::Shared if is_object && (!is_weak || !was_referenced) => state.is_weak = is_weak,
            _ => {}
        }
        None
    }

    /// An archive offers a member.
    fn offer(&mut self, file: usize) {
        for n in self.tables[file].symbols() {
            let entry = self.tables[file].entries[n];
            if matches!(entry.what, What::Needed | What::Group) {
                continue;
            }
            let symbol = self.symbol_of(file, n);
            let state = &mut self.states[self.numbers[file][n] as usize];
            match state.kind {
                Kind::New => state.set(Kind::Lazy, file, n, symbol, false),
                Kind::Undefined if state.is_weak => state.set(Kind::Lazy, file, n, symbol, true),
                Kind::Undefined => return self.take(file),
                // Fortran expects that a definition with contents comes in for a common symbol.
                Kind::Common if entry.what != What::Common => return self.take(file),
                _ => {}
            }
        }
    }

    /// The program may load a library.
    fn load(&mut self, file: usize) {
        self.is_used[file] = true;
        for n in self.tables[file].symbols() {
            let number = self.numbers[file][n] as usize;
            self.states[number].is_shared = true;
            if self.tables[file].entries[n].what == What::Needed {
                if let Some(member) = self.refer(file, n, false) {
                    self.take(member);
                }
                continue;
            }
            let state = &mut self.states[number];
            if state.visibility == 0 && matches!(state.kind, Kind::New | Kind::Undefined | Kind::Lazy) {
                let is_weak = state.is_weak;
                state.set(Kind::Shared, file, n, n as u32, is_weak);
            }
        }
    }

    fn symbol_of(&self, file: usize, entry: usize) -> u32 {
        match self.inputs.get(file).map(|input| &input.file) {
            Some(File::Object { object, .. }) => object.locals + entry as u32,
            _ => entry as u32,
        }
    }

    fn common_size(&self, state: &State) -> u64 {
        self.common_size_of(state.file as usize, state.entry as usize)
    }

    fn common_size_of(&self, file: usize, entry: usize) -> u64 {
        match &self.inputs[file].file {
            File::Object { object, .. } => object.symbol(self.symbol_of(file, entry)).map_or(0, |symbol| symbol.size),
            File::Library { .. } => 0,
        }
    }
}

impl State {
    fn set(&mut self, kind: Kind, file: usize, entry: usize, symbol: u32, is_weak: bool) {
        *self = State { kind, is_weak, file: file as u32, entry: entry as u32, symbol, ..*self };
    }

    /// The strictest visibility counts. The default is the least strict, and otherwise a smaller number is stricter.
    fn see(&mut self, visibility: u8) {
        if visibility != 0 && (self.visibility == 0 || visibility < self.visibility) {
            self.visibility = visibility;
        }
    }
}

/// How many parts the names are divided into, by their hashes. The numbers of the names depend on this, and not on how
/// many workers there are.
const SHARDS: usize = 64;

fn shard(hash: u64) -> usize {
    (hash >> 58) as usize
}

/// Gives equal names equal numbers. Returns the numbers for each entry, and the names by their numbers.
fn number<'a>(w: &Worker, tables: &[Table<'a>]) -> (Vec<Vec<u32>>, Vec<&'a [u8]>) {
    // The entries of each file, those of a shard together, and where each shard starts.
    let cost = |table: &Table<'_>| 200 + 4 * table.entries.len() as u32;
    let sorted = par_map(w, tables, cost, |_, table| {
        let mut starts = [0_u32; SHARDS + 1];
        for entry in &table.entries {
            starts[shard(entry.hash) + 1] += 1;
        }
        for n in 1..=SHARDS {
            starts[n] += starts[n - 1];
        }
        let mut next = starts;
        let mut order = vec![0_u32; table.entries.len()];
        for (n, entry) in table.entries.iter().enumerate() {
            let place = &mut next[shard(entry.hash)];
            order[*place as usize] = n as u32;
            *place += 1;
        }
        (starts, order)
    });
    let entries: usize = tables.iter().map(|table| table.entries.len()).sum();
    let shards: Vec<usize> = (0..SHARDS).collect();
    let cost = |_: &usize| (30 * entries / SHARDS) as u32;
    let found = par_map(w, &shards, cost, |_, &shard| {
        let parts = tables
            .iter()
            .zip(&sorted)
            .map(|(table, (starts, order))| (table, &order[starts[shard] as usize..starts[shard + 1] as usize]));
        number_shard(parts)
    });

    // The numbers of a shard follow those of the shards before.
    let mut first = Vec::with_capacity(SHARDS);
    let mut count = 0;
    for (_, names) in &found {
        first.push(count as u32);
        count += names.len();
    }
    // Where the part of each file starts in the results of each shard.
    let mut place = [0_u32; SHARDS];
    let mut files = Vec::with_capacity(tables.len());
    for (starts, order) in &sorted {
        files.push((starts, order, place));
        for n in 0..SHARDS {
            place[n] += starts[n + 1] - starts[n];
        }
    }
    let cost = |(_, order, _): &(&[u32; SHARDS + 1], &Vec<u32>, [u32; SHARDS])| 200 + 2 * order.len() as u32;
    let numbers = par_map(w, &files, cost, |_, (starts, order, place)| {
        let mut numbers = vec![0; order.len()];
        for shard in 0..SHARDS {
            let part = &order[starts[shard] as usize..starts[shard + 1] as usize];
            for (&entry, &number) in part.iter().zip(&found[shard].0[place[shard] as usize..]) {
                numbers[entry as usize] = first[shard] + number;
            }
        }
        numbers
    });
    let mut names = Vec::with_capacity(count);
    names.extend(found.iter().flat_map(|(_, names)| names));
    (numbers, names)
}

/// Numbers the names of one shard from 0 on, in the order in which they come. Returns the numbers and the names.
fn number_shard<'t, 'a: 't>(
    parts: impl Iterator<Item = (&'t Table<'a>, &'t [u32])> + Clone,
) -> (Vec<u32>, Vec<&'a [u8]>) {
    let len: usize = parts.clone().map(|(_, order)| order.len()).sum();
    // At most half full. A place has the number of a name plus one.
    let mut places = vec![0_u32; (2 * len).next_power_of_two()];
    let mut names: Vec<(u64, &'a [u8], bool)> = Vec::new();
    let mut numbers = Vec::with_capacity(len);
    for (table, order) in parts {
        for &n in order {
            let Entry { name, hash, what, .. } = table.entries[n as usize];
            let wanted = (hash, name, what == What::Group);
            let mut place = hash as usize & (places.len() - 1);
            let number = loop {
                match places[place] {
                    0 => {
                        names.push(wanted);
                        places[place] = names.len() as u32;
                        break names.len() as u32 - 1;
                    }
                    number if names[number as usize - 1] == wanted => break number - 1,
                    _ => place = (place + 1) & (places.len() - 1),
                }
            };
            numbers.push(number);
        }
    }
    (numbers, names.into_iter().map(|(_, name, _)| name).collect())
}

/// Eight bytes at a time, folded with a multiplication. Equal names have equal hashes on every machine.
fn hash(name: &[u8]) -> u64 {
    let fold = |hash: u64, word: u64| {
        let product = u128::from(hash ^ word) * 0x9e37_79b9_7f4a_7c15;
        (product >> 64) as u64 ^ product as u64
    };
    let (words, rest) = name.as_chunks();
    let hash = words.iter().fold(name.len() as u64, |hash, &word| fold(hash, u64::from_le_bytes(word)));
    let mut last = [0; 8];
    last[..rest.len()].copy_from_slice(rest);
    fold(fold(hash, u64::from_le_bytes(last)), 0x2545_f491_4f6c_dd1d)
}
