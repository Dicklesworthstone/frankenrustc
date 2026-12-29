//! Whom a symbol stands for, what the relocations need from the linker, and what they write once every address is known.

use crate::link::Known;
use crate::object::{Binding, Fault, Object, Place, Relocation, SymbolKind};
use crate::parts::{Frame, Role, Selection, flags};
use crate::resolve::{Choice, File, Input, Names, Problem};
use crate::sections::{Output, Segment};
use crate::tables::{Symbol, Tables};

/// Whom a symbol in some file stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Who {
    /// The name with this number.
    Name(u32),
    /// The local symbol with this number.
    Local { file: u32, symbol: u32 },
}

impl Who {
    pub fn name(self) -> Option<u32> {
        match self {
            Who::Name(name) => Some(name),
            Who::Local { .. } => None,
        }
    }
}

/// What kind of thing somebody is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Class {
    /// It has an address in the program, which moves with it.
    Placed,
    /// It is a number that does not move.
    Absolute,
    ThreadLocal,
    /// The loader looks for it, in the program and the libraries that it has loaded. If we make a library that others
    /// know the name from, it may find it in there.
    Import,
    /// It is not in the program.
    Absent,
}

/// A place in the table of addresses (GOT) that the code reads. Those with one word come first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Slot {
    /// An address.
    Address(Who),
    /// Where a thread-local variable is, seen from the thread pointer.
    Offset(Who),
    /// Two words for `__tls_get_addr`: the module of a thread-local variable, and where it is in there.
    Module(Who),
    /// The same for the variables of the program itself, without one in particular.
    ThisModule,
    /// Two words that the loader fills in: a function that says where a thread-local variable is, seen from the thread
    /// pointer, and what the function has to know (TLSDESC).
    Finder(Who),
}

impl Slot {
    pub fn who(self) -> Option<Who> {
        match self {
            Slot::Address(who) | Slot::Offset(who) | Slot::Module(who) | Slot::Finder(who) => Some(who),
            Slot::ThisModule => None,
        }
    }

    pub fn words(self) -> u64 {
        if matches!(self, Slot::Address(_) | Slot::Offset(_)) { 1 } else { 2 }
    }
}

/// What the relocations of an object need.
#[derive(Default)]
pub(crate) struct Uses {
    pub slots: Vec<Slot>,
    /// The functions of libraries that it calls directly.
    pub calls: Vec<u32>,
    /// Addresses in its data that the loader has to write.
    pub dynamic: Vec<Dynamic>,
}

/// An address in the data of an object that the loader has to write.
#[derive(Clone, Copy)]
pub(crate) struct Dynamic {
    file: u32,
    section: u32,
    at: u64,
    to: Who,
    addend: i64,
    /// The name, if the loader has to look it up.
    pub import: Option<u32>,
}

/// An entry of the table of relocations for the loader.
pub(crate) struct Load {
    at: u64,
    kind: u32,
    symbol: u32,
    addend: i64,
}

/// The relocations for x86-64 that we know, by their numbers in its ABI.
mod x64 {
    pub const NONE: u32 = 0;
    pub const ADDRESS: u32 = 1;
    pub const DISTANCE: u32 = 2;
    pub const CALL: u32 = 4;
    pub const GLOB_DAT: u32 = 6;
    pub const RELATIVE: u32 = 8;
    pub const SLOT: u32 = 9;
    pub const ADDRESS_32: u32 = 10;
    pub const ADDRESS_32_SIGNED: u32 = 11;
    pub const MODULE: u32 = 16;
    pub const OFFSET_IN_MODULE: u32 = 17;
    pub const OFFSET_FROM_THREAD: u32 = 18;
    pub const SLOT_OF_MODULE: u32 = 19;
    pub const SLOT_OF_THIS_MODULE: u32 = 20;
    pub const OFFSET_IN_MODULE_32: u32 = 21;
    pub const SLOT_OF_OFFSET: u32 = 22;
    pub const OFFSET_FROM_THREAD_32: u32 = 23;
    pub const DISTANCE_64: u32 = 24;
    pub const DISTANCE_TO_SLOTS: u32 = 26;
    pub const SLOT_OF_FINDER: u32 = 34;
    /// Marks the call of the function in such a slot, for linkers that change the instructions. We leave them as they are.
    pub const CALL_OF_FINDER: u32 = 35;
    pub const FINDER: u32 = 36;
    /// Like `SLOT`, for instructions that a linker may change if they need no slot. We leave them as they are.
    pub const SLOT_OR_LESS: u32 = 41;
    pub const SLOT_OR_LESS_WIDE: u32 = 42;
}

/// How long an entry of the PLT is: a jump through a slot, and two bytes that are never run.
pub(crate) const CALL: u64 = 8;

/// Where everything is.
pub(crate) struct Places<'a> {
    pub inputs: &'a [Input<'a>],
    pub names: &'a Names<'a>,
    pub selection: Selection,
    /// By name.
    pub classes: Vec<Class>,
    /// Whether this is a shared library and not a program.
    pub is_library: bool,
    /// By name: whether others can use it.
    pub is_exported: Vec<bool>,
    /// Whether a list says which names others can use. All other names are local then.
    pub has_list: bool,
    /// By name, for all that is in the program.
    pub addresses: Vec<u64>,
    /// By section, counted as in [`Selection::first`].
    pub sections: Vec<u64>,
    /// The slots, and the names of the functions in the PLT. Both ascending, so that a search finds them.
    pub slots: Vec<Slot>,
    pub calls: Vec<u32>,
    /// The addresses of GOT and PLT.
    pub got: u64,
    pub plt: u64,
    /// Where the block of thread-local variables starts, and where it ends for the thread pointer.
    pub threads: (u64, u64),
}

/// The name of the function or variable that contains this place, for a message.
fn item_at(object: &Object<'_>, section: u32, at: u64) -> Option<String> {
    let mut symbols = (0..object.symbol_count() as u32).filter_map(|number| object.symbol(number).ok());
    let is_there = |symbol: &crate::object::Symbol<'_>| {
        let is_item = matches!(symbol.kind, SymbolKind::Function | SymbolKind::Data | SymbolKind::ThreadLocal);
        let is_inside = at >= symbol.value && at - symbol.value < symbol.size;
        is_item && symbol.place == Place::Section(section) && is_inside
    };
    symbols.find(is_there).map(|symbol| String::from_utf8_lossy(symbol.name).into_owned())
}

/// The class of a symbol of an object.
pub(crate) fn class_in(
    inputs: &[Input<'_>],
    selection: &Selection,
    file: usize,
    symbol: u32,
) -> Result<Class, Problem> {
    let File::Object { object, .. } = &inputs[file].file else { return Ok(Class::Import) };
    let problem = |fault| Problem::File { file: inputs[file].name.clone(), fault };
    let (place, _, kind) = object.place(symbol).map_err(problem)?;
    let section = match place {
        Place::Undefined | Place::Absolute => return Ok(Class::Absolute),
        Place::Common => return Err(problem(Fault::Unsupported("a common symbol"))),
        Place::Section(section) => section,
    };
    let is_thread_local = object.sections[section as usize].flags & flags::THREAD_LOCAL != 0;
    Ok(match selection.parts[file].roles[section as usize] {
        // What debug information says about other debug information is a place in there.
        Role::Debug => Class::Absolute,
        Role::Frames => Class::Placed,
        _ if !selection.has(file, section) => Class::Absent,
        _ if is_thread_local || kind == SymbolKind::ThreadLocal => Class::ThreadLocal,
        _ if kind == SymbolKind::Indirect => {
            return Err(problem(Fault::Unsupported("a function that chooses a function")));
        }
        _ => Class::Placed,
    })
}

impl<'a> Places<'a> {
    /// The object with this number, if the program contains it.
    pub fn object(&self, file: u32) -> Option<&'a Object<'a>> {
        match &self.inputs[file as usize].file {
            File::Object { object, .. } if self.names.is_used[file as usize] => Some(object),
            _ => None,
        }
    }

    fn who(&self, file: u32, object: &Object<'_>, symbol: u32) -> Who {
        match symbol.checked_sub(object.locals) {
            Some(n) => Who::Name(self.names.numbers[file as usize][n as usize]),
            None => Who::Local { file, symbol },
        }
    }

    fn class(&self, who: Who) -> Result<Class, Problem> {
        match who {
            Who::Name(name) => Ok(self.classes[name as usize]),
            Who::Local { file, symbol } => class_in(self.inputs, &self.selection, file as usize, symbol),
        }
    }

    pub fn is_import(&self, name: u32) -> bool {
        self.classes[name as usize] == Class::Import
    }

    /// Goes through the relocations of an object in all sections that the program loads.
    pub fn uses(&self, file: u32, known: &Known) -> Result<Uses, Problem> {
        let mut uses = Uses::default();
        let Some(object) = self.object(file) else { return Ok(uses) };
        let problem = |fault| Problem::File { file: self.inputs[file as usize].name.clone(), fault };
        let roles = &self.selection.parts[file as usize].roles;
        for (n, section) in object.sections.iter().enumerate() {
            let is_frames = roles[n] == Role::Frames;
            let is_loaded = section.flags & flags::ALLOC != 0;
            if !is_frames && !(is_loaded && self.selection.has(file as usize, n as u32)) {
                continue;
            }
            for relocation in object.relocations(n) {
                let relocation = relocation.map_err(problem)?;
                let to = self.who(file, object, relocation.symbol);
                let class = self.class(to)?;
                if class == Class::Absent && is_frames {
                    // The record of a function that is not in the program is not either.
                    continue;
                }
                if let Who::Name(number) = to {
                    let name = &self.names.names[number as usize];
                    let is_nowhere = name.choice == Choice::Undefined && class != Class::Import;
                    if is_nowhere && !name.is_weak && !known.provided.contains_key(&number) {
                        let name = String::from_utf8_lossy(name.name).into_owned();
                        let by = item_at(object, n as u32, relocation.at);
                        return Err(Problem::Undefined { name, by, file: self.inputs[file as usize].name.clone() });
                    }
                }
                let from = Origin { file, section: n as u32, is_writable: section.flags & flags::WRITE != 0 };
                uses.add(self, from, relocation, to, class)
                    .map_err(|why| self.relocation_problem(file, n as u32, relocation.at, why))?;
            }
        }
        uses.slots.sort_unstable();
        uses.slots.dedup();
        uses.calls.sort_unstable();
        uses.calls.dedup();
        Ok(uses)
    }

    fn is_function(&self, name: u32) -> bool {
        let kind = match self.names.names[name as usize].choice {
            Choice::Object { file, symbol } => {
                self.object(file).and_then(|object| object.symbol(symbol).ok()).map(|symbol| symbol.kind)
            }
            Choice::Library { file, symbol } => match &self.inputs[file as usize].file {
                File::Library { library, .. } => Some(library.symbols[symbol as usize].kind),
                File::Object { .. } => None,
            },
            Choice::Undefined => None,
        };
        matches!(kind, Some(SymbolKind::Function | SymbolKind::Indirect))
    }

    pub fn relocation_problem(&self, file: u32, section: u32, at: u64, why: &'static str) -> Problem {
        let name = self.object(file).map_or(&b""[..], |object| object.sections[section as usize].name);
        let section = String::from_utf8_lossy(name).into_owned();
        Problem::Relocation { file: self.inputs[file as usize].name.clone(), section, at, why }
    }

    /// The number of a section among all sections of all files.
    pub fn number_of(&self, file: u32, section: u32) -> usize {
        self.selection.first[file as usize] + section as usize
    }

    /// The address of a symbol of an object. In debug information it is the place in the joined section.
    pub fn address_in(&self, file: u32, symbol: u32) -> u64 {
        match self.object(file).and_then(|object| object.place(symbol).ok()) {
            Some((Place::Section(section), value, _)) => {
                self.sections[self.number_of(file, section)].wrapping_add(value)
            }
            Some((Place::Absolute, value, _)) => value,
            _ => 0,
        }
    }

    fn address(&self, who: Who) -> u64 {
        match who {
            Who::Name(name) => self.addresses[name as usize],
            Who::Local { file, symbol } => self.address_in(file, symbol),
        }
    }

    /// The address of a slot.
    fn slot(&self, slot: Slot) -> Option<u64> {
        let n = self.slots.binary_search(&slot).ok()?;
        let pairs = self.slots.partition_point(|slot| slot.words() == 1);
        Some(self.got + 8 * (n + n.saturating_sub(pairs)) as u64)
    }

    /// The address of the jump to a function in a library.
    fn call(&self, name: u32) -> Option<u64> {
        Some(self.plt + CALL * self.calls.binary_search(&name).ok()? as u64)
    }

    /// How many entries the loader needs for a slot.
    pub fn loads(&self, slot: Slot) -> u64 {
        let class = slot.who().map(|who| self.class(who).unwrap_or(Class::Absent));
        match (slot, class) {
            (Slot::Address(_), Some(Class::Placed | Class::Import)) => 1,
            (Slot::Offset(_), Some(Class::Import)) => 1,
            (Slot::Module(_), Some(Class::Import)) => 2,
            // Only the loader knows the function.
            (Slot::Finder(_), _) => 1,
            // A program is always the first module, right before the thread pointer. Where a library is, only the loader
            // knows.
            (Slot::Offset(_), Some(Class::ThreadLocal)) if self.is_library => 1,
            (Slot::Module(_) | Slot::ThisModule, _) if self.is_library => 1,
            _ => 0,
        }
    }

    /// The contents of the GOT, and what the loader has to do for it.
    pub fn got(&self, tables: &Tables<'_>) -> (Vec<u8>, Vec<Load>) {
        let mut bytes = Vec::with_capacity(16 * self.slots.len());
        let mut loads = Vec::new();
        for &slot in &self.slots {
            let at = self.got + bytes.len() as u64;
            let import = slot.who().and_then(Who::name).filter(|&name| self.is_import(name));
            let address = slot.who().map_or(0, |who| self.address(who));
            let words = if let Some(name) = import {
                let symbol = tables.number(name);
                let mut load = |at, kind| loads.push(Load { at, kind, symbol, addend: 0 });
                match slot {
                    Slot::Offset(_) => load(at, x64::OFFSET_FROM_THREAD),
                    Slot::Module(_) => {
                        load(at, x64::MODULE);
                        load(at + 8, x64::OFFSET_IN_MODULE);
                    }
                    Slot::Finder(_) => load(at, x64::FINDER),
                    Slot::Address(_) | Slot::ThisModule => load(at, x64::GLOB_DAT),
                }
                [0, 0]
            } else {
                let in_module = address.wrapping_sub(self.threads.0);
                let is_loaded = self.loads(slot) > 0;
                let mut load = |kind, addend: u64| {
                    if is_loaded {
                        loads.push(Load { at, kind, symbol: 0, addend: addend as i64 });
                    }
                };
                match slot {
                    Slot::Address(_) => {
                        load(x64::RELATIVE, address);
                        [address, 0]
                    }
                    Slot::Offset(_) => {
                        load(x64::OFFSET_FROM_THREAD, in_module);
                        [if is_loaded { 0 } else { address.wrapping_sub(self.threads.1) }, 0]
                    }
                    Slot::Module(_) | Slot::ThisModule => {
                        load(x64::MODULE, 0);
                        [u64::from(!is_loaded), if slot == Slot::ThisModule { 0 } else { in_module }]
                    }
                    Slot::Finder(_) => {
                        load(x64::FINDER, in_module);
                        [0, 0]
                    }
                }
            };
            bytes.extend(words[..slot.words() as usize].iter().flat_map(|word| word.to_le_bytes()));
        }
        (bytes, loads)
    }

    /// Jumps through the slots of functions in libraries. `None` if a slot is too far away.
    pub fn plt(&self) -> Option<Vec<u8>> {
        let mut bytes = Vec::with_capacity(CALL as usize * self.calls.len());
        for &name in &self.calls {
            let slot = self.slot(Slot::Address(Who::Name(name)))?;
            // `jmp *distance(%rip)`, seen from its end.
            let distance = slot.wrapping_sub(self.plt + bytes.len() as u64 + 6) as i64;
            bytes.extend([0xff, 0x25]);
            bytes.extend(i32::try_from(distance).ok()?.to_le_bytes());
            bytes.extend([0xcc, 0xcc]);
        }
        Some(bytes)
    }

    /// The table for the loader, and how many entries at its start only depend on where the program is.
    pub fn loader_table(&self, dynamic: &[Dynamic], of_slots: Vec<Load>, tables: &Tables<'_>) -> (Vec<u8>, u64) {
        let mut loads = of_slots;
        loads.extend(dynamic.iter().map(|&Dynamic { file, section, at, to, addend, import }| {
            let at = self.sections[self.number_of(file, section)] + at;
            match import {
                Some(name) => Load { at, kind: x64::ADDRESS, symbol: tables.number(name), addend },
                None => {
                    let addend = self.address(to).wrapping_add_signed(addend) as i64;
                    Load { at, kind: x64::RELATIVE, symbol: 0, addend }
                }
            }
        }));
        loads.sort_unstable_by_key(|load| (load.kind != x64::RELATIVE, load.symbol, load.at));
        let relative = loads.iter().take_while(|load| load.kind == x64::RELATIVE).count();
        let mut bytes = Vec::with_capacity(24 * loads.len());
        for Load { at, kind, symbol, addend } in loads {
            bytes.extend(at.to_le_bytes());
            bytes.extend([kind, symbol].map(u32::to_le_bytes).concat());
            bytes.extend(addend.to_le_bytes());
        }
        (bytes, relative as u64)
    }

    /// The symbols of an object for debuggers: local ones, the others, and the names of both. `output_of` says for each
    /// section which one of the program it is in, counted from 1.
    pub fn symbols(&self, file: u32, output_of: &[u32], outputs: &[Output<'_>]) -> [Vec<u8>; 3] {
        let [mut locals, mut others, mut names] = [const { Vec::new() }; 3];
        let Some(object) = self.object(file) else { return [locals, others, names] };
        for number in 0..object.symbol_count() as u32 {
            let Ok(symbol) = object.symbol(number) else { continue };
            if matches!(symbol.kind, SymbolKind::File | SymbolKind::Section)
                || symbol.name.is_empty()
                || symbol.name.starts_with(b".L")
            {
                continue;
            }
            let mut other = symbol.other;
            let mut is_unlisted = false;
            if let Who::Name(name) = self.who(file, object, number) {
                is_unlisted = self.has_list && !self.is_exported[name as usize];
                let name = &self.names.names[name as usize];
                // The definition in this file may have lost against another one.
                if name.choice != (Choice::Object { file, symbol: number }) {
                    continue;
                }
                // Every file has a say in who may see it.
                other = other & !3 | name.visibility;
            }
            let section = match symbol.place {
                Place::Absolute => 0xfff1,
                Place::Section(section) => match output_of[self.number_of(file, section)] {
                    0 => continue,
                    output if outputs[output as usize - 1].segment() == Segment::None => continue,
                    output => output as u16,
                },
                Place::Undefined | Place::Common => continue,
            };
            let mut value = self.address_in(file, number);
            if symbol.kind == SymbolKind::ThreadLocal {
                value = value.wrapping_sub(self.threads.0);
            }
            // What others must not see is local now.
            let is_local = number < object.locals || is_unlisted || matches!(other & 3, 1 | 2);
            let binding = if is_local { Binding::Local } else { symbol.binding };
            let info = binding.number() << 4 | symbol.kind.number();
            let name = names.len() as u32;
            let out = if is_local { &mut locals } else { &mut others };
            Symbol { name, info, other, section, value, size: symbol.size }.write(out);
            names.extend_from_slice(symbol.name);
            names.push(0);
        }
        [locals, others, names]
    }

    /// The records of `.eh_frame` of an object, which will be at the address `start`.
    pub fn frames(&self, file: u32, kept: &[u32], start: u64) -> Result<Frames, Problem> {
        let mut out = Frames::default();
        let Some(object) = self.object(file) else { return Ok(out) };
        let frames = &self.selection.parts[file as usize].frames;
        // Where the shared records are now, by their old numbers.
        let mut shared_places: Vec<(u32, usize)> = Vec::new();
        for &n in kept {
            let Frame { section, at, len, ref relocations, function } = frames[n as usize];
            let new = out.bytes.len();
            out.bytes.extend(&object.sections[section as usize].bytes[at as usize..(at + len) as usize]);
            if let Some((shared, _)) = function {
                let place = shared_places.iter().rev().find(|(number, _)| *number == shared);
                let distance = place.map_or(0, |(_, place)| new + 4 - place) as u32;
                out.bytes[new + 4..new + 8].copy_from_slice(&distance.to_le_bytes());
            } else {
                shared_places.push((n, new));
            }
            for relocation in object.relocations_by_number(section, relocations.clone()) {
                let problem = |fault| Problem::File { file: self.inputs[file as usize].name.clone(), fault };
                let relocation = relocation.map_err(problem)?;
                let place = new + (relocation.at - u64::from(at)) as usize;
                if function.is_some() && place == new + 8 {
                    let to = self.address(self.who(file, object, relocation.symbol));
                    out.functions.push((to.wrapping_add_signed(relocation.addend), start + new as u64));
                }
                self.relocate(file, object, relocation, start + place as u64, &mut out.bytes[place..], None)
                    .map_err(|why| self.relocation_problem(file, section, relocation.at, why))?;
            }
        }
        Ok(out)
    }

    /// Changes the field at `address`, which `field` starts with, and says how long it is. `gone` is what debug
    /// information says about things that are not in the program.
    pub fn relocate(
        &self,
        file: u32,
        object: &Object<'_>,
        relocation: Relocation,
        address: u64,
        field: &mut [u8],
        gone: Option<u64>,
    ) -> Result<usize, &'static str> {
        let Relocation { kind, symbol, addend, .. } = relocation;
        let who = self.who(file, object, symbol);
        let to = || self.address(who).wrapping_add_signed(addend);
        let distance = |to: u64| to.wrapping_add_signed(addend).wrapping_sub(address);
        let slot = |slot| self.slot(slot).map(distance).ok_or("a slot is missing");
        // Debug information is about what is in this file, whatever the loader finds.
        let is_ours = |name: u32| gone.is_some() && self.is_exported[name as usize];
        let import = who.name().filter(|&name| self.is_import(name) && !is_ours(name));
        if let Some(gone) = gone
            && (import.is_some() || self.class(who).is_ok_and(|class| class == Class::Absent))
        {
            return put(field, gone, if matches!(kind, x64::ADDRESS | x64::OFFSET_IN_MODULE) { 8 } else { 4 });
        }
        match kind {
            x64::NONE | x64::CALL_OF_FINDER => Ok(0),
            // The loader writes the address of something in a library.
            x64::ADDRESS => put(field, if import.is_some() { 0 } else { to() }, 8),
            x64::DISTANCE | x64::CALL => {
                let to = import.map_or(Some(self.address(who)), |name| self.call(name));
                put_signed(field, distance(to.ok_or("a jump is missing")?))
            }
            x64::DISTANCE_64 => put(field, distance(self.address(who)), 8),
            x64::SLOT | x64::SLOT_OR_LESS | x64::SLOT_OR_LESS_WIDE => put_signed(field, slot(Slot::Address(who))?),
            x64::SLOT_OF_MODULE => put_signed(field, slot(Slot::Module(who))?),
            x64::SLOT_OF_THIS_MODULE => put_signed(field, slot(Slot::ThisModule)?),
            x64::SLOT_OF_OFFSET => put_signed(field, slot(Slot::Offset(who))?),
            x64::SLOT_OF_FINDER => put_signed(field, slot(Slot::Finder(who))?),
            x64::DISTANCE_TO_SLOTS => put_signed(field, distance(self.got)),
            x64::OFFSET_IN_MODULE => put(field, to().wrapping_sub(self.threads.0), 8),
            x64::OFFSET_IN_MODULE_32 => put_signed(field, to().wrapping_sub(self.threads.0)),
            x64::OFFSET_FROM_THREAD => put(field, to().wrapping_sub(self.threads.1), 8),
            x64::OFFSET_FROM_THREAD_32 => put_signed(field, to().wrapping_sub(self.threads.1)),
            x64::ADDRESS_32 if to() > u64::from(u32::MAX) => Err("does not fit into 32 bits"),
            x64::ADDRESS_32 => put(field, to(), 4),
            x64::ADDRESS_32_SIGNED => put_signed(field, to()),
            _ => Err("a relocation of an unknown kind"),
        }
    }
}

/// The records of an object as they are in the program.
#[derive(Default)]
pub(crate) struct Frames {
    pub bytes: Vec<u8>,
    /// For each function its address and that of its record.
    pub functions: Vec<(u64, u64)>,
}

/// Where a relocation is.
#[derive(Clone, Copy)]
struct Origin {
    file: u32,
    section: u32,
    is_writable: bool,
}

impl Uses {
    /// Notes what a relocation needs, or says why it cannot be done.
    fn add(
        &mut self,
        places: &Places<'_>,
        from: Origin,
        relocation: Relocation,
        to: Who,
        class: Class,
    ) -> Result<(), &'static str> {
        let import = to.name().filter(|_| class == Class::Import);
        if class == Class::Absent {
            return Err("refers to a section that is not in the program");
        }
        match relocation.kind {
            x64::NONE | x64::OFFSET_IN_MODULE_32 | x64::OFFSET_IN_MODULE | x64::DISTANCE_TO_SLOTS => {}
            x64::CALL_OF_FINDER => {}
            x64::SLOT_OF_FINDER if !matches!(class, Class::ThreadLocal | Class::Import) => {
                return Err("the place of a thread-local variable that is nowhere");
            }
            x64::SLOT_OF_FINDER => self.slots.push(Slot::Finder(to)),
            x64::ADDRESS if class == Class::Absolute => {}
            x64::ADDRESS if class == Class::ThreadLocal => return Err("the address of a thread-local variable"),
            x64::ADDRESS if !from.is_writable => return Err("an address in memory that cannot be written"),
            x64::ADDRESS => {
                let (Origin { file, section, .. }, Relocation { at, addend, .. }) = (from, relocation);
                self.dynamic.push(Dynamic { file, section, at, to, addend, import });
            }
            x64::CALL => self.calls.extend(import),
            x64::DISTANCE => match import {
                // Older compilers do not say that it is a call.
                Some(name) if places.is_function(name) => self.calls.push(name),
                Some(_) => return Err("the distance to a variable that the loader looks for"),
                None => {}
            },
            x64::DISTANCE_64 if import.is_some() => return Err("the distance to something that the loader looks for"),
            x64::DISTANCE_64 => {}
            x64::SLOT | x64::SLOT_OR_LESS | x64::SLOT_OR_LESS_WIDE => self.slots.push(Slot::Address(to)),
            x64::SLOT_OF_MODULE => self.slots.push(Slot::Module(to)),
            x64::SLOT_OF_THIS_MODULE => self.slots.push(Slot::ThisModule),
            x64::SLOT_OF_OFFSET => self.slots.push(Slot::Offset(to)),
            x64::OFFSET_FROM_THREAD_32 | x64::OFFSET_FROM_THREAD if import.is_some() || places.is_library => {
                return Err("a fixed place for a thread-local variable of a library");
            }
            x64::OFFSET_FROM_THREAD_32 | x64::OFFSET_FROM_THREAD => {}
            x64::ADDRESS_32 | x64::ADDRESS_32_SIGNED if class == Class::Absolute => {}
            x64::ADDRESS_32 | x64::ADDRESS_32_SIGNED => {
                return Err("an address in 32 bits, in a program that can be anywhere");
            }
            _ => return Err("a relocation of an unknown kind"),
        }
        Ok(())
    }
}

/// Writes the low bytes of a number, and returns how many.
fn put(field: &mut [u8], value: u64, len: usize) -> Result<usize, &'static str> {
    let field = field.get_mut(..len).ok_or("not inside of the section")?;
    field.copy_from_slice(&value.to_le_bytes()[..len]);
    Ok(len)
}

/// Writes a number with a sign into four bytes.
fn put_signed(field: &mut [u8], value: u64) -> Result<usize, &'static str> {
    let value = i32::try_from(value as i64).map_err(|_| "too far")?;
    put(field, u64::from(value as u32), 4)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_that_do_not_fit_are_errors() {
        let mut field = [0; 8];
        assert_eq!(put_signed(&mut field, i32::MAX as u64), Ok(4));
        assert_eq!(field, [0xff, 0xff, 0xff, 0x7f, 0, 0, 0, 0]);
        assert_eq!(put_signed(&mut field, i64::from(i32::MIN) as u64), Ok(4));
        assert_eq!(field, [0, 0, 0, 0x80, 0, 0, 0, 0]);
        assert_eq!(put_signed(&mut field, i32::MAX as u64 + 1), Err("too far"));
        assert_eq!(put_signed(&mut field, i64::from(i32::MIN) as u64 - 1), Err("too far"));
        assert_eq!(put(&mut field[..7], 0, 8), Err("not inside of the section"));
        assert_eq!(put_signed(&mut field[..3], 0), Err("not inside of the section"));
    }
}
