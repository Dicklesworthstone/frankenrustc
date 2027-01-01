//! Changes that nobody knows the meaning of, and a judge for files that the checker accepts all the same.

use std::collections::{BTreeSet, HashSet};

use frc_export::*;
use frc_reflex::program::Program;
use frc_reflex::sinew::functions::Functions;

use crate::records::Records;

/// Random numbers: SplitMix64, where the state counts up, so that near seeds have nothing in common.
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Self {
        Random(seed.wrapping_mul(0xd134_2543_de82_ef95))
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mixed = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let mixed = (mixed ^ mixed >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ mixed >> 31
    }

    /// A number that is smaller than this one, or 0.
    pub fn below(&mut self, limit: usize) -> usize {
        (self.next() % limit.max(1) as u64) as usize
    }

    pub fn one_of<'a, T>(&mut self, all: &'a [T]) -> &'a T {
        &all[self.below(all.len())]
    }
}

/// Exchanges two of these, if there are two.
fn swap<T>(all: &mut [T], random: &mut Random) {
    if !all.is_empty() {
        let (one, other) = (random.below(all.len()), random.below(all.len()));
        all.swap(one, other);
    }
}

/// Replaces one of these by a copy of another one.
fn copy<T: Clone>(all: &mut [T], random: &mut Random) {
    if !all.is_empty() {
        let (one, other) = (random.below(all.len()), random.below(all.len()));
        all[one] = all[other].clone();
    }
}

/// Changes one word of a record to another one, so that it can still be read.
fn word<T: Record + PartialEq>(all: &mut [T], random: &mut Random) -> Option<usize> {
    if all.is_empty() {
        return None;
    }
    let at = random.below(all.len());
    let mut words = Vec::new();
    all[at].put(&mut words);
    for _ in 0..20 {
        let mut new = words.clone();
        let place = random.below(new.len());
        new[place] = match random.below(6) {
            0 => new[place].wrapping_add(1),
            1 => new[place].wrapping_sub(1),
            2 => *random.one_of(&words),
            3 => random.below(4) as u32,
            4 => new[place] ^ 1 << random.below(32),
            _ => random.below(2 * new[place] as usize + 2) as u32,
        };
        let bytes: Vec<u8> = new.iter().flat_map(|word| word.to_le_bytes()).collect();
        let mut cursor = Cursor::new(&bytes);
        if let Ok(record) = T::get(&mut cursor)
            && cursor.left() == 0
            && record != all[at]
        {
            all[at] = record;
            return Some(at);
        }
    }
    None
}

fn operands_of(value: &mut Rvalue) -> Vec<&mut Operand> {
    match value {
        Rvalue::Use { value }
        | Rvalue::UseWithoutRetag { value }
        | Rvalue::Repeat { value, .. }
        | Rvalue::Cast { value, .. }
        | Rvalue::Unary { a: value, .. }
        | Rvalue::WrapBinder { value, .. } => vec![value],
        Rvalue::Binary { a, b, .. } => vec![a, b],
        Rvalue::Aggregate { fields, .. } => fields.iter_mut().collect(),
        _ => Vec::new(),
    }
}

/// Changes one part of a body, or puts a part from somewhere else in its place.
fn body(body: &mut Body, random: &mut Random) -> &'static str {
    let count = body.blocks.len();
    if count == 0 {
        return "nothing";
    }
    let (at, other) = (random.below(count), random.below(count));
    let statements = |body: &Body, block: usize| body.blocks[block].statements.len();
    match random.below(14) {
        0 => {
            swap(&mut body.blocks[at].statements, random);
            "two statements exchanged"
        }
        1 if statements(body, at) > 0 => {
            let place = random.below(statements(body, at));
            body.blocks[at].statements.remove(place);
            "a statement left out"
        }
        2 if statements(body, other) > 0 => {
            let one = random.one_of(&body.blocks[other].statements).clone();
            let place = random.below(statements(body, at) + 1);
            body.blocks[at].statements.insert(place, one);
            "a statement of another block"
        }
        3 => {
            let (one, two) = (body.blocks[at].end.clone(), body.blocks[other].end.clone());
            (body.blocks[at].end, body.blocks[other].end) = (two, one);
            "the ends of two blocks exchanged"
        }
        4 => {
            let to = Block(other as u32);
            match &mut body.blocks[at].end.kind {
                TerminatorKind::Goto { to: old, .. }
                | TerminatorKind::Drop { to: old, .. }
                | TerminatorKind::Assert { to: old, .. }
                | TerminatorKind::Call { to: Some(old), .. } => *old = to,
                TerminatorKind::Switch { targets, .. } => {
                    let which = random.below(targets.len());
                    targets[which] = to;
                }
                end => *end = TerminatorKind::Goto { to, unroll: Vec::new() },
            }
            "another way out of a block"
        }
        5 | 6 => {
            // An operand of one assignment goes to another one.
            let mut all: Vec<_> = body.blocks.iter_mut().flat_map(|block| &mut block.statements).collect();
            all.retain(|one| matches!(one.kind, StatementKind::Assign { .. }));
            if all.is_empty() {
                return "nothing";
            }
            let mut pick = |random: &mut Random, with: Option<Operand>| {
                let one = random.below(all.len());
                let StatementKind::Assign { value, .. } = &mut all[one].kind else { return None };
                let mut operands = operands_of(value);
                let count = operands.len();
                let old = operands.get_mut(random.below(count))?;
                Some(match with {
                    Some(new) => std::mem::replace(*old, new),
                    None => old.clone(),
                })
            };
            let found = (0..10).find_map(|_| pick(random, None));
            (0..10).find_map(|_| pick(random, found.clone()).filter(|_| found.is_some()));
            "another operand"
        }
        7 => {
            let mut all: Vec<_> = body.blocks.iter_mut().flat_map(|block| &mut block.statements).collect();
            all.retain(|one| matches!(one.kind, StatementKind::Assign { .. }));
            if all.is_empty() {
                return "nothing";
            }
            let StatementKind::Assign { value: new, .. } = random.one_of(&all).kind.clone() else { return "nothing" };
            let to = random.below(all.len());
            if let StatementKind::Assign { value, .. } = &mut all[to].kind {
                *value = new;
            }
            "the value of another assignment"
        }
        8 => {
            let (one, two) = (random.below(body.locals.len()), random.below(body.locals.len()));
            let old = body.locals[one].ty;
            body.locals[one].ty = std::mem::replace(&mut body.locals[two].ty, old);
            "the types of two locals exchanged"
        }
        9 => {
            swap(&mut body.blocks, random);
            "two blocks exchanged"
        }
        10 => {
            if let TerminatorKind::Call { args, .. } = &mut body.blocks[at].end.kind {
                swap(args, random);
            }
            "two arguments exchanged"
        }
        11 => {
            let local = Local(random.below(body.locals.len()) as u32);
            let kind = match random.below(2) {
                0 => StatementKind::StorageDead { local },
                _ => StatementKind::StorageLive { local },
            };
            let (span, scope) = (body.blocks[at].end.span, body.blocks[at].end.scope);
            let place = random.below(statements(body, at) + 1);
            body.blocks[at].statements.insert(place, Statement { span, scope, kind });
            "storage that begins or ends somewhere"
        }
        12 => {
            let StatementKind::Assign { to, .. } = (match statements(body, other) {
                0 => return "nothing",
                count => body.blocks[other].statements[random.below(count)].kind.clone(),
            }) else {
                return "nothing";
            };
            let count = statements(body, at);
            if count > 0
                && let StatementKind::Assign { to: old, .. } = &mut body.blocks[at].statements[random.below(count)].kind
            {
                *old = to;
            }
            "a value that goes somewhere else"
        }
        _ => {
            body.blocks[at].cleanup = !body.blocks[at].cleanup;
            "a cleanup that is none"
        }
    }
}

/// Changes what fills the slots of a body.
fn filled(f: &mut Records, random: &mut Random) -> String {
    let here: Vec<_> = (0..f.instances.len()).filter(|at| f.instances[*at].filled.is_some()).collect();
    if here.is_empty() {
        return "nothing".to_string();
    }
    let (at, other) = (*random.one_of(&here), *random.one_of(&here));
    let (abi, filled) = (f.instances[other].abi, f.instances[at].filled.as_mut().unwrap());
    let what = match random.below(7) {
        0 => {
            copy(&mut filled.types, random);
            "the type of another slot"
        }
        1 => {
            copy(&mut filled.consts, random);
            "the constant of another slot"
        }
        2 | 3 => {
            copy(&mut filled.links, random);
            "the link of another slot"
        }
        4 => {
            filled.dead.pop();
            "a dead block less"
        }
        5 => {
            f.instances[at].abi = abi;
            "the convention of another function"
        }
        _ => {
            f.instances[at].track_caller = !f.instances[at].track_caller;
            "whether it asks for the place of the call"
        }
    };
    format!("{what} in instance {at}")
}

fn layout(f: &mut Records, random: &mut Random) -> &'static str {
    if f.layouts.is_empty() {
        return "nothing";
    }
    let (one, other) = (random.below(f.layouts.len()), random.below(f.layouts.len()));
    let other = f.layouts[other].clone();
    let layout = &mut f.layouts[one];
    match random.below(8) {
        0 => layout.size += layout.align,
        1 => layout.align *= 2,
        2 => layout.repr = other.repr,
        3 => layout.shape = other.shape,
        4 => layout.variants = other.variants,
        5 => {
            if let Shape::Struct { fields } = &mut layout.shape
                && !fields.is_empty()
            {
                let (one, two) = (random.below(fields.len()), random.below(fields.len()));
                let old = fields[one].offset;
                fields[one].offset = std::mem::replace(&mut fields[two].offset, old);
            }
        }
        6 => layout.uninhabited = !layout.uninhabited,
        _ => {
            if let Variants::Many { all, encoding, .. } = &mut layout.variants {
                swap(all, random);
                if let TagEncoding::Niche { start, .. } = encoding {
                    *start ^= random.below(2) as u128;
                }
            }
        }
    }
    "a part of a layout"
}

/// Changes something somewhere. Returns what.
pub fn change(f: &mut Records, random: &mut Random) -> String {
    /// Changes a word in a record of one of these tables.
    macro_rules! a_word {
        ($($field:ident),*) => {{
            let all: &[(&str, fn(&mut Records, &mut Random) -> Option<usize>)] =
                &[$((stringify!($field), |f, random| word(&mut f.$field, random))),*];
            let (name, change) = random.one_of(all);
            format!("a word in record {:?} of {name}", change(f, random))
        }};
    }
    match random.below(17) {
        0..6 if !f.bodies.is_empty() => {
            let at = random.below(f.bodies.len());
            format!("{} in body {at}", body(&mut f.bodies[at], random))
        }
        6 | 7 => filled(f, random),
        8 => layout(f, random).to_string(),
        9 | 10 => a_word!(bodies),
        11 if !f.abis.is_empty() => {
            let at = random.below(f.abis.len());
            let other = random.one_of(&f.abis).clone();
            if let (Some(pass), Some(new)) = (f.abis.get_mut(at).map(|abi| &mut abi.ret), other.args.first()) {
                *pass = new.clone();
            }
            format!("another result in convention {at}")
        }
        12 => a_word!(instances),
        13 if !f.bytes.is_empty() => {
            let at = random.below(f.bytes.len());
            f.bytes[at] ^= 1 << random.below(8);
            format!("a bit of byte {at}")
        }
        _ => a_word!(
            metas, types, adts, layouts, consts, allocs, statics, abis, units, callers, spans, defs, files, rejections
        ),
    }
}

/// What happens to whoever makes code from a file.
#[derive(Default)]
pub struct Judge {
    /// What the importer or the generator do not know how to handle.
    pub missing: BTreeSet<String>,
    /// What would be a wrong program.
    pub wrong: Vec<String>,
}

impl Judge {
    /// Makes the functions of a file that the checker has accepted, as far as they are not the same as in the good one.
    pub fn of(file: &[u8], good: &Records) -> Judge {
        let mut judge = Judge::default();
        let program = Program::new(Export::open(file).unwrap()).unwrap();
        let new = Records::read(file);
        // Whoever changes a table can change every function. Otherwise only some are others.
        let same = new.types == good.types
            && new.adts == good.adts
            && new.layouts == good.layouts
            && new.consts == good.consts
            && new.allocs == good.allocs
            && new.bytes == good.bytes
            && new.statics == good.statics
            && new.metas == good.metas;
        let bodies: HashSet<_> = (0..new.bodies.len()).filter(|at| new.bodies[*at] == good.bodies[*at]).collect();
        let mut functions = Functions::new(&program);
        for inst in program.here() {
            let (one, old) = (&new.instances[inst.index()], &good.instances[inst.index()]);
            let body = one.filled.as_ref().unwrap().body.index();
            if same && new.abis == good.abis && one == old && bodies.contains(&body) {
                continue;
            }
            match functions.make(inst) {
                Ok(_) => {}
                Err(why) if why.contains("the verifier refuses") => {
                    judge.wrong.push(format!("instance {}: {why}", inst.0))
                }
                Err(why) => _ = judge.missing.insert(why.to_string()),
            }
        }
        judge
    }
}
