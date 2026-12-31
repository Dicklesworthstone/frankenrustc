//! Reads assembly in Intel's syntax, which is that of `asm!`, and encodes it.
//!
//! LLVM decides what a text means, and which bytes it gives: of all forms that fit, the shortest one. The forms are the rows
//! of the table, so hardly anything is known here about a single instruction. Whatever is not known is an error with its
//! name: labels, directives, names of items, and every instruction without a row.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::{Code, Cond, Gpr, Kind, Mem, Operand, ROWS, RowInfo, Scale, Segment, Xmm, encode};

/// What is wrong with a text.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Wrong {
    /// Counted from 1.
    pub line: u32,
    pub why: String,
}

/// Appends the code of some assembly, or nothing if there is a mistake in it. The program has asked for these instructions,
/// so they need no feature.
pub fn assemble(c: &mut Code, text: &str) -> Result<(), Wrong> {
    let before = c.bytes.len();
    let done = statements(text).and_then(|all| {
        all.iter().try_for_each(|(line, one)| instruction(c, one).map_err(|why| Wrong { line: *line, why }))
    });
    if done.is_err() {
        c.bytes.truncate(before);
    }
    done
}

/// The statements without their comments, each with the line in which it ends.
fn statements(text: &str) -> Result<Vec<(u32, String)>, Wrong> {
    let mut all = Vec::new();
    let (mut line, mut one) = (1, String::new());
    let mut rest = text.chars().peekable();
    while let Some(c) = rest.next() {
        match (c, rest.peek()) {
            ('/', Some('*')) => {
                rest.next();
                let (start, mut last) = (line, ' ');
                loop {
                    let Some(c) = rest.next() else {
                        return Err(Wrong { line: start, why: "a comment without an end".to_owned() });
                    };
                    line += u32::from(c == '\n');
                    if (last, c) == ('*', '/') {
                        break;
                    }
                    last = c;
                }
                one.push(' ');
            }
            ('/', Some('/')) | ('#', _) => while rest.next_if(|c| *c != '\n').is_some() {},
            ('\n' | ';', _) => {
                all.push((line, core::mem::take(&mut one)));
                line += u32::from(c == '\n');
            }
            _ => one.push(c.to_ascii_lowercase()),
        }
    }
    all.push((line, one));
    Ok(all)
}

/// An operand as it is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Given {
    /// With the number of bits that its name means.
    Gpr(Gpr, u32),
    Xmm(Xmm),
    /// With its size in bits, if the text says it.
    Memory(Mem, Option<u32>),
    Number(i128),
}

fn instruction(c: &mut Code, text: &str) -> Result<(), String> {
    let text = text.trim();
    if text.is_empty() {
        return Ok(());
    }
    if let Some((label, _)) = text.split_once(':').filter(|(label, _)| !label.contains([' ', '\t', '['])) {
        return Err(format!("the label `{label}`"));
    }
    let (first, mut rest) = split_word(text);
    if first.starts_with('.') {
        return Err(format!("the directive `{first}`"));
    }
    let mut name = first.to_owned();
    if first == "lock" {
        let (next, others) = split_word(rest);
        rest = others;
        name = format!("lock {next}");
    }
    let mut given = match rest {
        "" => Vec::new(),
        _ => rest.split(',').map(operand).collect::<Result<Vec<_>, _>>()?,
    };
    if let ("rol" | "ror" | "shl" | "shr" | "sar", [_, Given::Number(1)]) = (name.as_str(), &given[..]) {
        // Without the number, this is the form for one bit.
        given.pop();
    }

    if let Some(bytes) = exchange(&name, &given) {
        c.bytes.extend_from_slice(&bytes);
        return Ok(());
    }

    let mut best: Option<Vec<u8>> = None;
    // The sizes of memory that a form exists for, one bit for each.
    let mut sizes = 0;
    let mut is_known = false;
    for row in &ROWS {
        let Some((condition, forms)) = operands_of(row.template, &name) else { continue };
        is_known = true;
        let Some(mut operands) = fit(row, condition, forms, &given) else { continue };
        let mut take = |operands: &[Operand]| {
            let mut code = Code::new(&[]);
            // An error is a number that is too large for this form.
            let fits = code.asked_for(|c| encode(c, row.row, operands)).is_ok();
            if fits && best.as_ref().is_none_or(|best| code.bytes.len() < best.len()) {
                best = Some(code.bytes);
            }
            fits
        };
        if !take(&operands) {
            continue;
        }
        sizes |= row.operands.iter().filter_map(|operand| memory_bits(operand.kind)).sum::<u32>();
        let pair = match &mut operands[..] {
            [.., one @ Operand::Xmm(_), other @ Operand::Xmm(_)] if row.either => Some((one, other)),
            // These comparisons do not ask which number is larger: equal, not equal, and whether one is not a number.
            [.., one @ Operand::Xmm(_), other @ Operand::Xmm(_), Operand::Imm(which)]
                if matches!(name.as_str(), "vcmpps" | "vcmppd") && matches!(*which & 7, 0 | 3 | 4 | 7) =>
            {
                Some((one, other))
            }
            _ => None,
        };
        if let Some((one, other)) = pair {
            // The prefix can be shorter the other way round.
            core::mem::swap(one, other);
            take(&operands);
        }
    }
    if !is_known {
        return Err(format!("the instruction `{name}`"));
    }
    if sizes.count_ones() > 1 {
        return Err(format!("`{text}` does not say how large the memory is"));
    }
    let best = best.ok_or_else(|| format!("the operands of `{text}`"))?;
    c.bytes.extend_from_slice(&best);
    Ok(())
}

/// The short form of `xchg` with `rax`. It cannot be a row: for `eax` with itself, these bytes are `nop`, which leaves the
/// upper half of the register as it is.
fn exchange(name: &str, given: &[Given]) -> Option<Vec<u8>> {
    let (one, other, bits) = match (name, given) {
        ("xchg", &[Given::Gpr(one, bits @ (16 | 32 | 64)), Given::Gpr(other, same)]) if bits == same => {
            (one, other, bits)
        }
        _ => return None,
    };
    let other = match (one, other) {
        (Gpr::RAX, Gpr::RAX) if bits == 32 => return None,
        (Gpr::RAX, other) | (other, Gpr::RAX) => other.number(),
        _ => return None,
    };
    let mut bytes = Vec::new();
    if bits == 16 {
        bytes.push(0x66);
    }
    // With itself it is `nop`, for which the size does not matter.
    let rex = u8::from(bits == 64 && other != 0) << 3 | other >> 3;
    if rex != 0 {
        bytes.push(0x40 | rex);
    }
    bytes.push(0x90 | other & 7);
    Some(bytes)
}

fn split_word(text: &str) -> (&str, &str) {
    let (word, rest) = text.split_once([' ', '\t']).unwrap_or((text, ""));
    (word, rest.trim())
}

/// The operands in the template of a row, and the condition in its name, if the row is for an instruction of this name.
fn operands_of<'t>(template: &'t str, name: &str) -> Option<(Option<Cond>, &'t str)> {
    let prefix = if template.starts_with("lock ") { "lock ".len() } else { 0 };
    let end = template[prefix..].find(' ').map_or(template.len(), |end| prefix + end);
    let (head, operands) = (&template[..end], template[end..].trim_start());
    match head.split_once("{cc}") {
        // Both names stand for the long form with a number of 64 bits.
        None => (head == name || head == "movabs" && name == "mov").then_some((None, operands)),
        Some((before, after)) => Some((Some(condition(name.strip_prefix(before)?.strip_suffix(after)?)?), operands)),
    }
}

fn condition(name: &str) -> Option<Cond> {
    const NAMES: [&[&str]; 16] = [
        &["o"],
        &["no"],
        &["b", "c", "nae"],
        &["ae", "nc", "nb"],
        &["e", "z"],
        &["ne", "nz"],
        &["be", "na"],
        &["a", "nbe"],
        &["s"],
        &["ns"],
        &["p", "pe"],
        &["np", "po"],
        &["l", "nge"],
        &["ge", "nl"],
        &["le", "ng"],
        &["g", "nle"],
    ];
    NAMES.iter().position(|names| names.contains(&name)).map(|at| Cond::ALL[at])
}

/// The operands for the encoder, if the row takes what is written.
fn fit(row: &RowInfo, condition: Option<Cond>, forms: &str, given: &[Given]) -> Option<Vec<Operand>> {
    let mut kinds = row.operands.iter().map(|operand| operand.kind);
    let mut all = Vec::with_capacity(row.operands.len());
    if let Some(condition) = condition {
        kinds.next();
        all.push(Operand::Cond(condition));
    }
    let mut forms = forms.split(", ").filter(|form| !form.is_empty());
    // How many bits an instruction computes with is in its first operand.
    let mut width = None;
    for &given in given {
        let form = forms.next()?;
        if !form.starts_with('{') {
            // This operand is always the same.
            let same = operand(form).ok()?;
            if same != given {
                return None;
            }
            if let Given::Gpr(_, bits) = same {
                width.get_or_insert(bits);
            }
            continue;
        }
        let kind = kinds.next()?;
        width = width.or(register_bits(kind)).or(memory_bits(kind));
        all.push(match (kind, given) {
            (Kind::X, Given::Xmm(register)) => Operand::Xmm(register),
            (Kind::Address, Given::Memory(memory, _)) => Operand::Mem(memory),
            (_, Given::Gpr(register, bits)) if register_bits(kind) == Some(bits) => Operand::Gpr(register),
            (_, Given::Memory(memory, bits)) if memory_bits(kind).is_some_and(|of| bits.is_none_or(|b| b == of)) => {
                Operand::Mem(memory)
            }
            (_, Given::Number(number)) => Operand::Imm(immediate(kind, number, width)?),
            _ => return None,
        });
    }
    forms.next().is_none().then_some(all)
}

fn register_bits(kind: Kind) -> Option<u32> {
    Some(match kind {
        Kind::R8 => 8,
        Kind::R16 => 16,
        Kind::R32 => 32,
        Kind::R64 => 64,
        _ => return None,
    })
}

fn memory_bits(kind: Kind) -> Option<u32> {
    Some(match kind {
        Kind::M8 => 8,
        Kind::M16 => 16,
        Kind::M32 => 32,
        Kind::M64 => 64,
        Kind::M128 => 128,
        _ => return None,
    })
}

/// A number as the encoder wants it. An instruction that computes with 32 bits takes 0xffffffff for -1. Whether the field
/// has room for the number is up to the encoder.
fn immediate(kind: Kind, number: i128, width: Option<u32>) -> Option<i64> {
    let wraps = |bits: u32| (-(1 << (bits - 1))..1 << bits).contains(&number);
    match kind {
        Kind::U5 | Kind::U6 => i64::try_from(number).ok(),
        Kind::U8 => wraps(8).then_some((number & 0xff) as i64),
        Kind::U32 => wraps(32).then_some((number & 0xffff_ffff) as i64),
        Kind::I8 | Kind::I16 | Kind::I32 | Kind::I64 => {
            // With nothing but a number, `push` writes 64 bits.
            let bits = width.unwrap_or(64);
            if bits > 64 {
                return None;
            }
            wraps(bits).then_some(((number << (128 - bits)) >> (128 - bits)) as i64)
        }
        // A number as the target of a jump is an address, and that is only known to the linker.
        _ => None,
    }
}

fn operand(text: &str) -> Result<Given, String> {
    const SIZES: [(&str, u32); 5] = [("byte", 8), ("word", 16), ("dword", 32), ("qword", 64), ("xmmword", 128)];
    let text = text.trim();
    let unknown = || format!("the operand `{text}`");
    if let Some((register, bits)) = Gpr::named(text) {
        return Ok(Given::Gpr(register, bits));
    }
    if let Some(number) = text.strip_prefix("xmm").and_then(number) {
        let register = u8::try_from(number).ok().and_then(Xmm::new);
        return register.map(Given::Xmm).ok_or_else(unknown);
    }
    if let Some(number) = number(text) {
        return Ok(Given::Number(number));
    }
    let (word, rest) = split_word(text);
    let size = SIZES.iter().find(|(name, _)| *name == word).map(|(_, bits)| *bits);
    let mut rest = match size {
        Some(_) => rest.strip_prefix("ptr").ok_or_else(unknown)?.trim_start(),
        None => text,
    };
    let mut segment = None;
    for (name, one) in [("fs:", Segment::Fs), ("gs:", Segment::Gs)] {
        if let Some(after) = rest.strip_prefix(name) {
            (segment, rest) = (Some(one), after.trim_start());
        }
    }
    let inside = rest.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')).ok_or_else(unknown)?;
    let memory = address(inside).ok_or_else(unknown)?;
    Ok(Given::Memory(segment.map_or(memory, |segment| memory.in_segment(segment)), size))
}

/// What stands between brackets: at most a base, an index with its factor, and numbers.
fn address(text: &str) -> Option<Mem> {
    let (mut base, mut index, mut from_here, mut distance) = (None, None, false, 0i128);
    let mut rest = text.trim_start();
    let mut minus = false;
    loop {
        // Before a term there can be signs. Behind the last one there has to be a term.
        while let Some(sign) = rest.chars().next().filter(|c| ['+', '-'].contains(c)) {
            minus ^= sign == '-';
            rest = rest[1..].trim_start();
        }
        let end = rest.find(['+', '-']).unwrap_or(rest.len());
        let term = rest[..end].trim();
        if let Some(number) = number(term) {
            distance += if minus { -number } else { number };
        } else if minus {
            return None;
        } else if let Some((one, other)) = term.split_once('*') {
            let (one, other) = (one.trim(), other.trim());
            let (register, factor) = if Gpr::named(one).is_some() { (one, other) } else { (other, one) };
            let scale = match number(factor)? {
                1 => Scale::One,
                2 => Scale::Two,
                4 => Scale::Four,
                8 => Scale::Eight,
                _ => return None,
            };
            if index.replace((wide(register)?, scale)).is_some() {
                return None;
            }
        } else if term == "rip" && !from_here {
            from_here = true;
        } else {
            let register = wide(term)?;
            match (base, index) {
                (None, _) => base = Some(register),
                (Some(_), None) => index = Some((register, Scale::One)),
                _ => return None,
            }
        }
        rest = rest[end..].trim_start();
        if rest.is_empty() {
            break;
        }
        minus = false;
    }
    let distance = i32::try_from(distance).ok()?;
    // The stack pointer has no number as an index. Without a factor it can be the base just as well.
    if let (Some(other), Some((Gpr::RSP, Scale::One))) = (base, index) {
        (base, index) = (Some(Gpr::RSP), Some((other, Scale::One)));
    }
    Some(match (from_here, base, index) {
        (true, None, None) => Mem::rip(distance),
        (true, ..) => return None,
        (false, Some(base), Some((index, scale))) => Mem::indexed(base, index, scale, distance),
        (false, Some(base), None) => Mem::base(base, distance),
        (false, None, Some((index, scale))) => Mem::scaled(index, scale, distance),
        (false, None, None) => Mem::absolute(distance),
    })
}

/// A register that can be part of an address.
fn wide(name: &str) -> Option<Gpr> {
    Gpr::named(name).filter(|(_, bits)| *bits == 64).map(|(register, _)| register)
}

fn number(text: &str) -> Option<i128> {
    let (minus, digits) = match text.strip_prefix('-') {
        Some(rest) => (true, rest.trim_start()),
        None => (false, text),
    };
    let (digits, base) = if let Some(digits) = digits.strip_prefix("0x") {
        (digits, 16)
    } else if let Some(digits) = digits.strip_prefix("0b") {
        (digits, 2)
    } else if digits.len() > 1 && digits.starts_with('0') {
        // Not everybody agrees on what this is.
        return None;
    } else {
        (digits, 10)
    };
    if digits.starts_with('+') {
        return None;
    }
    let number = i128::from(u64::from_str_radix(digits, base).ok()?);
    Some(if minus { -number } else { number })
}
