//! Turns `tables/aarch64.isa` into encoder functions.
//!
//! An encoding is the 32-bit word from its highest bit down, as in the diagrams of the Arm manual: `0` and `1`, and the
//! names of fields. `d n m a t u s` are register fields of five bits. `i[11:0]` stands for bits 11 to 0 of the
//! immediate `i`, so an immediate can lie in several pieces. `cc` has four bits.
//!
//! An operand names its field after a dot: `{x.d w}`, `#{u12.i}`. Number 31 is the zero register for the kinds `x` and
//! `w` and the stack pointer for `xsp` and `wsp`. Immediates:
//!
//! - `u12`, `s9`: unsigned and signed, with that many bits. `u12x8`: a multiple of 8, stored divided by it.
//! - `rel26x4`: signed, counted from this instruction. `page21`: the same in pages of 4096 bytes.
//! - `log64`, `log32`: a logical immediate, 13 bits. `lsl64`, `lsl32`: a left shift, 12 bits.

use crate::table::{self, RawRow, TableError, fail};
use std::collections::BTreeMap;
use std::fmt::Write;

const FLAGS: &str = "nzcv";
const REGISTERS: [&str; 7] = ["d", "n", "m", "a", "t", "u", "s"];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// The variant of the run-time `Kind`, and the method that gives the number for this kind of field.
    Gpr(&'static str, &'static str),
    Vector(&'static str),
    Cond,
    Unsigned(u32, u32),
    Signed(u32, u32),
    Relative(u32, u32),
    Logical(u32),
    ShiftLeft(u32),
}

impl Kind {
    /// The width of an immediate's field.
    fn bits(self) -> Option<u32> {
        match self {
            Kind::Unsigned(bits, _) | Kind::Signed(bits, _) | Kind::Relative(bits, _) => Some(bits),
            Kind::Logical(_) => Some(13),
            Kind::ShiftLeft(_) => Some(12),
            _ => None,
        }
    }

    fn code(self) -> String {
        match self {
            Kind::Gpr(variant, _) | Kind::Vector(variant) => format!("Kind::{variant}"),
            Kind::Cond => "Kind::Cond".to_owned(),
            Kind::Unsigned(bits, scale) => format!("Kind::Unsigned {{ bits: {bits}, scale: {scale} }}"),
            Kind::Signed(bits, scale) => format!("Kind::Signed {{ bits: {bits}, scale: {scale} }}"),
            Kind::Relative(bits, scale) => format!("Kind::Relative {{ bits: {bits}, scale: {scale} }}"),
            Kind::Logical(width) => format!("Kind::Logical {{ width: {width} }}"),
            Kind::ShiftLeft(width) => format!("Kind::ShiftLeft {{ width: {width} }}"),
        }
    }

    /// The function in the run-time module `field` that makes the bits of an immediate.
    fn convert(self) -> String {
        match self {
            Kind::Unsigned(bits, scale) => format!("unsigned::<{bits}, {scale}>"),
            Kind::Signed(bits, scale) | Kind::Relative(bits, scale) => format!("signed::<{bits}, {scale}>"),
            Kind::Logical(width) => format!("logical::<{width}>"),
            Kind::ShiftLeft(width) => format!("shift_left::<{width}>"),
            Kind::Gpr(..) | Kind::Vector(_) | Kind::Cond => unreachable!("registers and conditions are not converted"),
        }
    }
}

/// A run of bits in the word.
#[derive(Clone, Debug)]
enum Piece {
    Literal(u32),
    /// Bits `low` and up of the field `name`.
    Field {
        name: String,
        low: u32,
    },
}

#[derive(Debug)]
struct Operand {
    kind: Kind,
    access: &'static str,
    field: String,
}

#[derive(Debug)]
struct Row {
    raw: RawRow,
    name: String,
    template: String,
    operands: Vec<Operand>,
    /// Pieces with their width and their lowest bit in the word.
    pieces: Vec<(Piece, u32, u32)>,
}

impl Row {
    /// The bits that are fixed, and their values.
    fn pattern(&self) -> (u32, u32) {
        self.pieces.iter().fold((0, 0), |(mask, value), (piece, width, at)| match piece {
            Piece::Literal(bits) => (mask | ones(*width) << at, value | bits << at),
            Piece::Field { .. } => (mask, value),
        })
    }
}

fn ones(width: u32) -> u32 {
    u32::MAX.checked_shr(32 - width).unwrap_or(0)
}

fn kind(line: usize, text: &str) -> Result<Kind, TableError> {
    let known = match text {
        "x" => Kind::Gpr("X", "or_zero"),
        "w" => Kind::Gpr("W", "or_zero"),
        "xsp" => Kind::Gpr("Xsp", "or_sp"),
        "wsp" => Kind::Gpr("Wsp", "or_sp"),
        "b" => Kind::Vector("B"),
        "s" => Kind::Vector("S"),
        "d" => Kind::Vector("D"),
        "q" => Kind::Vector("Q"),
        "v8b" => Kind::Vector("V8b"),
        "cc" => Kind::Cond,
        "log64" => Kind::Logical(64),
        "log32" => Kind::Logical(32),
        "lsl64" => Kind::ShiftLeft(64),
        "lsl32" => Kind::ShiftLeft(32),
        "page21" => Kind::Relative(21, 4096),
        _ => {
            let digits = text.trim_start_matches(|c: char| c.is_ascii_alphabetic());
            let (bits, scale) = digits.split_once('x').unwrap_or((digits, "1"));
            let (Ok(bits @ 1..=26), Ok(scale)) = (bits.parse::<u32>(), scale.parse::<u32>()) else {
                return fail(line, format!("unknown operand kind `{text}`"));
            };
            if !scale.is_power_of_two() {
                return fail(line, format!("the scale of `{text}` is not a power of two"));
            }
            match &text[..text.len() - digits.len()] {
                "u" => Kind::Unsigned(bits, scale),
                "s" => Kind::Signed(bits, scale),
                "rel" => Kind::Relative(bits, scale),
                _ => return fail(line, format!("unknown operand kind `{text}`")),
            }
        }
    };
    Ok(known)
}

/// Splits `i[11:0]` into its name, highest and lowest bit.
fn slice(token: &str) -> Option<(&str, u32, u32)> {
    let (name, range) = token.strip_suffix(']')?.split_once('[')?;
    let (high, low) = range.split_once(':')?;
    let (high, low) = (high.parse().ok()?, low.parse().ok()?);
    (high >= low && high < 32).then_some((name, high, low))
}

fn row_of(raw: &RawRow) -> Result<Row, TableError> {
    let line = raw.line;
    let mut tokens = Vec::new();
    for token in raw.encoding.split_whitespace() {
        if token.bytes().all(|b| matches!(b, b'0' | b'1')) && token.len() <= 32 {
            let bits = u32::from_str_radix(token, 2).expect("only binary digits, 32 at most");
            tokens.push((Piece::Literal(bits), token.len() as u32));
        } else if token == "cc" {
            tokens.push((Piece::Field { name: token.to_owned(), low: 0 }, 4));
        } else if REGISTERS.contains(&token) {
            tokens.push((Piece::Field { name: token.to_owned(), low: 0 }, 5));
        } else if let Some((name, high, low)) = slice(token) {
            tokens.push((Piece::Field { name: name.to_owned(), low }, high - low + 1));
        } else {
            return fail(line, format!("`{token}` is not part of an encoding"));
        }
    }
    let total: u32 = tokens.iter().map(|(_, width)| width).sum();
    if total != 32 {
        return fail(line, format!("the encoding has {total} bits, an instruction has 32"));
    }
    let mut at = 32;
    let mut pieces = Vec::new();
    for (piece, width) in tokens {
        at -= width;
        pieces.push((piece, width, at));
    }

    let mut operands = Vec::new();
    let mut name = raw.template.clone();
    let mut template = raw.template.clone();
    for written in &raw.operands {
        let (what, access) = written.split_once(' ').unwrap_or((written, ""));
        let (kind_text, field) = what.split_once('.').unwrap_or((what, what));
        let kind = kind(line, kind_text)?;
        let is_register = matches!(kind, Kind::Gpr(..) | Kind::Vector(_));
        let access = match (is_register, access) {
            (true, "r") => "r",
            (true, "w") => "w",
            (true, "rw") => "rw",
            (true, _) => return fail(line, "a register operand needs its access: r, w or rw"),
            (false, "") => "",
            (false, _) => return fail(line, format!("this operand takes no access, `{access}` was given")),
        };
        let braces = format!("{{{written}}}");
        name = name.replacen(&braces, &format!(" {kind_text} "), 1);
        template = template.replacen(&braces, &format!("{{{}}}", format!("{kind_text} {access}").trim_end()), 1);
        operands.push(Operand { kind, access, field: field.to_owned() });
    }
    let name = raw.name.clone().unwrap_or(name);
    let name: Vec<&str> = name.split(|c: char| !c.is_ascii_alphanumeric()).filter(|p| !p.is_empty()).collect();
    let row = Row { raw: raw.clone(), name: name.join("_").to_ascii_lowercase(), template, operands, pieces };
    check(&row)?;
    Ok(row)
}

/// Every bit of every operand has exactly one place in the word, and every field has an operand.
fn check(row: &Row) -> Result<(), TableError> {
    let line = row.raw.line;
    let mut fields: BTreeMap<&str, u32> = BTreeMap::new();
    for (piece, width, _) in &row.pieces {
        if let Piece::Field { name, low } = piece {
            let bits = ones(*width) << low;
            let seen = fields.entry(name).or_default();
            if *seen & bits != 0 {
                return fail(line, format!("{}: the field `{name}` has a bit in two places", row.name));
            }
            *seen |= bits;
        }
    }
    for operand in &row.operands {
        let Some(bits) = fields.remove(operand.field.as_str()) else {
            return fail(line, format!("{}: no field `{}` is left in the encoding", row.name, operand.field));
        };
        let is_register_field = REGISTERS.contains(&operand.field.as_str());
        let want = match operand.kind {
            Kind::Gpr(..) | Kind::Vector(_) if is_register_field => ones(5),
            Kind::Cond if operand.field == "cc" => ones(4),
            _ => match operand.kind.bits() {
                Some(width) if !is_register_field => ones(width),
                _ => return fail(line, format!("{}: `{}` is the wrong field for its kind", row.name, operand.field)),
            },
        };
        if bits != want {
            let message = format!("{}: the bits of `{}` are {bits:#b}, not {want:#b}", row.name, operand.field);
            return fail(line, message);
        }
    }
    if let Some(name) = fields.keys().next() {
        return fail(line, format!("{}: the field `{name}` has no operand", row.name));
    }
    for register in row.raw.fixed_in.iter().chain(&row.raw.fixed_out) {
        fixed(line, register)?;
    }
    Ok(())
}

fn fixed(line: usize, register: &str) -> Result<String, TableError> {
    match register.strip_prefix('x').and_then(|n| n.parse::<u8>().ok()) {
        Some(n @ 0..=30) => Ok(format!("Gpr::x({n})")),
        _ if register == "sp" => Ok("Gpr::SP".to_owned()),
        _ => fail(line, format!("`{register}` is not x0 to x30 or sp")),
    }
}

/// Two rows may share words only if one of them is a special case of the other.
fn check_encodings(rows: &[Row]) -> Result<(), TableError> {
    let patterns: Vec<(u32, u32)> = rows.iter().map(Row::pattern).collect();
    for (i, (mask, value)) in patterns.iter().enumerate() {
        for (j, (other_mask, other_value)) in patterns[..i].iter().enumerate() {
            let common = mask & other_mask;
            let special = mask != other_mask && (common == *mask || common == *other_mask);
            if (value ^ other_value) & common == 0 && !special {
                let (row, other) = (&rows[i], &rows[j]);
                let message = format!("{} shares encodings with {} in line {}", row.name, other.name, other.raw.line);
                return fail(row.raw.line, message);
            }
        }
    }
    Ok(())
}

pub fn generate(text: &str) -> Result<String, TableError> {
    let raw = table::parse(text, FLAGS)?;
    let rows = raw.rows.iter().map(row_of).collect::<Result<Vec<_>, _>>()?;
    table::check_names(rows.iter().map(|r| (r.raw.line, r.name.as_str())))?;
    check_encodings(&rows)?;

    let mut out = String::new();
    table::write_rows_and_features(&mut out, &raw.features, rows.iter().map(|r| r.name.as_str()));
    write_info(&mut out, &rows)?;
    write_dispatch(&mut out, &rows);
    for row in &rows {
        write_function(&mut out, row);
    }
    Ok(out)
}

fn write_info(out: &mut String, rows: &[Row]) -> Result<(), TableError> {
    writeln!(out, "pub static ROWS: [RowInfo; {}] = [", rows.len()).unwrap();
    for row in rows {
        let line = row.raw.line;
        let registers = |list: &[String]| {
            list.iter().map(|r| fixed(line, r)).collect::<Result<Vec<_>, _>>().map(|names| names.join(", "))
        };
        writeln!(out, "    RowInfo {{ row: Row::{}, name: {:?}, template: {:?},", row.name, row.name, row.template)
            .unwrap();
        write!(out, "        encoding: {:?}, operands: &[", row.raw.encoding).unwrap();
        for o in &row.operands {
            let access = table::access_variant(o.access);
            write!(out, "OperandInfo {{ kind: {}, access: Access::{access} }}, ", o.kind.code()).unwrap();
        }
        writeln!(
            out,
            "],\n        flags_read: Flags({}), flags_written: Flags({}), fixed_in: &[{}], fixed_out: &[{}], feature: {}, line: {line} }},",
            table::flag_bits(&row.raw.flags_read, FLAGS),
            table::flag_bits(&row.raw.flags_written, FLAGS),
            registers(&row.raw.fixed_in)?,
            registers(&row.raw.fixed_out)?,
            table::feature_option(&row.raw),
        )
        .unwrap();
    }
    writeln!(out, "];\n").unwrap();
    Ok(())
}

fn write_dispatch(out: &mut String, rows: &[Row]) {
    writeln!(out, "/// Encodes any row from operands that are only known at run time.").unwrap();
    writeln!(out, "pub fn encode(c: &mut Code, row: Row, operands: &[Operand]) -> Result<(), Refused> {{").unwrap();
    writeln!(out, "    let o = Operands {{ row, operands }};\n    match row {{").unwrap();
    for row in rows {
        write!(out, "        Row::{0} => {{ o.count({1})?; {0}(c", row.name, row.operands.len()).unwrap();
        for (i, operand) in row.operands.iter().enumerate() {
            let get = match operand.kind {
                Kind::Gpr(..) => "gpr",
                Kind::Vector(_) => "vector",
                Kind::Cond => "cond",
                _ => "imm",
            };
            write!(out, ", o.{get}({i})?").unwrap();
        }
        writeln!(out, ") }}").unwrap();
    }
    writeln!(out, "    }}\n}}\n").unwrap();
}

fn write_function(out: &mut String, row: &Row) {
    let name = &row.name;
    writeln!(out, "/// `{}`, encoded as `{}`.\n#[inline]", row.template, row.raw.encoding).unwrap();
    write!(out, "pub fn {name}(c: &mut Code").unwrap();
    for (i, operand) in row.operands.iter().enumerate() {
        let ty = match operand.kind {
            Kind::Gpr(..) => "Gpr",
            Kind::Vector(_) => "Vector",
            Kind::Cond => "Cond",
            _ => "i64",
        };
        write!(out, ", a{i}: {ty}").unwrap();
    }
    writeln!(out, ") -> Result<(), Refused> {{").unwrap();
    if let Some(feature) = &row.raw.feature {
        writeln!(out, "    c.need(Row::{name}, Feature::{})?;", table::feature_variant(feature)).unwrap();
    }
    for (i, operand) in row.operands.iter().enumerate() {
        let refuse = format!(".map_err(|why| Refused::new(Row::{name}, {i}, why))?");
        match operand.kind {
            Kind::Gpr(_, method) => writeln!(out, "    let f{i} = a{i}.{method}(){refuse};"),
            Kind::Vector(_) => writeln!(out, "    let f{i} = u32::from(a{i}.number());"),
            Kind::Cond => writeln!(out, "    let f{i} = a{i} as u32;"),
            kind => writeln!(out, "    let f{i} = field::{}(a{i}){refuse};", kind.convert()),
        }
        .unwrap();
    }
    let (_, value) = row.pattern();
    let mut parts = Vec::new();
    if value != 0 {
        parts.push(format!("{value:#010x}_u32"));
    }
    for (piece, width, at) in &row.pieces {
        if let Piece::Field { name, low } = piece {
            let i = row.operands.iter().position(|o| o.field == *name).expect("checked");
            let operand = &row.operands[i];
            // The conversions give no bits above their field, so only a part of one needs a mask.
            let whole = operand.kind.bits().is_none_or(|bits| bits == *width);
            let mut bits = format!("f{i}");
            if *low != 0 {
                bits = format!("{bits} >> {low}");
            }
            if !whole {
                bits = format!("({bits} & {:#x})", ones(*width));
            }
            if *at != 0 {
                bits = format!("{bits} << {at}");
            }
            parts.push(bits);
        }
    }
    writeln!(out, "    let word: u32 = {};", parts.join(" | ")).unwrap();
    writeln!(out, "    c.append(&word.to_le_bytes());\n    Ok(())\n}}\n").unwrap();
}
