//! Turns `tables/x86_64.isa` into encoder functions.
//!
//! Encodings use the notation of the Intel manual: legacy prefixes, `REX.W`, opcode bytes, `+r` and `+cc`, `/r` or
//! `/digit`, and `ib iw id io cb cd` for what follows. `VEX.66.0F38.W1` stands for a VEX prefix with 128-bit length.

use crate::table::{self, RawRow, TableError, fail};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const FLAGS: &str = "oszapc";
const GPR: [&str; 16] =
    ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    R(u32),
    X,
    M(u32),
    /// An address that is computed and not accessed.
    Address,
    Imm(&'static str),
    Cond,
}

/// Where a register or an address goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Slot {
    Reg,
    Rm,
    Opcode,
    Vex,
    After,
}

#[derive(Clone, Debug)]
struct Operand {
    kind: Kind,
    access: &'static str,
    slot: Slot,
}

#[derive(Default, Debug, Clone)]
struct Encoding {
    lock: bool,
    legacy: u8,
    map: u8,
    w: bool,
    opcode: u8,
    /// Bytes that follow the opcode in every use of the row.
    tail: Vec<u8>,
    plus_register: bool,
    plus_condition: bool,
    modrm: bool,
    digit: Option<u8>,
    vex: bool,
    after: Vec<String>,
}

#[derive(Debug)]
struct Row {
    raw: RawRow,
    name: String,
    template: String,
    operands: Vec<Operand>,
    encoding: Encoding,
}

/// Immediate kinds and the bytes they take.
const IMMEDIATES: [(&str, &str); 10] = [
    ("i8", "ib"),
    ("u8", "ib"),
    ("u5", "ib"),
    ("u6", "ib"),
    ("i16", "iw"),
    ("i32", "id"),
    ("u32", "id"),
    ("i64", "io"),
    ("rel8", "cb"),
    ("rel32", "cd"),
];

/// Kinds of one written operand. `rm64` and `xm64` stand for a register or memory, and give two rows.
fn kinds(line: usize, text: &str) -> Result<Vec<(Kind, String)>, TableError> {
    let bits = |s: &str| s.parse::<u32>().ok().filter(|b| [8, 16, 32, 64, 128].contains(b));
    let one = |kind| Ok(vec![(kind, text.to_owned())]);
    match text {
        "cc" => return one(Kind::Cond),
        "x" => return one(Kind::X),
        "mem" => return one(Kind::Address),
        _ => {}
    }
    if let Some((name, _)) = IMMEDIATES.iter().find(|(name, _)| *name == text) {
        return one(Kind::Imm(name));
    }
    if let Some(b) = text.strip_prefix("rm").and_then(bits) {
        return Ok(vec![(Kind::R(b), format!("r{b}")), (Kind::M(b), format!("m{b}"))]);
    }
    if let Some(b) = text.strip_prefix("xm").and_then(bits) {
        return Ok(vec![(Kind::X, "x".to_owned()), (Kind::M(b), format!("m{b}"))]);
    }
    if let Some(b) = text.strip_prefix('r').and_then(bits) {
        return one(Kind::R(b));
    }
    if let Some(b) = text.strip_prefix('m').and_then(bits) {
        return one(Kind::M(b));
    }
    fail(line, format!("unknown operand kind `{text}`"))
}

fn encoding(line: usize, text: &str) -> Result<Encoding, TableError> {
    let mut e = Encoding::default();
    let mut opcodes: Vec<u8> = Vec::new();
    for token in text.split_whitespace() {
        let hex = |s: &str| u8::from_str_radix(s, 16).ok().filter(|_| s.len() == 2);
        match token {
            "LOCK" => e.lock = true,
            "REX.W" => e.w = true,
            "/r" => e.modrm = true,
            "ib" | "iw" | "id" | "io" | "cb" | "cd" => e.after.push(token.to_owned()),
            _ if token.starts_with("VEX.") => {
                e.vex = true;
                for part in token.split('.').skip(1) {
                    match part {
                        "66" => e.legacy = 0x66,
                        "F2" => e.legacy = 0xF2,
                        "F3" => e.legacy = 0xF3,
                        "0F" => e.map = 1,
                        "0F38" => e.map = 2,
                        "0F3A" => e.map = 3,
                        "W1" => e.w = true,
                        "NP" | "W0" => {}
                        _ => return fail(line, format!("`{part}` is not a part of a VEX prefix")),
                    }
                }
                if e.map == 0 {
                    return fail(line, "a VEX prefix needs 0F, 0F38 or 0F3A");
                }
            }
            _ if token.starts_with('/') => match token[1..].parse::<u8>() {
                Ok(digit @ 0..=7) => {
                    e.modrm = true;
                    e.digit = Some(digit);
                }
                _ => return fail(line, format!("`{token}` is not /r or /0 to /7")),
            },
            _ => {
                // An opcode byte, with what is added to it.
                let mut parts = token.split('+');
                let Some(mut byte) = parts.next().and_then(hex) else {
                    return fail(line, format!("`{token}` is not part of an encoding"));
                };
                for part in parts {
                    match part {
                        "r" => e.plus_register = true,
                        "cc" => e.plus_condition = true,
                        _ => match part.parse::<u8>().ok().and_then(|n| byte.checked_add(n)) {
                            Some(sum) => byte = sum,
                            None => return fail(line, format!("`{part}` cannot be added to an opcode")),
                        },
                    }
                }
                let prefix = opcodes.is_empty() && e.legacy == 0 && !e.vex && matches!(byte, 0x66 | 0xF2 | 0xF3);
                if prefix {
                    e.legacy = byte;
                } else {
                    opcodes.push(byte);
                }
            }
        }
    }
    let mut rest = &opcodes[..];
    if !e.vex && rest.len() > 1 && rest[0] == 0x0F {
        (e.map, rest) = match rest[1] {
            0x38 if rest.len() > 2 => (2, &rest[2..]),
            0x3A if rest.len() > 2 => (3, &rest[2..]),
            _ => (1, &rest[1..]),
        };
    }
    let Some((opcode, tail)) = rest.split_first() else { return fail(line, "the encoding has no opcode") };
    e.opcode = *opcode;
    e.tail = tail.to_vec();
    if e.plus_register && opcode & 7 != 0 {
        return fail(line, "+r needs an opcode whose low three bits are zero");
    }
    if e.plus_condition && opcode & 15 != 0 {
        return fail(line, "+cc needs an opcode whose low four bits are zero");
    }
    Ok(e)
}

fn access(line: usize, kind: Kind, text: &str) -> Result<&'static str, TableError> {
    match (kind, text) {
        (Kind::Imm(_) | Kind::Cond | Kind::Address, "") => Ok(""),
        (Kind::Imm(_) | Kind::Cond | Kind::Address, _) => {
            fail(line, format!("this operand takes no access, `{text}` was given"))
        }
        (_, "r") => Ok("r"),
        (_, "w") => Ok("w"),
        (_, "rw") => Ok("rw"),
        _ => fail(line, "a register or memory operand needs its access: r, w or rw"),
    }
}

fn rows_of(raw: &RawRow) -> Result<Vec<Row>, TableError> {
    let line = raw.line;
    let encoding = encoding(line, &raw.encoding)?;
    // Every combination of the forms that each written operand stands for.
    let mut forms: Vec<Vec<(Operand, String)>> = vec![Vec::new()];
    for written in &raw.operands {
        let (what, access_text) = written.split_once(' ').unwrap_or((written, ""));
        let (kind_text, slot_text) = what.split_once('.').unwrap_or((what, ""));
        let mut next = Vec::new();
        for (kind, label) in kinds(line, kind_text)? {
            let is_rm = kind_text.starts_with("rm") || kind_text.starts_with("xm") || kind_text.starts_with('m');
            let slot = match (slot_text, kind) {
                (_, Kind::Imm(_) | Kind::Cond) => Slot::After,
                ("v", _) => Slot::Vex,
                ("rm", _) => Slot::Rm,
                ("reg", _) => Slot::Reg,
                ("", _) if is_rm => Slot::Rm,
                ("", _) if encoding.plus_register => Slot::Opcode,
                ("", _) => Slot::Reg,
                _ => return fail(line, format!("unknown place `{slot_text}`")),
            };
            let operand = Operand { kind, access: access(line, kind, access_text)?, slot };
            for form in &forms {
                let mut form = form.clone();
                form.push((operand.clone(), label.clone()));
                next.push(form);
            }
        }
        forms = next;
    }

    let mut out = Vec::new();
    for form in forms {
        let mut template = raw.template.clone();
        let mut name = raw.template.clone();
        for ((operand, label), written) in form.iter().zip(&raw.operands) {
            let braces = format!("{{{written}}}");
            let spec = format!("{{{label} {}}}", operand.access).replace(" }", "}");
            template = template.replacen(&braces, &spec, 1);
            name = name.replacen(&braces, label, 1);
        }
        if let Some(given) = &raw.name {
            // A given name still has to tell the two forms of an rm operand apart.
            name = given.clone();
            for ((_, label), written) in form.iter().zip(&raw.operands) {
                let kind = written.split([' ', '.']).next().unwrap_or("");
                name = name.replacen(kind, label, 1);
            }
        }
        let name: Vec<&str> = name.split(|c: char| !c.is_ascii_alphanumeric()).filter(|p| !p.is_empty()).collect();
        let row = Row {
            raw: raw.clone(),
            name: name.join("_"),
            template,
            operands: form.into_iter().map(|(o, _)| o).collect(),
            encoding: encoding.clone(),
        };
        check(&row)?;
        out.push(row);
    }
    Ok(out)
}

/// The operands and the encoding have to fit together, or the generated function would drop or invent something.
fn check(row: &Row) -> Result<(), TableError> {
    let line = row.raw.line;
    let count = |slot| row.operands.iter().filter(|o| o.slot == slot).count();
    let e = &row.encoding;
    for (slot, want, what) in [
        (Slot::Reg, usize::from(e.modrm && e.digit.is_none()), "the reg field"),
        (Slot::Rm, usize::from(e.modrm), "the r/m field"),
        (Slot::Opcode, usize::from(e.plus_register), "the opcode"),
    ] {
        if count(slot) != want {
            let have = count(slot);
            return fail(line, format!("{}: {have} operands go to {what}, the encoding has {want}", row.name));
        }
    }
    if count(Slot::Vex) > usize::from(e.vex) {
        return fail(line, format!("{}: only a VEX encoding has a place `v`, and only one", row.name));
    }
    let after: Vec<&str> = row
        .operands
        .iter()
        .filter_map(|o| match o.kind {
            Kind::Imm(name) => IMMEDIATES.iter().find(|(n, _)| *n == name).map(|(_, code)| *code),
            _ => None,
        })
        .collect();
    if after != e.after {
        return fail(line, format!("{}: the operands end in {after:?}, the encoding in {:?}", row.name, e.after));
    }
    let conditions = row.operands.iter().filter(|o| o.kind == Kind::Cond).count();
    if conditions != usize::from(e.plus_condition) {
        return fail(line, format!("{}: a condition operand and +cc belong together", row.name));
    }
    for register in row.raw.fixed_in.iter().chain(&row.raw.fixed_out) {
        if !GPR.contains(&register.as_str()) {
            return fail(line, format!("`{register}` is not a 64-bit register name"));
        }
    }
    Ok(())
}

/// Two rows with equal bytes for equal operands are one instruction written twice, or a typing error.
fn check_encodings(rows: &[Row]) -> Result<(), TableError> {
    let mut seen: BTreeMap<_, &Row> = BTreeMap::new();
    for row in rows {
        let e = &row.encoding;
        let memory = row.operands.iter().any(|o| o.slot == Slot::Rm && matches!(o.kind, Kind::M(_) | Kind::Address));
        let span = match (e.plus_condition, e.plus_register) {
            (true, _) => 16,
            (_, true) => 8,
            _ => 1,
        };
        for add in 0..span {
            let key = (e.lock, e.legacy, e.vex, e.map, e.w, e.opcode + add, e.tail.clone(), e.modrm, e.digit, memory);
            if let Some(earlier) = seen.insert(key, row) {
                let message = format!("{} has the encoding of {} in line {}", row.name, earlier.name, earlier.raw.line);
                return fail(row.raw.line, message);
            }
        }
    }
    Ok(())
}

pub fn generate(text: &str) -> Result<String, TableError> {
    let raw = table::parse(text, FLAGS)?;
    let mut rows = Vec::new();
    for row in &raw.rows {
        rows.extend(rows_of(row)?);
    }
    table::check_names(rows.iter().map(|r| (r.raw.line, r.name.as_str())))?;
    check_encodings(&rows)?;

    let mut out = String::new();
    table::write_rows_and_features(&mut out, &raw.features, rows.iter().map(|r| r.name.as_str()));
    write_info(&mut out, &rows);
    write_dispatch(&mut out, &rows);
    for row in &rows {
        write_function(&mut out, row);
    }
    Ok(out)
}

fn kind_code(kind: Kind) -> String {
    match kind {
        Kind::R(bits) => format!("Kind::R{bits}"),
        Kind::X => "Kind::X".to_owned(),
        Kind::M(bits) => format!("Kind::M{bits}"),
        Kind::Address => "Kind::Address".to_owned(),
        Kind::Cond => "Kind::Cond".to_owned(),
        Kind::Imm(name) => format!("Kind::{}", table::capitalized(name)),
    }
}

fn write_info(out: &mut String, rows: &[Row]) {
    let registers = |list: &[String]| {
        list.iter().map(|r| format!("Gpr::{}", r.to_ascii_uppercase())).collect::<Vec<_>>().join(", ")
    };
    writeln!(out, "pub static ROWS: [RowInfo; {}] = [", rows.len()).unwrap();
    for row in rows {
        writeln!(out, "    RowInfo {{ row: Row::{}, name: {:?}, template: {:?},", row.name, row.name, row.template)
            .unwrap();
        write!(out, "        encoding: {:?}, operands: &[", row.raw.encoding).unwrap();
        for o in &row.operands {
            let access = table::access_variant(o.access);
            write!(out, "OperandInfo {{ kind: {}, access: Access::{access} }}, ", kind_code(o.kind)).unwrap();
        }
        writeln!(
            out,
            "],\n        flags_read: Flags({}), flags_written: Flags({}), fixed_in: &[{}], fixed_out: &[{}], either: {}, feature: {}, line: {} }},",
            table::flag_bits(&row.raw.flags_read, FLAGS),
            table::flag_bits(&row.raw.flags_written, FLAGS),
            registers(&row.raw.fixed_in),
            registers(&row.raw.fixed_out),
            row.raw.either,
            table::feature_option(&row.raw),
            row.raw.line,
        )
        .unwrap();
    }
    writeln!(out, "];\n").unwrap();
}

/// The type of an operand, and the function of `Operands` that takes it out.
fn argument(kind: Kind) -> (&'static str, &'static str) {
    match kind {
        Kind::R(_) => ("Gpr", "gpr"),
        Kind::X => ("Xmm", "xmm"),
        Kind::M(_) | Kind::Address => ("Mem", "mem"),
        Kind::Imm(_) => ("i64", "imm"),
        Kind::Cond => ("Cond", "cond"),
    }
}

/// A `match` with an arm for each row would need half a megabyte on the stack if nobody optimizes it. So the rows are in a
/// table, and only those with different types of operands get an arm.
fn write_dispatch(out: &mut String, rows: &[Row]) {
    let arguments = |row: &Row| row.operands.iter().map(|o| argument(o.kind)).collect::<Vec<_>>();
    let name = |arguments: &[(&str, &str)]| {
        let names = arguments.iter().map(|(ty, _)| ty.replace("i64", "Imm"));
        format!("Takes{}", names.collect::<String>())
    };
    let shapes: BTreeSet<_> = rows.iter().map(arguments).collect();
    writeln!(out, "/// The encoder of a row, by the types of its operands.\n#[derive(Clone, Copy)]\nenum Encoder {{")
        .unwrap();
    for shape in &shapes {
        let types: String = shape.iter().map(|(ty, _)| format!(", {ty}")).collect();
        writeln!(out, "    {}(fn(&mut Code{types}) -> Result<(), Refused>),", name(shape)).unwrap();
    }
    writeln!(out, "}}\n\nstatic ENCODERS: [Encoder; {}] = [", rows.len()).unwrap();
    for row in rows {
        writeln!(out, "    Encoder::{}({}),", name(&arguments(row)), row.name).unwrap();
    }
    writeln!(out, "];\n\n/// Encodes any row from operands that are only known at run time.").unwrap();
    writeln!(out, "pub fn encode(c: &mut Code, row: Row, operands: &[Operand]) -> Result<(), Refused> {{").unwrap();
    writeln!(out, "    let o = Operands {{ row, operands }};\n    match ENCODERS[row as usize] {{").unwrap();
    for shape in &shapes {
        write!(out, "        Encoder::{}(encode) => {{ o.count({})?; encode(c", name(shape), shape.len()).unwrap();
        for (i, (_, get)) in shape.iter().enumerate() {
            write!(out, ", o.{get}({i})?").unwrap();
        }
        writeln!(out, ") }}").unwrap();
    }
    writeln!(out, "    }}\n}}\n").unwrap();
}

fn write_function(out: &mut String, row: &Row) {
    let e = &row.encoding;
    let name = &row.name;
    let find = |slot| row.operands.iter().position(|o| o.slot == slot);
    let number = |slot| find(slot).map(|i| format!("a{i}.number()"));

    writeln!(out, "/// `{}`, encoded as `{}`.\n#[inline]", row.template, row.raw.encoding).unwrap();
    write!(out, "pub fn {name}(c: &mut Code").unwrap();
    for (i, operand) in row.operands.iter().enumerate() {
        write!(out, ", a{i}: {}", argument(operand.kind).0).unwrap();
    }
    writeln!(out, ") -> Result<(), Refused> {{").unwrap();
    writeln!(
        out,
        "    const OP: Op = Op {{ lock: {}, legacy: {:#04x}, map: {}, w: {}, vex: {}, opcode: {:#04x} }};",
        e.lock, e.legacy, e.map, e.w, e.vex, e.opcode
    )
    .unwrap();
    if let Some(feature) = &row.raw.feature {
        writeln!(out, "    c.need(Row::{name}, Feature::{})?;", table::feature_variant(feature)).unwrap();
    }
    // Limits are checked before anything is encoded, so a refusal leaves no bytes behind.
    let mut after = String::new();
    for (i, operand) in row.operands.iter().enumerate() {
        if let Kind::Imm(kind) = operand.kind {
            writeln!(out, "    let i{i} = fit::{kind}(a{i}).map_err(|why| Refused::new(Row::{name}, {i}, why))?;")
                .unwrap();
            writeln!(after, "    e.put(&i{i}.to_le_bytes());").unwrap();
        }
    }
    // The names spl, bpl, sil and dil need a REX prefix. Without one, the numbers 4 to 7 mean ah, ch, dh and bh.
    let bytes: Vec<String> = row
        .operands
        .iter()
        .enumerate()
        .filter(|(_, o)| o.kind == Kind::R(8))
        .map(|(i, _)| format!("a{i}.needs_rex_as_byte()"))
        .collect();
    let rex = if bytes.is_empty() { "false".to_owned() } else { bytes.join(" | ") };
    let condition = row.operands.iter().position(|o| o.kind == Kind::Cond);
    let op = condition.map_or("&OP".to_owned(), |i| format!("&OP.with_condition(a{i})"));
    let reg = e.digit.map(|d| d.to_string()).or_else(|| number(Slot::Reg)).unwrap_or("0".to_owned());
    let vex = number(Slot::Vex).unwrap_or("0".to_owned());
    let mutable = if after.is_empty() && e.tail.is_empty() { "" } else { "mut " };
    if e.modrm {
        let i = find(Slot::Rm).expect("checked");
        if matches!(row.operands[i].kind, Kind::M(_) | Kind::Address) {
            writeln!(out, "    let {mutable}e = Encoded::memory({op}, {reg}, {vex}, a{i}, {rex})").unwrap();
            writeln!(out, "        .map_err(|why| Refused::new(Row::{name}, {i}, why))?;").unwrap();
        } else {
            writeln!(out, "    let {mutable}e = Encoded::register({op}, {reg}, {vex}, a{i}.number(), {rex});").unwrap();
        }
    } else if let Some(register) = number(Slot::Opcode) {
        writeln!(out, "    let {mutable}e = Encoded::in_opcode({op}, {register}, {rex});").unwrap();
    } else {
        writeln!(out, "    let {mutable}e = Encoded::plain({op});").unwrap();
    }
    if !e.tail.is_empty() {
        writeln!(out, "    e.put(&{:?});", e.tail).unwrap();
    }
    out.push_str(&after);
    writeln!(out, "    e.append_to(c);\n    Ok(())\n}}\n").unwrap();
}
