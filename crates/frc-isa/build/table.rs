//! Reads an instruction table (`tables/*.isa`) into rows. Shared by both targets.
//!
//! ```text
//! # A comment.
//! feature bmi2
//!
//! table width: s  p      imm
//!              32 -      i32
//!              64 REX.W  i32
//!
//! for width:
//!     add {rm<s> rw}, {r<s> r} | <p> 01 /r | w:oszapc
//! ```
//!
//! A row has three fields separated by `|`, and a fourth one if it needs attributes:
//!
//! 1. The instruction as the disassembler prints it. Operands stand in braces.
//! 2. Its encoding, in the notation of the vendor's manual.
//! 3. The flags it reads and writes, or `-`. A flag it leaves undefined counts as written.
//! 4. `+feature`, `in:` and `out:` for fixed registers, `name:` where the printed name does not serve, and `either` if the
//!    last two operands may change places.
//!
//! `for a, b:` repeats the indented rows below it for every pair of lines of the tables `a` and `b`. `<col>` stands for
//! the value in that column, and `-` in a column for nothing.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// A mistake in a table, with the line it is on.
#[derive(Debug, PartialEq, Eq)]
pub struct TableError {
    pub line: usize,
    pub message: String,
}

pub fn fail<T>(line: usize, message: impl Into<String>) -> Result<T, TableError> {
    Err(TableError { line, message: message.into() })
}

/// One row after all substitutions. The fields are still text, because each target has its own notation.
#[derive(Debug, Clone)]
pub struct RawRow {
    pub line: usize,
    /// The instruction as printed, with operands in braces.
    pub template: String,
    /// The operands in the order in which they are printed.
    pub operands: Vec<String>,
    pub encoding: String,
    pub flags_read: String,
    pub flags_written: String,
    pub feature: Option<String>,
    pub fixed_in: Vec<String>,
    pub fixed_out: Vec<String>,
    /// Whether the last two operands may change places.
    pub either: bool,
    pub name: Option<String>,
}

#[derive(Debug)]
pub struct RawTable {
    pub features: Vec<String>,
    pub rows: Vec<RawRow>,
}

/// `#` starts a comment if a space or the end of the line follows. `#{` is an AArch64 immediate.
fn without_comment(line: &str) -> &str {
    let mut hashes = line.match_indices('#').map(|(at, _)| at);
    let comment = hashes.find(|at| matches!(line.as_bytes().get(at + 1), None | Some(b' ')));
    &line[..comment.unwrap_or(line.len())]
}

struct Lines<'a> {
    columns: Vec<&'a str>,
    values: Vec<Vec<&'a str>>,
}

/// Parses `text`. `flags` lists the letters of the flags this target has.
pub fn parse(text: &str, flags: &str) -> Result<RawTable, TableError> {
    let mut features: Vec<String> = Vec::new();
    let mut tables: BTreeMap<&str, Lines> = BTreeMap::new();
    let mut open_table: Option<&str> = None;
    let mut open_for: Option<Vec<&str>> = None;
    let mut rows = Vec::new();

    for (index, full) in text.lines().enumerate() {
        let line = index + 1;
        let content = without_comment(full).trim_end();
        if content.trim().is_empty() {
            continue;
        }
        if content.starts_with([' ', '\t']) {
            if let Some(name) = open_table {
                let table = tables.get_mut(name).expect("an open table is in the map");
                let values: Vec<&str> = content.split_whitespace().collect();
                if values.len() != table.columns.len() {
                    return fail(
                        line,
                        format!("table {name} has {} columns, this line has {}", table.columns.len(), values.len()),
                    );
                }
                table.values.push(values);
            } else if let Some(used) = &open_for {
                expand(line, content.trim(), used, &tables, flags, &features, &mut rows)?;
            } else {
                return fail(line, "an indented line needs a `table` or a `for` above it");
            }
            continue;
        }
        open_table = None;
        open_for = None;
        if let Some(rest) = content.strip_prefix("feature ") {
            features.extend(rest.split_whitespace().map(str::to_owned));
        } else if let Some(rest) = content.strip_prefix("table ") {
            let Some((name, columns)) = rest.split_once(':') else {
                return fail(line, "`table name: columns` needs a colon");
            };
            let columns: Vec<&str> = columns.split_whitespace().collect();
            if columns.is_empty() {
                return fail(line, "a table needs at least one column");
            }
            if tables.insert(name.trim(), Lines { columns, values: Vec::new() }).is_some() {
                return fail(line, format!("table {} is defined twice", name.trim()));
            }
            open_table = Some(name.trim());
        } else if let Some(rest) = content.strip_prefix("for ") {
            let Some(names) = rest.strip_suffix(':') else {
                return fail(line, "`for tables:` needs a colon at its end");
            };
            let names: Vec<&str> = names.split(',').map(str::trim).collect();
            let mut columns = BTreeSet::new();
            for name in &names {
                let Some(table) = tables.get(name) else { return fail(line, format!("no table is called {name}")) };
                for column in &table.columns {
                    if !columns.insert(*column) {
                        return fail(line, format!("column {column} is in two of these tables"));
                    }
                }
            }
            open_for = Some(names);
        } else {
            rows.push(row(line, content, flags, &features)?);
        }
    }
    Ok(RawTable { features, rows })
}

fn expand(
    line: usize,
    text: &str,
    used: &[&str],
    tables: &BTreeMap<&str, Lines>,
    flags: &str,
    features: &[String],
    rows: &mut Vec<RawRow>,
) -> Result<(), TableError> {
    let Some((first, rest)) = used.split_first() else {
        if let Some((_, tail)) = text.split_once('<')
            && let Some((name, _)) = tail.split_once('>')
        {
            return fail(line, format!("no column is called {name}"));
        }
        rows.push(row(line, text, flags, features)?);
        return Ok(());
    };
    let table = &tables[first];
    for values in &table.values {
        let mut text = text.to_owned();
        for (column, value) in table.columns.iter().zip(values) {
            text = text.replace(&format!("<{column}>"), if *value == "-" { "" } else { value });
        }
        expand(line, &text, rest, tables, flags, features, rows)?;
    }
    Ok(())
}

fn row(line: usize, text: &str, flags: &str, features: &[String]) -> Result<RawRow, TableError> {
    let fields: Vec<&str> = text.split('|').map(str::trim).collect();
    let (template, encoding, effects, attributes) = match fields[..] {
        [template, encoding, effects] => (template, encoding, effects, ""),
        [template, encoding, effects, attributes] => (template, encoding, effects, attributes),
        _ => {
            return fail(
                line,
                format!(
                    "a row has 3 or 4 fields, this one has {}: instruction | encoding | flags | attributes",
                    fields.len()
                ),
            );
        }
    };
    for (field, what) in [(template, "instruction"), (encoding, "encoding"), (effects, "flags")] {
        if field.is_empty() {
            return fail(line, format!("the field `{what}` is empty"));
        }
    }

    let mut operands = Vec::new();
    let mut rest = template;
    while let Some((_, tail)) = rest.split_once('{') {
        let Some((operand, tail)) = tail.split_once('}') else { return fail(line, "a brace is not closed") };
        operands.push(operand.trim().to_owned());
        rest = tail;
    }

    let mut row = RawRow {
        line,
        template: template.to_owned(),
        operands,
        encoding: encoding.split_whitespace().collect::<Vec<_>>().join(" "),
        flags_read: String::new(),
        flags_written: String::new(),
        feature: None,
        fixed_in: Vec::new(),
        fixed_out: Vec::new(),
        either: false,
        name: None,
    };
    for word in effects.split_whitespace().filter(|w| *w != "-") {
        let (target, letters) = match word.split_once(':') {
            Some(("r", letters)) => (&mut row.flags_read, letters),
            Some(("w", letters)) => (&mut row.flags_written, letters),
            _ => return fail(line, format!("`{word}` is neither `r:` nor `w:` with flags")),
        };
        for letter in letters.chars().filter(|l| *l != '-') {
            if !flags.contains(letter) {
                return fail(line, format!("this target has no flag `{letter}`"));
            }
            target.push(letter);
        }
    }
    for word in attributes.split_whitespace().filter(|w| *w != "-") {
        let list = |s: &str| s.split(',').map(str::to_owned).collect::<Vec<_>>();
        if let Some(feature) = word.strip_prefix('+') {
            if !features.iter().any(|f| f == feature) {
                return fail(line, format!("feature {feature} is not declared"));
            }
            row.feature = Some(feature.to_owned());
        } else if word == "either" {
            row.either = true;
        } else {
            match word.split_once(':') {
                Some(("in", registers)) => row.fixed_in = list(registers),
                Some(("out", registers)) => row.fixed_out = list(registers),
                Some(("name", name)) => row.name = Some(name.to_owned()),
                _ => return fail(line, format!("unknown attribute `{word}`")),
            }
        }
    }
    Ok(row)
}

/// Refuses two rows with one name. Names become function names, so the later row would hide the earlier one.
pub fn check_names<'a>(rows: impl Iterator<Item = (usize, &'a str)>) -> Result<(), TableError> {
    let mut seen = BTreeMap::new();
    for (line, name) in rows {
        if let Some(earlier) = seen.insert(name, line) {
            return fail(line, format!("{name} is already defined by line {earlier}"));
        }
    }
    Ok(())
}

/// `bmi2` as `Bmi2`, `sse4.1` as `Sse41`.
pub fn feature_variant(feature: &str) -> String {
    feature.split(['-', '_', '.']).map(capitalized).collect()
}

pub fn capitalized(word: &str) -> String {
    let mut letters = word.chars();
    letters.next().map_or(String::new(), |first| first.to_ascii_uppercase().to_string() + letters.as_str())
}

pub fn feature_option(row: &RawRow) -> String {
    row.feature.as_deref().map_or("None".to_owned(), |f| format!("Some(Feature::{})", feature_variant(f)))
}

pub fn access_variant(access: &str) -> &'static str {
    match access {
        "r" => "Read",
        "w" => "Write",
        "rw" => "ReadWrite",
        _ => "None",
    }
}

/// Flags as a bit set, in the order in which the target lists them.
pub fn flag_bits(letters: &str, flags: &str) -> u8 {
    letters.chars().filter_map(|l| flags.find(l)).fold(0, |bits, at| bits | 1 << at)
}

/// The two enumerations that both targets have: CPU features and rows.
pub fn write_rows_and_features<'a>(out: &mut String, features: &[String], rows: impl Iterator<Item = &'a str>) {
    let variants: Vec<String> = features.iter().map(|f| feature_variant(f)).collect();
    writeln!(out, "/// A CPU feature that some rows need.").unwrap();
    writeln!(out, "#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub enum Feature {{ {} }}\n", variants.join(", "))
        .unwrap();
    writeln!(out, "impl Feature {{\n    pub const ALL: [Feature; {}] = [", variants.len()).unwrap();
    writeln!(
        out,
        "        {}\n    ];\n",
        variants.iter().map(|v| format!("Feature::{v}")).collect::<Vec<_>>().join(", ")
    )
    .unwrap();
    writeln!(out, "}}\n\nimpl crate::CpuFeature for Feature {{").unwrap();
    writeln!(out, "    fn position(self) -> u32 {{\n        self as u32\n    }}\n").unwrap();
    writeln!(out, "    fn name(self) -> &'static str {{\n        match self {{").unwrap();
    for (feature, variant) in features.iter().zip(&variants) {
        writeln!(out, "            Feature::{variant} => {feature:?},").unwrap();
    }
    writeln!(out, "        }}\n    }}\n}}\n").unwrap();
    writeln!(out, "/// One instruction with one choice of operand kinds.\n#[allow(non_camel_case_types)]").unwrap();
    writeln!(out, "#[derive(Clone, Copy, PartialEq, Eq, Debug)]\n#[repr(u16)]\npub enum Row {{").unwrap();
    for row in rows {
        writeln!(out, "    {row},").unwrap();
    }
    writeln!(out, "}}\n").unwrap();
}
