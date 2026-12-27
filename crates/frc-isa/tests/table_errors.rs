//! A mistake in a table stops the build with the line it is on. These tests feed the build step broken tables.

#[path = "../build/a64.rs"]
mod a64;
#[path = "../build/table.rs"]
mod table;
#[path = "../build/x64.rs"]
mod x64;

use std::fs;
use table::TableError;

fn refused(result: Result<String, TableError>, line: usize, part: &str) {
    let error = result.expect_err("the broken table was accepted");
    assert_eq!(error.line, line, "{error:?}");
    assert!(error.message.contains(part), "{error:?} does not say `{part}`");
}

#[test]
fn a_bad_row_is_refused_with_its_line() {
    for (table, line, part) in [
        ("nop | 90", 1, "a row has 3 or 4 fields, this one has 2"),
        ("nop | | -", 1, "the field `encoding` is empty"),
        ("\n# comment\nnop | 90 | w:q", 3, "no flag `q`"),
        ("nop | 90 | -\nnop | F3 90 | -", 2, "nop is already defined by line 1"),
        ("a | 90 | -\nb | 90 | -", 2, "b has the encoding of a in line 1"),
        ("push {r64 r} | 50+r | -\npop {r64 w} | 50+r | -", 2, "pop_r64 has the encoding of push_r64 in line 1"),
        ("push {r64 r} | 53+r | -", 1, "low three bits are zero"),
        ("push {r64 r} | FF /9 | -", 1, "not /r or /0 to /7"),
        ("push {r64} | 50+r | -", 1, "needs its access"),
        ("push {r65 r} | 50+r | -", 1, "unknown operand kind `r65`"),
        ("push {r64 r | 50+r | -", 1, "a brace is not closed"),
        ("add {rm64 rw}, {r64 r} | REX.W 01 | -", 1, "operands go to"),
        ("add {rm64 rw}, {i32} | REX.W 81 /0 ib | -", 1, "the operands end in"),
        ("j{cc} {rel32} | 0F 80 cd | -", 1, "+cc belong together"),
        ("shlx {r64 w}, {rm64 r} | VEX.F2.0F39.W1 F7 /r | -", 1, "not a part of a VEX prefix"),
        ("nop | 90 | - | +avx", 1, "feature avx is not declared"),
        ("nop | 90 | - | out:r16", 1, "not a 64-bit register name"),
        ("for t:\n    nop | 90 | -", 1, "no table is called t"),
        ("table t: a b\n    1", 2, "table t has 2 columns, this line has 1"),
        ("table t: a\n    1\nfor t:\n    nop<b> | 90 | -", 4, "no column is called b"),
        ("    nop | 90 | -", 1, "needs a `table` or a `for` above it"),
    ] {
        refused(x64::generate(table), line, part);
    }
}

#[test]
fn a_bad_a64_row_is_refused_with_its_line() {
    for (table, line, part) in [
        ("nop | 0101 | -", 1, "the encoding has 4 bits, an instruction has 32"),
        ("br {x.n r} | 1101011 0000 11111 000000 m 00000 | -", 1, "no field `n` is left"),
        ("br {x.n r} | 1101011 0000 11111 n n 0 00000 | -", 1, "a bit in two places"),
        ("br | 1101011 0000 11111 000000 n 00000 | -", 1, "the field `n` has no operand"),
        ("b {rel26x4.i} | 0001010 i[24:0] | -", 1, "the bits of `i` are"),
        ("b {rel26x3.i} | 000101 i[25:0] | -", 1, "not a power of two"),
        ("b {rel26x4.n} | 000101 000000000000000000000 n | -", 1, "is the wrong field for its kind"),
        (
            "a | 11010100001 000000000000000000000 | -\nb {u16.i} | 11010100001 i[15:0] 00000 | -\nc {u16.i} | 11010100 001 i[15:0] 00000 | -",
            3,
            "c_u16 shares encodings with b_u16 in line 2",
        ),
        ("ret | 1101011 0010 11111 000000 11110 00000 | - | in:x31", 1, "not x0 to x30 or sp"),
        ("nop | 1101010100 0 00 011 0010 0000 000 11112 | -", 1, "`11112` is not part of an encoding"),
    ] {
        refused(a64::generate(table), line, part);
    }
}

/// One wrong digit in the real tables is found by the build or changes the generated code, never ignored.
#[test]
fn the_real_tables_are_accepted() {
    for (name, generate) in [
        ("x86_64", x64::generate as fn(&str) -> Result<String, TableError>),
        ("aarch64", a64::generate as fn(&str) -> Result<String, TableError>),
    ] {
        let text = fs::read_to_string(format!("tables/{name}.isa")).expect("tests run in the crate's folder");
        let code = generate(&text).expect("the build used this table");
        assert!(code.contains("pub enum Row"));
        // The first row again, at the end of the file.
        let row = text.lines().find(|l| l.starts_with("mfence") || l.starts_with("dmb ish ")).expect("a plain row");
        let last = text.lines().count() + 1;
        refused(generate(&format!("{text}{row}\n")), last, "is already defined by line");
    }
}
