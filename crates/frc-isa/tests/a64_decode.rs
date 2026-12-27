//! Every AArch64 row, decoded by llvm-objdump: all registers in all register fields, every immediate at its limits, and
//! every logical immediate there is.

mod support;

use frc_isa::a64::{Code, Cond, Feature, Gpr, Kind, Operand, ROWS, Row, RowInfo, Vector, encode, is_logical_immediate};
use frc_isa::{CpuFeature, Why};
use std::collections::BTreeSet;
use support::{Case, Random, compare, decode, report};

const SEED: u64 = 0x5eed_a640;

/// A register by its number, 31 included. What 31 means depends on the kind.
fn gpr(kind: Kind, number: u8) -> Operand {
    let stack = matches!(kind, Kind::Xsp | Kind::Wsp);
    Operand::Gpr(match number {
        31 if stack => Gpr::SP,
        31 => Gpr::ZR,
        n => Gpr::x(n),
    })
}

/// Every value that a logical immediate of this width can have: a run of ones in an element, rotated and repeated.
fn logical_immediates(width: u32) -> BTreeSet<u64> {
    let mut all = BTreeSet::new();
    let mut size = 2;
    while size <= width {
        for ones in 1..size {
            for rotation in 0..size {
                let bit = |i: u32| ((i % size + rotation) % size < ones) as u64;
                all.insert((0..width).fold(0, |value, i| value | bit(i) << i));
            }
        }
        size *= 2;
    }
    all
}

/// The limits of an immediate that is a plain number, and the step between two values.
fn limits(kind: Kind) -> Option<(i64, i64, i64)> {
    match kind {
        Kind::Unsigned { bits, scale } => Some((0, ((1 << bits) - 1) * i64::from(scale), scale.into())),
        Kind::Signed { bits, scale } | Kind::Relative { bits, scale } => {
            let half = (1_i64 << (bits - 1)) * i64::from(scale);
            Some((-half, half - i64::from(scale), scale.into()))
        }
        Kind::ShiftLeft { width } => Some((0, i64::from(width) - 1, 1)),
        _ => None,
    }
}

/// All values that an operand is tried with. The first one is used while another operand varies.
fn values(kind: Kind, position: usize) -> Vec<Operand> {
    let numbers = (0..32).map(|i| ((i + 7 * position + 1) % 32) as u8);
    match kind {
        Kind::X | Kind::W | Kind::Xsp | Kind::Wsp => numbers.map(|n| gpr(kind, n)).collect(),
        Kind::B | Kind::S | Kind::D | Kind::Q | Kind::V8b => {
            numbers.map(|n| Operand::Vector(Vector::new(n).expect("0 to 31"))).collect()
        }
        Kind::Cond => Cond::ALL.map(Operand::Cond).to_vec(),
        Kind::Logical { width } => [0xff, 0x7ffe, 0x5555_5555, 1 << (width - 1), 0x8000_0001]
            .into_iter()
            .filter(|v| is_logical_immediate(*v, width))
            .map(|v| Operand::Imm(v as i64))
            .collect(),
        _ => {
            let (min, max, step) = limits(kind).expect("the other kinds are numbers");
            let mut all: Vec<i64> = [step, 5 * step, -step, 0, min, max].into();
            all.retain(|v| (min..=max).contains(v));
            all.into_iter().map(Operand::Imm).collect()
        }
    }
}

fn number(value: i64) -> String {
    format!("{value}")
}

fn text(kind: Kind, operand: Operand, address: usize) -> String {
    match (kind, operand) {
        (_, Operand::Gpr(r)) => {
            let letter = if matches!(kind, Kind::W | Kind::Wsp) { "w" } else { "x" };
            match (kind, r) {
                (Kind::Xsp, Gpr::SP) => "sp".to_owned(),
                (Kind::Wsp, Gpr::SP) => "wsp".to_owned(),
                (_, Gpr::ZR) => format!("{letter}zr"),
                _ => {
                    let n = (0..31).find(|n| Gpr::x(*n) == r).expect("x0 to x30");
                    format!("{letter}{n}")
                }
            }
        }
        (Kind::V8b, Operand::Vector(v)) => format!("v{}.8b", v.number()),
        (_, Operand::Vector(v)) => {
            let letter = match kind {
                Kind::B => "b",
                Kind::S => "s",
                Kind::D => "d",
                _ => "q",
            };
            format!("{letter}{}", v.number())
        }
        // The decoder prints where a branch or an address computation leads.
        (Kind::Relative { scale, .. }, Operand::Imm(i)) => {
            let from = if scale == 4096 { address & !4095 } else { address };
            format!("{:#x}", from as i64 + i)
        }
        (_, Operand::Imm(i)) => number(i),
        (_, Operand::Cond(c)) => {
            let names = ["eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al"];
            names[c as usize].to_owned()
        }
    }
}

/// Writes every number after a `#` in decimal. The decoder prints some of them in base 16 and some in base 10.
fn canonical(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, tail)) = rest.split_once('#') {
        out.push_str(before);
        out.push('#');
        let end = tail.find([',', ']', ' ']).unwrap_or(tail.len());
        let (digits, after) = tail.split_at(end);
        let (sign, magnitude) = digits.strip_prefix('-').map_or((1, digits), |m| (-1, m));
        let value = match magnitude.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16).ok(),
            None => magnitude.parse().ok(),
        };
        match value {
            Some(value) => out.push_str(&number((value as i64).wrapping_mul(sign))),
            None => out.push_str(digits),
        }
        rest = after;
    }
    out + rest
}

/// Whether the decoder prints a constant of this value as the result of `movz` with this shift.
fn is_movz(value: u64, shift: u32) -> bool {
    !(value == 0 && shift != 0) && value & !(0xffff << shift) == 0
}

/// The decoder prints a constant that `movz` or `movn` could make as `mov` with its value, except where another
/// instruction is the preferred one. The rules are those of LLVM's AArch64InstPrinter.
fn as_mov(row: &str, operands: &[Operand]) -> Option<String> {
    let width: u32 = if row.contains("_x") { 64 } else { 32 };
    let mask = u64::MAX >> (64 - width);
    let any_movz = |v: u64| (0..width).step_by(16).any(|shift| is_movz(v, shift));
    let imm = |i: usize| if let Operand::Imm(v) = operands[i] { v as u64 } else { panic!("{row}: no immediate") };
    let value = match row {
        "movz_x_u16_lsl_u2x16" | "movz_w_u16_lsl_u1x16" => {
            let value = imm(1) << imm(2);
            is_movz(value, imm(2) as u32).then_some(value)?
        }
        "movn_x_u16_lsl_u2x16" | "movn_w_u16_lsl_u1x16" => {
            let value = !(imm(1) << imm(2)) & mask;
            (!any_movz(value) && is_movz(!value & mask, imm(2) as u32)).then_some(value)?
        }
        "orr_xsp_x_log64" | "orr_wsp_w_log32" if operands[1] == Operand::Gpr(Gpr::ZR) => {
            let value = imm(2);
            (!any_movz(value) && !any_movz(!value & mask)).then_some(value)?
        }
        _ => return None,
    };
    let kind = ROWS.iter().find(|r| r.name == row).expect("a row").operands[0].kind;
    let signed = if width == 32 { value as u32 as i32 as i64 } else { value as i64 };
    Some(format!("mov {}, #{}", text(kind, operands[0], 0), number(signed)))
}

/// Encodes one instruction and writes down what the decoder has to answer. `address` is where the bytes will be.
fn case(row: Row, operands: &[Operand], address: usize) -> Case {
    let info = row.info();
    let mut code = Code::new(&Feature::ALL);
    encode(&mut code, row, operands).unwrap_or_else(|e| panic!("{e:?} for {operands:?}"));
    let mut expected = String::new();
    let mut rest = info.template;
    for (operand, about) in operands.iter().zip(info.operands) {
        let (before, tail) = rest.split_once('{').expect("the template has a brace for each operand");
        expected.push_str(before);
        expected.push_str(&text(about.kind, *operand, address));
        rest = tail.split_once('}').expect("braces are closed").1;
    }
    expected.push_str(rest);
    if let Some(mov) = as_mov(info.name, operands) {
        expected = mov;
    } else if info.name.starts_with("mov") || info.name.ends_with("_lsl_u6") || info.name.ends_with("_lsl_u5") {
        expected = expected.trim_end_matches(", lsl #0").to_owned();
    } else if info.name.ends_with("_uxtx") && operands[..2].contains(&Operand::Gpr(Gpr::SP)) {
        expected = expected.trim_end_matches(", uxtx").to_owned();
    } else if let (Some(tail), Operand::Imm(0..32)) = (expected.strip_prefix("tb"), operands.get(1).unwrap_or(&NONE)) {
        // The low 32 bits are tested in the 32-bit register.
        expected = format!("tb{}", tail.replacen(" x", " w", 1));
    }
    if let ("lsl_x_x_lsl64" | "lsl_w_w_lsl32", Operand::Imm(0)) = (info.name, operands.get(2).unwrap_or(&NONE)) {
        // A shift by nothing is the same instruction in both directions.
        expected = expected.replacen("lsl", "lsr", 1);
    }
    let expected = canonical(&expected);
    Case { bytes: code.into_bytes(), expected, what: format!("{} (table line {}) {operands:?}", info.name, info.line) }
}

const NONE: Operand = Operand::Cond(Cond::AL);

/// Most rows are named after the instruction itself and not after an alias. But without aliases, the decoder prints an
/// index register as shifted whether it is or not, so those rows would not be checked.
fn uses_alias(info: &RowInfo) -> bool {
    info.name == "nop" || info.template.contains("[{xsp r}, {x r}")
}

fn check(name: &str, aliases: bool, cases: Vec<Case>) -> Vec<support::Mismatch> {
    let options = ["--mattr=+lse", "-M", "no-aliases"];
    let decoded = decode(name, "elf64-littleaarch64", &options[..if aliases { 1 } else { 3 }], "//", &cases);
    compare(cases, decoded.iter().map(|d| canonical(d)).collect())
}

#[test]
fn every_row_decodes_to_itself() {
    let mut random = Random(SEED);
    let (mut plain, mut aliased): (Vec<Case>, Vec<Case>) = Default::default();
    for info in &ROWS {
        let cases = if uses_alias(info) { &mut aliased } else { &mut plain };
        let before = cases.len();
        let choices: Vec<Vec<Operand>> = info.operands.iter().enumerate().map(|(i, o)| values(o.kind, i)).collect();
        let first: Vec<Operand> = choices.iter().map(|c| c[0]).collect();
        let mut push = |operands: &[Operand]| {
            let address = cases.len() * 4;
            cases.push(case(info.row, operands, address));
        };
        push(&first);
        for (i, choice) in choices.iter().enumerate() {
            for value in &choice[1..] {
                let mut operands = first.clone();
                operands[i] = *value;
                push(&operands);
            }
        }
        if choices.len() > 1 {
            for _ in 0..32 {
                let operands: Vec<Operand> = choices.iter().map(|c| c[random.below(c.len())]).collect();
                push(&operands);
            }
        }
        assert!(cases.len() > before, "{} has no decode test", info.name);
    }
    println!("seed {SEED:#x}, {} rows, {} + {} instructions", ROWS.len(), plain.len(), aliased.len());
    let mut mismatches = check("a64_all", false, plain);
    mismatches.extend(check("a64_aliases", true, aliased));
    assert!(mismatches.is_empty(), "{}", report(&mismatches));
}

#[test]
fn every_logical_immediate_decodes_to_itself() {
    let mut cases: Vec<Case> = Vec::new();
    // The numbers of valid immediates follow from the encoding: the sum of size * (size - 1) over the element sizes.
    for (row, width, count) in [(Row::and_xsp_x_log64, 64, 5334), (Row::eor_wsp_w_log32, 32, 1302)] {
        let all = logical_immediates(width);
        assert_eq!(all.len(), count);
        for value in &all {
            let operands = [Operand::Gpr(Gpr::x(3)), Operand::Gpr(Gpr::x(4)), Operand::Imm(*value as i64)];
            cases.push(case(row, &operands, 0));
        }
        // Nothing else is accepted: neighbours of valid values, single-bit changes of them, and random values.
        let mut random = Random(SEED);
        let mask = u64::MAX >> (64 - width);
        let near = all.iter().flat_map(|v| [v.wrapping_add(1), v.wrapping_sub(1), v ^ 1 << (v % u64::from(width))]);
        let far = (0..10_000).map(|_| random.next());
        for value in near.chain(far).map(|v| v & mask).chain([0, mask]) {
            assert_eq!(is_logical_immediate(value, width), all.contains(&value), "{value:#x} with {width} bits");
        }
    }
    assert!(!is_logical_immediate(0xff_0000_0000, 32), "bits above the width were ignored");
    let mismatches = check("a64_logical", false, cases);
    assert!(mismatches.is_empty(), "{}", report(&mismatches));
}

#[test]
fn seeded_defects_are_reported() {
    let x = |n| Operand::Gpr(Gpr::x(n));
    let mut opcode = case(Row::add_x_x_x, &[x(0), x(1), x(2)], 0);
    opcode.bytes[3] ^= 0x40;
    let mut swapped = case(Row::sub_x_x_x, &[x(0), x(1), x(2)], 0);
    swapped.bytes = case(Row::sub_x_x_x, &[x(0), x(2), x(1)], 0).bytes;
    let mut width = case(Row::ldr_x_xsp_u12x8, &[x(0), x(1), Operand::Imm(8)], 0);
    width.bytes[3] ^= 0x40;
    let mut shift = case(Row::ldr_x_xsp_x_lsl_3, &[x(0), x(1), x(2)], 0);
    shift.bytes[1] ^= 0x10;
    for (name, aliases, defect, decoded) in [
        ("a64_wrong_opcode_bit", false, opcode, "sub x0, x1, x2"),
        ("a64_swapped_operands", false, swapped, "sub x0, x2, x1"),
        ("a64_wrong_size_bit", false, width, "ldr w0, [x1, #4]"),
        ("a64_lost_shift", true, shift, "ldr x0, [x1, x2]"),
    ] {
        let found = check(name, aliases, vec![defect]);
        assert_eq!(found.len(), 1, "{name} was not noticed");
        assert_eq!(found[0].decoded, decoded, "{name}");
        println!("{name}: {}", report(&found));
    }
}

/// Replaces one operand of an otherwise valid instruction and returns why that was refused.
fn refusal(row: Row, position: usize, operand: Operand) -> Why {
    let info = row.info();
    let mut operands: Vec<Operand> = info.operands.iter().enumerate().map(|(i, o)| values(o.kind, i)[0]).collect();
    operands[position] = operand;
    let mut code = Code::new(&Feature::ALL);
    let refused = encode(&mut code, row, &operands).expect_err(info.name);
    assert_eq!((refused.row, refused.operand), (row, Some(position as u8)));
    assert!(code.bytes().is_empty(), "{} left bytes behind", info.name);
    refused.why
}

#[test]
fn values_past_a_limit_are_refused() {
    let mut tried = 0;
    for info in &ROWS {
        for (i, operand) in info.operands.iter().enumerate() {
            let Some((min, max, step)) = limits(operand.kind) else { continue };
            for value in [min - step, max + step] {
                let why = refusal(info.row, i, Operand::Imm(value));
                assert_eq!(why, Why::OutOfRange { value, min, max }, "{}", info.name);
                tried += 1;
            }
            if step > 1 {
                let why = refusal(info.row, i, Operand::Imm(1));
                assert_eq!(why, Why::NotAMultiple { value: 1, multiple: step }, "{}", info.name);
            }
        }
    }
    assert!(tried > 100, "only {tried} limits were tried");
}

#[test]
fn stack_pointer_and_zero_register_are_told_apart() {
    let mut tried = 0;
    for info in &ROWS {
        for (i, operand) in info.operands.iter().enumerate() {
            let (wrong, why) = match operand.kind {
                Kind::X | Kind::W => (Gpr::SP, Why::StackPointer),
                Kind::Xsp | Kind::Wsp => (Gpr::ZR, Why::ZeroRegister),
                _ => continue,
            };
            assert_eq!(refusal(info.row, i, Operand::Gpr(wrong)), why, "{}", info.name);
            tried += 1;
        }
    }
    assert!(tried > 500, "only {tried} register operands were tried");
}

#[test]
fn a_row_needs_its_feature() {
    let mut tried = 0;
    for info in &ROWS {
        let operands: Vec<Operand> = info.operands.iter().enumerate().map(|(i, o)| values(o.kind, i)[0]).collect();
        let result = encode(&mut Code::new(&[]), info.row, &operands);
        match info.feature {
            None => assert_eq!(result, Ok(())),
            Some(feature) => {
                assert_eq!(result.expect_err(info.name).why, Why::FeatureOff(feature.name()));
                tried += 1;
            }
        }
    }
    assert!(tried > 100, "only {tried} rows need a feature");
}
