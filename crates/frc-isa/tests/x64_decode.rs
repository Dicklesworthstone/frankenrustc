//! Every x86-64 row, decoded by llvm-objdump: all registers in all register fields, all address forms, and every
//! immediate at its limits.

mod support;

use frc_isa::x64::{Code, Cond, Feature, Gpr, Kind, Mem, Operand, ROWS, Row, Scale, Segment, Xmm, encode};
use frc_isa::{CpuFeature, Why};
use support::{Case, Random, compare, decode, report};

const SEED: u64 = 0x5eed_15a0;

/// An address and how the decoder prints it.
#[derive(Clone)]
struct Address {
    mem: Mem,
    text: String,
}

fn number(value: i64) -> String {
    if value < 0 { format!("-{:#x}", value.unsigned_abs()) } else { format!("{value:#x}") }
}

fn displaced(terms: &str, displacement: i32) -> String {
    let magnitude = displacement.unsigned_abs();
    match displacement {
        0 => format!("[{terms}]"),
        1.. => format!("[{terms} + {magnitude:#x}]"),
        _ => format!("[{terms} - {magnitude:#x}]"),
    }
}

fn register(r: Gpr, bits: u32) -> String {
    let n = usize::from(r.number());
    let legacy = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
    let byte = ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"];
    match (n, bits) {
        (0..8, 8) => byte[n].to_owned(),
        (0..8, 16) => legacy[n].to_owned(),
        (0..8, 32) => format!("e{}", legacy[n]),
        (0..8, _) => format!("r{}", legacy[n]),
        (_, 8) => format!("r{n}b"),
        (_, 16) => format!("r{n}w"),
        (_, 32) => format!("r{n}d"),
        _ => format!("r{n}"),
    }
}

const SCALES: [(Scale, u8); 4] = [(Scale::One, 1), (Scale::Two, 2), (Scale::Four, 4), (Scale::Eight, 8)];
const DISPLACEMENTS: [i32; 9] = [0, 1, -1, 127, 128, -128, -129, i32::MAX, i32::MIN];

fn with_base(base: Gpr, displacement: i32) -> Address {
    Address { mem: Mem::base(base, displacement), text: displaced(&register(base, 64), displacement) }
}

fn with_index(base: Gpr, index: Gpr, (scale, factor): (Scale, u8), displacement: i32) -> Address {
    let factor = if factor == 1 { String::new() } else { format!("{factor}*") };
    let terms = format!("{} + {factor}{}", register(base, 64), register(index, 64));
    Address { mem: Mem::indexed(base, index, scale, displacement), text: displaced(&terms, displacement) }
}

fn addresses() -> Vec<Address> {
    let mut all = Vec::new();
    for base in Gpr::ALL {
        all.extend(DISPLACEMENTS.map(|d| with_base(base, d)));
        // Bases that need another form without a displacement or without an index, against every index.
        for index in Gpr::ALL.into_iter().filter(|i| *i != Gpr::RSP) {
            let scale = SCALES[usize::from(base.number() ^ index.number()) % 4];
            all.push(with_index(base, index, scale, 0));
        }
    }
    for scale in SCALES {
        all.push(with_index(Gpr::RBP, Gpr::R12, scale, -128));
        all.push(with_index(Gpr::R12, Gpr::RBP, scale, 128));
        if scale.1 != 1 {
            let terms = format!("{}*r13", scale.1);
            all.push(Address { mem: Mem::scaled(Gpr::R13, scale.0, 16), text: displaced(&terms, 16) });
        }
    }
    for d in [0, 64, i32::MAX] {
        all.push(Address { mem: Mem::absolute(d), text: format!("[{d:#x}]") });
        all.push(Address { mem: Mem::absolute(d).in_segment(Segment::Fs), text: format!("fs:[{d:#x}]") });
        all.push(Address { mem: Mem::rip(d), text: displaced("rip", d) });
    }
    let gs = with_base(Gpr::R9, -8);
    all.push(Address { mem: gs.mem.in_segment(Segment::Gs), text: format!("gs:{}", gs.text) });
    all
}

/// The limits of an immediate kind, and the width in which the decoder prints it.
fn limits(kind: Kind) -> Option<(i64, i64)> {
    Some(match kind {
        Kind::I8 | Kind::Rel8 => (i8::MIN.into(), i8::MAX.into()),
        Kind::U8 => (0, u8::MAX.into()),
        Kind::U5 => (0, 31),
        Kind::U6 => (0, 63),
        Kind::I16 => (i16::MIN.into(), i16::MAX.into()),
        Kind::I32 | Kind::Rel32 => (i32::MIN.into(), i32::MAX.into()),
        Kind::U32 => (0, u32::MAX.into()),
        Kind::I64 => (i64::MIN, i64::MAX),
        _ => return None,
    })
}

fn bits(kind: Kind) -> u32 {
    match kind {
        Kind::R8 | Kind::M8 => 8,
        Kind::R16 | Kind::M16 => 16,
        Kind::R32 | Kind::M32 => 32,
        _ => 64,
    }
}

#[derive(Clone)]
enum Value {
    Gpr(Gpr),
    Xmm(u8),
    Mem(Address),
    Imm(i64),
    Cond(Cond),
}

impl Value {
    fn operand(&self) -> Operand {
        match self {
            Value::Gpr(r) => Operand::Gpr(*r),
            Value::Xmm(n) => Operand::Xmm(Xmm::new(*n).expect("0 to 15")),
            Value::Mem(a) => Operand::Mem(a.mem),
            Value::Imm(i) => Operand::Imm(*i),
            Value::Cond(c) => Operand::Cond(*c),
        }
    }

    /// `width` is that of the first operand, and `end` the address of the next instruction.
    fn text(&self, kind: Kind, width: u32, end: usize) -> String {
        match self {
            Value::Gpr(r) => register(*r, bits(kind)),
            Value::Xmm(n) => format!("xmm{n}"),
            Value::Mem(a) => {
                let size = match kind {
                    Kind::M8 => "byte ptr ",
                    Kind::M16 => "word ptr ",
                    Kind::M32 => "dword ptr ",
                    Kind::M64 => "qword ptr ",
                    Kind::M128 => "xmmword ptr ",
                    _ => "",
                };
                format!("{size}{}", a.text)
            }
            // A branch is printed with its target.
            Value::Imm(i) if matches!(kind, Kind::Rel8 | Kind::Rel32) => format!("{:#x}", (end as i64 + i) as u64),
            // An immediate as wide as the operation is printed without a sign, and one that is extended with it.
            Value::Imm(i) if kind == Kind::I16 => format!("{:#x}", *i as u16),
            Value::Imm(i) if kind == Kind::I32 && width == 32 => format!("{:#x}", *i as u32),
            Value::Imm(i) => number(*i),
            Value::Cond(c) => {
                let names = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"];
                names[*c as usize].to_owned()
            }
        }
    }
}

/// All values that an operand is tried with. The first one is used while another operand varies.
fn values(kind: Kind, position: usize, addresses: &[Address]) -> Vec<Value> {
    match kind {
        Kind::R8 | Kind::R16 | Kind::R32 | Kind::R64 => {
            (0..16).map(|i| Value::Gpr(Gpr::ALL[(i + 5 * position) % 16])).collect()
        }
        Kind::X => (0..16).map(|i| Value::Xmm(((i + 5 * position) % 16) as u8)).collect(),
        Kind::M8 | Kind::M16 | Kind::M32 | Kind::M64 | Kind::M128 | Kind::Address => {
            addresses.iter().cloned().map(Value::Mem).collect()
        }
        Kind::Cond => Cond::ALL.map(Value::Cond).to_vec(),
        _ => {
            let (min, max) = limits(kind).expect("the other kinds are immediates");
            let inner = [2, 0x15, -2].into_iter().filter(|v| *v > min && *v < max);
            inner.chain([min, max]).map(Value::Imm).collect()
        }
    }
}

fn features() -> Vec<Feature> {
    Feature::ALL.to_vec()
}

/// Encodes one instruction and writes down what the decoder has to answer. `start` is where the bytes will be.
fn case(row: Row, values: &[Value], start: usize) -> Case {
    let info = row.info();
    let operands: Vec<Operand> = values.iter().map(Value::operand).collect();
    let mut code = Code::new(&features());
    encode(&mut code, row, &operands).unwrap_or_else(|e| panic!("{e:?} for {operands:?}"));
    let bytes = code.into_bytes();
    let mut expected = String::new();
    let mut rest = info.template;
    let width = info.operands.first().map_or(0, |o| bits(o.kind));
    for (value, operand) in values.iter().zip(info.operands) {
        let (before, tail) = rest.split_once('{').expect("the template has a brace for each operand");
        expected.push_str(before);
        expected.push_str(&value.text(operand.kind, width, start + bytes.len()));
        rest = tail.split_once('}').expect("braces are closed").1;
    }
    expected.push_str(rest);
    Case { bytes, expected, what: format!("{} (table line {}) {operands:?}", info.name, info.line) }
}

/// The cases of every row: each operand through all its values, then random combinations.
fn cases() -> Vec<Case> {
    let addresses = addresses();
    let mut random = Random(SEED);
    let mut cases = Vec::new();
    let mut at = 0;
    for info in &ROWS {
        let before = cases.len();
        let choices: Vec<Vec<Value>> =
            info.operands.iter().enumerate().map(|(i, o)| values(o.kind, i, &addresses)).collect();
        let first: Vec<Value> = choices.iter().map(|c| c[0].clone()).collect();
        let mut push = |values: &[Value]| {
            let case = case(info.row, values, at);
            at += case.bytes.len();
            cases.push(case);
        };
        push(&first);
        for (i, choice) in choices.iter().enumerate() {
            for value in &choice[1..] {
                let mut values = first.clone();
                values[i] = value.clone();
                push(&values);
            }
        }
        if choices.len() > 1 {
            for _ in 0..32 {
                let values: Vec<Value> = choices.iter().map(|c| c[random.below(c.len())].clone()).collect();
                push(&values);
            }
        }
        assert!(cases.len() > before, "{} has no decode test", info.name);
    }
    cases
}

fn check(name: &str, cases: Vec<Case>) -> Vec<support::Mismatch> {
    let decoded = decode(name, "elf64-x86-64", &["--x86-asm-syntax=intel"], "#", &cases);
    compare(cases, decoded)
}

#[test]
fn every_row_decodes_to_itself() {
    let cases = cases();
    println!("seed {SEED:#x}, {} rows, {} instructions", ROWS.len(), cases.len());
    let mismatches = check("x64_all", cases);
    assert!(mismatches.is_empty(), "{}", report(&mismatches));
}

/// The check is only worth something if it notices the mistakes it exists for.
#[test]
fn seeded_defects_are_reported() {
    let r = Value::Gpr;
    let healthy = |row, values: &[Value]| case(row, values, 0);
    let mut opcode = healthy(Row::add_r64_r64, &[r(Gpr::RBX), r(Gpr::RCX)]);
    opcode.bytes[1] ^= 0x08;
    let mut swapped = healthy(Row::mov_r64_r64, &[r(Gpr::RBX), r(Gpr::RCX)]);
    swapped.bytes = healthy(Row::mov_r64_r64, &[r(Gpr::RCX), r(Gpr::RBX)]).bytes;
    let mut prefix = healthy(Row::xor_r8_r8, &[r(Gpr::RSI), r(Gpr::RDX)]);
    assert_eq!(prefix.bytes.remove(0), 0x40);
    for (name, defect, decoded) in [
        ("x64_wrong_opcode_bit", opcode, "or rbx, rcx"),
        ("x64_swapped_operands", swapped, "mov rcx, rbx"),
        ("x64_missing_rex", prefix, "xor dh, dl"),
    ] {
        let found = check(name, vec![defect]);
        assert_eq!(found.len(), 1, "{name} was not noticed");
        assert_eq!(found[0].decoded, decoded, "{name}");
        println!("{name}: {}", report(&found));
    }
}

#[test]
fn values_past_a_limit_are_refused() {
    let addresses = addresses();
    let mut tried = 0;
    for info in &ROWS {
        for (i, operand) in info.operands.iter().enumerate() {
            let Some((min, max)) = limits(operand.kind) else { continue };
            for value in [min.checked_sub(1), max.checked_add(1)].into_iter().flatten() {
                let mut operands: Vec<Operand> =
                    info.operands.iter().enumerate().map(|(i, o)| values(o.kind, i, &addresses)[0].operand()).collect();
                operands[i] = Operand::Imm(value);
                let mut code = Code::new(&features());
                let refused = encode(&mut code, info.row, &operands).expect_err(info.name);
                assert_eq!(refused.why, Why::OutOfRange { value, min, max }, "{}", info.name);
                assert_eq!((refused.row, refused.operand), (info.row, Some(i as u8)));
                assert!(code.bytes().is_empty(), "{} left bytes behind", info.name);
                tried += 1;
            }
        }
    }
    assert!(tried > 100, "only {tried} limits were tried");
}

#[test]
fn a_row_needs_its_feature() {
    let addresses = addresses();
    let mut tried = 0;
    for info in &ROWS {
        let operands: Vec<Operand> =
            info.operands.iter().enumerate().map(|(i, o)| values(o.kind, i, &addresses)[0].operand()).collect();
        let others: Vec<Feature> = Feature::ALL.into_iter().filter(|f| Some(*f) != info.feature).collect();
        let result = encode(&mut Code::new(&others), info.row, &operands);
        match info.feature {
            None => assert_eq!(result, Ok(())),
            Some(feature) => {
                assert_eq!(result.expect_err(info.name).why, Why::FeatureOff(feature.name()));
                tried += 1;
            }
        }
    }
    assert!(tried > 20, "only {tried} rows need a feature");
}

#[test]
fn wrong_operands_are_refused() {
    let mut code = Code::new(&[]);
    let rax = Operand::Gpr(Gpr::RAX);
    let refused = encode(&mut code, Row::add_r64_r64, &[rax, Operand::Imm(1)]).unwrap_err();
    assert_eq!((refused.operand, refused.why), (Some(1), Why::WrongKind));
    let refused = encode(&mut code, Row::add_r64_r64, &[rax]).unwrap_err();
    assert_eq!(refused.why, Why::WrongCount { given: 1, wanted: 2 });
    let address = Operand::Mem(Mem::indexed(Gpr::RAX, Gpr::RSP, Scale::One, 0));
    let refused = encode(&mut code, Row::lea_r64_mem, &[rax, address]).unwrap_err();
    assert_eq!((refused.operand, refused.why), (Some(1), Why::StackPointer));
    assert!(code.bytes().is_empty());
    assert_eq!(Xmm::new(16), None);
}
