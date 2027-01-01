//! Every x86-64 row, decoded by llvm-objdump: all registers in all register fields, all address forms, and every
//! immediate at its limits.

mod support;

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

use frc_isa::x64::{Code, Cond, Feature, Gpr, Kind, Mem, Operand, ROWS, Row, Scale, Segment, Xmm, assemble, encode};
use frc_isa::{CpuFeature, Why};
use support::{Case, Random, compare, decode, report, run, tools};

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
    let is_short = info.template.contains(" eax,");
    let width = if is_short { 32 } else { info.operands.first().map_or(0, |o| bits(o.kind)) };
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

/// The decoder has a name for each comparison of floating-point numbers, as in `cmpltps xmm1, xmm2`. This gives back the
/// form with a number.
fn with_number(decoded: String) -> String {
    const NAMES: &str = "eq lt le unord neq nlt nle ord eq_uq nge ngt false neq_oq ge gt true eq_os lt_oq le_oq unord_s \
        neq_us nlt_uq nle_uq ord_s eq_us nge_uq ngt_uq false_os neq_os ge_oq gt_oq true_us";
    let Some((instruction, operands)) = decoded.split_once(' ') else { return decoded };
    let start = if instruction.starts_with('v') { "vcmp" } else { "cmp" };
    let Some(name) = instruction.strip_prefix(start) else { return decoded };
    let Some((name, of)) = name.len().checked_sub(2).and_then(|at| name.split_at_checked(at)) else { return decoded };
    match NAMES.split_whitespace().position(|one| one == name) {
        Some(number) => format!("{start}{of} {operands}, {number:#x}"),
        None => decoded,
    }
}

fn check(name: &str, cases: Vec<Case>) -> Vec<support::Mismatch> {
    let decoded = decode(name, "elf64-x86-64", &["--x86-asm-syntax=intel"], "#", &cases);
    compare(cases, decoded.into_iter().map(with_number).collect())
}

#[test]
fn every_row_decodes_to_itself() {
    let cases = cases();
    println!("seed {SEED:#x}, {} rows, {} instructions", ROWS.len(), cases.len());
    let mismatches = check("x64_all", cases);
    assert!(mismatches.is_empty(), "{}", report(&mismatches));
}

/// Fills the place of a text up to the next multiple of `size`, with `int3`.
fn filled(mut code: Vec<u8>, size: usize) -> Vec<u8> {
    code.resize(size, 0xcc);
    code
}

/// The bytes that LLVM makes of each of these texts, as part of the pinned `rustc`, or its complaints. Every text begins at
/// a multiple of `size`.
fn by_rustc(name: &str, texts: &[String], size: usize) -> Result<Vec<Vec<u8>>, String> {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let file = |end: &str| folder.join(format!("{name}{end}")).to_str().expect("UTF-8 path").to_owned();
    let (source, object, bytes) = (file(".rs"), file(".asm.o"), file(".asm.bin"));
    let lines: Vec<String> = texts.iter().map(|text| format!(".balign {size}, 0xcc\n{text}\n")).collect();
    let text = format!(
        "#![feature(no_core, lang_items, rustc_attrs)]\n#![no_core]\n#![crate_type = \"rlib\"]\n\
         #[lang = \"pointee_sized\"] pub trait PointeeSized {{}}\n\
         #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {{}}\n\
         #[lang = \"sized\"] pub trait Sized: MetaSized {{}}\n\
         #[rustc_builtin_macro] macro_rules! global_asm {{ () => {{}} }}\n\
         global_asm!(r####\"\n{}.balign {size}, 0xcc\n\"####, options(raw));\n",
        lines.concat()
    );
    std::fs::write(&source, text).expect("the test folder is writable");
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_owned());
    let args = ["--target", "x86_64-unknown-linux-gnu", "--emit", "obj", "-Awarnings", "-o", &object, &source];
    let out = Command::new(&rustc).args(args).output().expect("rustc starts");
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    run(&tools().join("llvm-objcopy"), &["-O", "binary", "--only-section=.text", &object, &bytes]);
    let code = std::fs::read(&bytes).expect("llvm-objcopy wrote this");
    assert_eq!(code.len(), size * texts.len(), "a text is longer than its place");
    Ok(code.chunks(size).map(<[u8]>::to_vec).collect())
}

fn assembled(text: &str) -> Result<Vec<u8>, String> {
    let mut code = Code::new(&[]);
    assemble(&mut code, text).map_err(|wrong| format!("line {}: {}", wrong.line, wrong.why))?;
    Ok(code.into_bytes())
}

/// Every instruction of the table as text, with all registers, addresses and numbers.
#[test]
fn text_gives_the_bytes_of_rustc() {
    // A jump to a number is for the linker. Those to labels have a test of their own.
    let is_jump = |case: &Case| ["j", "loop", "call 0x"].iter().any(|start| case.expected.starts_with(start));
    let (jumps, cases): (Vec<Case>, Vec<Case>) = cases().into_iter().partition(is_jump);
    let texts: Vec<String> = cases.into_iter().map(|case| case.expected).collect();
    println!("{} instructions, and {} jumps left out", texts.len(), jumps.len());
    // For each instruction how many are different, and the first one.
    let mut wrong: BTreeMap<&str, (usize, String)> = BTreeMap::new();
    for (text, theirs) in texts.iter().zip(by_rustc("x64_text", &texts, 16).expect("rustc knows all of these")) {
        let ours = assembled(text).map(|code| filled(code, 16));
        if ours.as_ref() != Ok(&theirs) {
            let name = text.split(' ').next().unwrap_or(text);
            let first = || (0, format!("{text}\n    ours   {ours:02x?}\n    theirs {theirs:02x?}"));
            wrong.entry(name).or_insert_with(first).0 += 1;
        }
    }
    let list: String = wrong.values().map(|(count, first)| format!("  {count} like {first}\n")).collect();
    assert!(wrong.is_empty(), "different bytes:\n{list}");
}

/// Programs of jumps and labels, with just enough between them that some jumps need their long form, and some only because
/// another one does.
#[test]
fn labels_give_the_bytes_of_rustc() {
    const SIZE: usize = 1024;
    const FILL: [&str; 6] = [
        "nop",
        "dec eax",
        "add rcx, 1000",
        "mov rax, 0x123456789abcdef0",
        "mov qword ptr [rbx + 1000], 1000",
        "lock cmpxchg16b xmmword ptr [rdi]",
    ];
    let mut random = Random(SEED + 1);
    let mut texts: Vec<String> = [
        "2: jmp 2b",
        "2: 3:\n4: nop; jne 3b",
        "jmp 2f\n2:",
        "2:\nlock cmpxchg16b xmmword ptr [rdi]\njne 2b",
        "7: nop\n7: jz 7b\n7: jz 7f\n7:",
        "10: jmp 10f\n10:",
        "call 99f\nret\n99: loop 99b\njrcxz 99b",
        "0: nop\njmp 0f\n0:",
    ]
    .map(str::to_owned)
    .to_vec();
    // The last distances that fit in a byte, and the next ones.
    texts.extend((125..130).flat_map(|n| {
        let nops = "nop\n".repeat(n);
        [
            format!("jmp 2f\n{nops}2:"),
            format!("jne 2f\n{nops}2:"),
            format!("2: {nops}jmp 2b"),
            format!("2: {nops}jne 2b"),
        ]
    }));
    for _ in 0..600 {
        // Every number has a last label at the end and a first one at the start, so each jump leads somewhere.
        let mut text = "2:\n3:\n".to_owned();
        let all = ["jmp", "jne", "jb", "call"];
        for _ in 0..20 + random.below(40) {
            match random.below(8) {
                0 => text += ["2: ", "3:\n"][random.below(2)],
                1..4 => {
                    let (jump, label) = (all[random.below(4)], ["2b", "2f", "3b", "3f"][random.below(4)]);
                    text += &format!("{jump} {label}\n");
                }
                _ => text += &format!("{}\n", FILL[random.below(FILL.len())]),
            }
        }
        texts.push(text + "2: 3:");
    }
    let (mut short, mut long, mut wrong) = (0, 0, Vec::new());
    for (text, theirs) in texts.iter().zip(by_rustc("x64_labels", &texts, SIZE).expect("rustc knows all of these")) {
        match assembled(text) {
            Ok(ours) => {
                // All long forms of the jumps without a condition, and short ones.
                long += ours.iter().filter(|byte| **byte == 0xe9).count();
                short += ours.iter().filter(|byte| **byte == 0xeb).count();
                if filled(ours.clone(), SIZE) != theirs {
                    wrong
                        .push(format!("{text}\n    ours   {ours:02x?}\n    theirs {:02x?}", &theirs[..ours.len() + 8]));
                }
            }
            Err(why) => wrong.push(format!("{text}\n    {why}")),
        }
    }
    println!("{} programs, about {short} short and {long} long jumps without a condition", texts.len());
    assert!(short > 100 && long > 100);
    assert!(wrong.is_empty(), "{} are different, the first one:\n{}", wrong.len(), wrong[0]);
}

/// What the table does not print, but people write.
#[test]
fn other_spellings_give_the_bytes_of_rustc() {
    const TEXTS: &[&str] = &[
        "MOV EAX, EBX",
        "mov eax,ebx;mov\tecx , edx",
        "mov eax, ebx # the rest",
        "/* one */ mov /* two\nlines */ eax, ebx // three",
        // The size of the memory comes from the register.
        "mov rax, [rbx]",
        "mov [rbx], al",
        "add cx, [rbx]",
        "movzx eax, byte ptr [rdi]",
        "movsd xmm0, [rdi]",
        "movups xmm0, [rdi]",
        "lock xadd [rdi], eax",
        "lock not qword ptr [rax]",
        "lock dec byte ptr [r9 + 1]",
        // Numbers.
        "add rax, -1",
        "add rax, 0xffffffffffffffff",
        "add eax, 4294967295",
        "add eax, 0x80000000",
        "add ax, 0xffff",
        "add al, 255",
        "and rax, 0xffffffffffffff00",
        "mov eax, -1",
        "mov rax, -1",
        "mov rax, 0x7fffffff",
        "mov rax, 0xffffffff",
        "mov rax, 0x123456789abcdef0",
        "mov eax, 0b1010",
        "mov dword ptr [rax], 0xffffffff",
        "push 5",
        "push -300",
        "imul rax, rbx",
        "imul eax, ebx, 7",
        "imul rcx, [rbx], 1000",
        "shl eax",
        "shl eax, 1",
        "sar rdx, 63",
        "xchg rbx, rax",
        "xchg eax, eax",
        // Addresses.
        "mov rax, [rbx + 8*rcx - 0x10 + 4]",
        "mov rax, [8*rcx + rbx]",
        "mov rax, [rcx*1 + rbx]",
        "mov rax, [rbx + rcx]",
        "mov rax, [rbx + rsp]",
        "mov rax, [rbp]",
        "mov rax, [r13 + 0]",
        "mov rax, [rcx*4]",
        "mov rax, [rcx*8 - 1]",
        "lea rax, [rip + 16]",
        "mov rax, fs:[0]",
        "mov rax, qword ptr fs:[0x28]",
        "mov rax, gs:[rbx + 8]",
        // From libraries that many projects use.
        "mov rsi, rbx\ncpuid\nxchg rsi, rbx",
        "syscall",
        "xor ecx, ecx\nxgetbv",
        "rdtsc\nshl rdx, 32\nor rax, rdx",
        "pcmpeqb xmm1, xmm2\npmovmskb eax, xmm1",
        "vpcmpeqb xmm3, xmm1, xmm2\nvpmovmskb eax, xmm3",
        "vfmadd213ss xmm0, xmm1, xmm2",
        "vfmadd213sd xmm9, xmm1, xmm12",
        "pause",
        "mfence",
    ];
    // Most conditions have several names.
    const CONDITIONS: &str = "o no b c nae ae nc nb e z ne nz be na a nbe s ns p pe np po l nge ge nl le ng g nle";
    let of_conditions =
        CONDITIONS.split(' ').flat_map(|name| [format!("set{name} al"), format!("cmov{name} rcx, [rbx]")]);
    // In some of these comparisons the operands may change places, which saves a byte.
    let comparisons =
        (0..32).flat_map(|n| ["ps", "pd", "ss", "sd"].map(|of| format!("vcmp{of} xmm1, xmm2, xmm11, {n}")));
    let texts = TEXTS.iter().map(|text| (*text).to_owned());
    let texts: Vec<String> = texts.chain(of_conditions).chain(comparisons).collect();
    let mut wrong = String::new();
    for (text, theirs) in texts.iter().zip(by_rustc("x64_spellings", &texts, 64).expect("rustc knows all of these")) {
        let ours = assembled(text).map(|code| filled(code, 64));
        if ours.as_ref() != Ok(&theirs) {
            let end = |code: &[u8]| code.iter().rposition(|byte| *byte != 0xcc).map_or(0, |last| last + 1);
            let ours = ours.map(|code| format!("{:02x?}", &code[..end(&code)]));
            wrong += &format!("  {text}\n    ours   {ours:?}\n    theirs {:02x?}\n", &theirs[..end(&theirs)]);
        }
    }
    assert!(wrong.is_empty(), "different bytes:\n{wrong}");
    for nothing in ["", " \n;\t;", "/* only a comment, {0} */", "# one\n// two"] {
        assert_eq!(assembled(nothing), Ok(Vec::new()), "{nothing}");
    }
}

#[test]
fn what_rustc_refuses_is_refused() {
    const TEXTS: &[&str] = &[
        // How large is the memory?
        "mov [rax], 5",
        "add [rax], 5",
        "inc [rax]",
        "shl [rax], cl",
        // Operands that no form has.
        "mov eax, rbx",
        "mov eax, xmm0",
        "add eax",
        "add eax, ebx, ecx, edx",
        "shl eax, bl",
        "movzx eax, [rdi]",
        "ret rax",
        "pshufb xmm16, xmm0",
        // Numbers without room.
        "add rax, 0x1ffffffff",
        // Addresses that the processor cannot compute.
        "mov eax, [rax + rbx*3]",
        "mov eax, [rax + rsp*2]",
        "mov eax, [rax + rbx + rcx]",
        "mov eax, [rax - rbx]",
        "mov eax, [ax]",
        // Not in this language.
        "frobnicate eax",
        "mov eax, dword [rax]",
        "mov eax ebx",
        "mov eax, ebx,",
        "mov eax, 09",
        "mov eax, 0FFh",
        "/* without an end",
        // Labels that are not there.
        "jmp 2b\n2:",
        "2: jmp 2f",
        "3: jmp 2b",
    ];
    // And one that is too far away for the only form.
    let far = format!("loop 2f\n{}2:", "nop\n".repeat(128));
    let mut wrong = String::new();
    for text in TEXTS.iter().copied().chain([far.as_str()]) {
        if let Ok(theirs) = by_rustc("x64_refused", &[text.to_owned()], 256) {
            wrong += &format!("  rustc takes `{text}`: {theirs:02x?}\n");
        }
        if let Ok(ours) = assembled(text) {
            wrong += &format!("  we take `{text}`: {ours:02x?}\n");
        }
    }
    assert!(wrong.is_empty(), "not refused:\n{wrong}");
}

/// `rustc` takes these. We do not, and say why.
#[test]
fn what_is_not_known_is_named() {
    const TEXTS: [(&str, &str); 10] = [
        // LLVM makes 0xffffffff of this without a word.
        ("mov eax, 0x1ffffffff", "line 1: the operands of `mov eax, 0x1ffffffff`"),
        ("nop\nsomewhere: dec eax", "line 2: the label `somewhere`"),
        // For LLVM this is the number 1, and not the label before it.
        ("1: dec eax\njne 1b", "line 2: the operand `1b`"),
        ("2: lea rax, [rip + 2b]", "line 1: the operand `[rip + 2b]`"),
        (".byte 1", "line 1: the directive `.byte`"),
        ("vpaddb ymm0, ymm1, ymm2", "line 1: the operand `ymm0`"),
        ("fld1", "line 1: the instruction `fld1`"),
        ("mov rax, offset somewhere", "line 1: the operand `offset somewhere`"),
        ("mov rax, [rip + somewhere]", "line 1: the operand `[rip + somewhere]`"),
        ("call somewhere", "line 1: the operand `somewhere`"),
    ];
    let texts: Vec<String> = TEXTS.iter().map(|(text, _)| (*text).to_owned()).collect();
    by_rustc("x64_unknown", &texts, 64).expect("rustc knows all of these");
    for (text, why) in TEXTS {
        assert_eq!(assembled(text), Err(why.to_owned()), "{text}");
    }
    // Nothing of a text with a mistake is left in the code.
    let mut code = Code::new(&[]);
    assert!(assemble(&mut code, "nop\nnop\nfld1").is_err());
    assert_eq!(code.into_bytes(), []);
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
