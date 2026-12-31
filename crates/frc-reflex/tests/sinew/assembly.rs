//! Inline assembly: some texts, and what each of them does in numbers, so that the interpreter can do the same.

use std::sync::LazyLock;

use frc_sinew::Type;
use frc_sinew::assembly::{Assembly, Changes, Operand, Piece as Part, Register};
use frc_sinew::interpret::memory::{Memory, Piece};
use frc_sinew::interpret::{Result, Stop};

/// The first of the links that lead to [`TEXTS`].
pub const ASSEMBLY: u32 = 4000;

pub struct Text {
    pub the: Assembly,
    /// The types of the values that it takes.
    pub takes: Vec<Type>,
    pub does: Does,
}

#[derive(Clone, Copy)]
pub enum Does {
    /// The values that it gives back, from those that it takes. What lies above the size of one does not matter.
    Values(fn(&[u128]) -> Vec<u128>),
    /// It takes an address, and changes the 64 bits there.
    Memory(fn(u64) -> u64),
}

/// How an operand travels, as in `asm!`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum How {
    In,
    Out,
    LateOut,
    InOut,
    InLateOut,
    /// It has a value, and nobody wants what the text leaves in its place.
    InLost,
    /// Only its register is changed.
    Lost,
    LateLost,
}

use How::*;

/// Calling conventions that keep no register at all are written like this. Nothing is ever in the last ones.
const ALL: [&str; 31] = [
    "ax", "cx", "dx", "si", "di", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "ymm0", "ymm1", "ymm2", "ymm3",
    "ymm4", "ymm5", "ymm6", "ymm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15", "k1", "mm0",
];

pub static TEXTS: LazyLock<Vec<Text>> = LazyLock::new(|| {
    let (i8, i16, i32, i64) = (Type::I8, Type::I16, Type::I32, Type::I64);
    let (f32, f64, address) = (Type::F32, Type::F64, Type::ADDRESS);
    let wreck = "mov rax, -1; mov rcx, -1; mov rdx, -1; mov rsi, -1; mov rdi, -1; mov r8, -1; mov r9, -1; mov r10, -1;
        mov r11, -1; mov r12, -1; mov r13, -1; mov r14, -1; mov r15, -1; pcmpeqd xmm0, xmm0; pcmpeqd xmm1, xmm1;
        pcmpeqd xmm2, xmm2; pcmpeqd xmm3, xmm3; pcmpeqd xmm4, xmm4; pcmpeqd xmm5, xmm5; pcmpeqd xmm6, xmm6;
        pcmpeqd xmm7, xmm7; pcmpeqd xmm8, xmm8; pcmpeqd xmm9, xmm9; pcmpeqd xmm10, xmm10; pcmpeqd xmm11, xmm11;
        pcmpeqd xmm12, xmm12; pcmpeqd xmm13, xmm13; pcmpeqd xmm14, xmm14; pcmpeqd xmm15, xmm15";
    let and_all = |own: &[(&'static str, How, Type)]| {
        let others = ALL.iter().map(|name| (*name, LateLost, Type::NOTHING));
        own.iter().copied().chain(others).collect::<Vec<_>>()
    };
    vec![
        text("lea {0}, [{1} + 2*{2} + 3]", &[("reg", LateOut, i64), ("reg", In, i64), ("reg", In, i64)], |v| {
            vec![v[0].wrapping_add(v[1].wrapping_mul(2)).wrapping_add(3)]
        }),
        // The result is there before the last operand has been read.
        text("mov {0:e}, {1:e}\nadd {0:e}, {2:e}", &[("reg", Out, i32), ("reg", In, i32), ("reg", In, i32)], |v| {
            vec![v[0].wrapping_add(v[1])]
        }),
        text("add {0}, {1}", &[("reg", InOut, i64), ("reg", In, i64)], |v| vec![v[0].wrapping_add(v[1])]),
        text("imul {0:e}, {0:e}, 10", &[("reg", InLateOut, i32)], |v| vec![v[0].wrapping_mul(10)]),
        text("mul {2}", &[("ax", InOut, i64), ("dx", LateOut, i64), ("reg", In, i64)], |v| {
            let whole = v[0].wrapping_mul(v[1]);
            vec![whole, whole >> 64]
        }),
        // As around `cpuid`: no operand is in `rbx`, and in the end it has what it had.
        text("mov {0}, rbx; mov rbx, {1}; not rbx; xchg {0}, rbx", &[("reg", Out, i64), ("reg", In, i64)], |v| {
            vec![!v[0]]
        }),
        // As `syscall`.
        text(
            "lea rax, [rax + 2*rdi]; xor rax, rsi; lea rax, [rax + 4*rdx]; xor rax, r10; lea rax, [rax + 8*r8]
            xor rax, r9; mov rcx, -1; mov r11, -1",
            &[
                ("ax", InLateOut, i64),
                ("di", In, i64),
                ("si", In, i64),
                ("dx", In, i64),
                ("r10", In, i64),
                ("r8", In, i64),
                ("r9", In, i64),
                ("cx", LateLost, Type::NOTHING),
                ("r11", LateLost, Type::NOTHING),
            ],
            |v| {
                let sum = v[0].wrapping_add(2 * (v[1] >> 1 << 1 | v[1] & 1)) ^ v[2];
                let sum = sum.wrapping_add(4 * v[3]) ^ v[4];
                vec![sum.wrapping_add(8 * v[5]) ^ v[6]]
            },
        ),
        text("xor {0}, {1}", &[("reg_byte", InOut, i8), ("reg_byte", In, i8)], |v| vec![v[0] ^ v[1]]),
        text("movzx {0:e}, {1:x}", &[("reg", LateOut, i32), ("reg", In, i16)], |v| vec![v[0]]),
        text("mov {0:x}, {1:x}", &[("reg", LateOut, i16), ("reg", In, i16)], |v| vec![v[0]]),
        text(
            "movzx {0:e}, {1:l}; shl {0:e}, 8; mov {0:l}, {2:l}",
            &[("reg_abcd", Out, i32), ("reg_abcd", In, i32), ("reg_abcd", In, i32)],
            |v| vec![(v[0] & 0xff) << 8 | v[1] & 0xff],
        ),
        text("paddq {0}, {1}", &[("xmm_reg", InOut, f64), ("xmm_reg", In, f64)], |v| vec![v[0].wrapping_add(v[1])]),
        text("paddd {0:x}, {1}", &[("xmm_reg", InOut, f32), ("xmm_reg", In, f32)], |v| vec![v[0].wrapping_add(v[1])]),
        text("movq {0}, {1}", &[("reg", LateOut, i64), ("xmm_reg", In, f64)], |v| vec![v[0]]),
        // Values in registers of the other kind.
        text("add {0}, {1}", &[("reg", InOut, f64), ("reg", In, f64)], |v| vec![v[0].wrapping_add(v[1])]),
        text("add {0:e}, {1:e}", &[("reg", InOut, f32), ("reg", In, i32)], |v| vec![v[0].wrapping_add(v[1])]),
        text("paddq {0}, {1}", &[("xmm_reg", InOut, i64), ("xmm_reg", In, i64)], |v| vec![v[0].wrapping_add(v[1])]),
        text("paddd {0}, {1}", &[("xmm_reg", InOut, i32), ("xmm_reg", In, f32)], |v| vec![v[0].wrapping_add(v[1])]),
        // The registers that the generator keeps for itself.
        text(
            "lea {2}, [r11 + 2*r15]; movq r15, xmm15; add {2}, r15",
            &[("r11", In, i64), ("r15", InLost, i64), ("reg", Out, i64), ("xmm15", In, f64)],
            |v| vec![v[0].wrapping_add(2 * v[1]).wrapping_add(v[2])],
        ),
        text("mov {0}, r11", &[("reg", LateOut, i64), ("r11", In, f64)], |v| vec![v[0]]),
        // The next value goes through that register to one of the other kind.
        text(
            "movq {2}, {1}; lea {2}, [{2} + 2*r11]",
            &[("r11", In, i64), ("xmm_reg", In, i64), ("reg", Out, i64)],
            |v| vec![v[1].wrapping_add(2 * v[0])],
        ),
        text(
            "movq {2}, xmm15; lea {2}, [{2} + 2*{1}]",
            &[("xmm15", In, f64), ("reg", In, f64), ("reg", Out, i64)],
            |v| vec![v[0].wrapping_add(2 * v[1])],
        ),
        text("movq xmm15, {0}; not r11", &[("reg", In, i64), ("xmm15", LateOut, f64), ("r11", InOut, i64)], |v| {
            vec![v[0], !v[1]]
        }),
        text("push {0}; pop {1}", &[("reg", In, i64), ("reg", LateOut, i64)], |v| vec![v[0]]),
        // The stack pointer is at a multiple of 16.
        text("test rsp, 15; setz {0}", &[("reg_byte", LateOut, i8)], |_| vec![1]),
        text("nop", &[], |_| Vec::new()),
        in_memory("add qword ptr [{0}], 7", &[("reg", In, address)], |old| old.wrapping_add(7)),
        // What goes in shares a register with something that is changed at the end.
        in_memory(&format!("not qword ptr [{{0}}]; {wreck}"), &and_all(&[("reg", In, address)]), |old| !old),
        in_memory(&format!("neg qword ptr [r11]; {wreck}"), &and_all(&[("r11", In, address)])[..], u64::wrapping_neg),
        // Hardly any register is left for the operands.
        text(
            "mov rax, 1; mov rdx, 1; mov rsi, 1; mov rdi, 1; mov r8, 1; mov r9, 1; mov r10, 1; mov r12, 1; mov r13, 1
            mov r14, 1; mov {0}, {1}; add {0}, {1}",
            &[
                ("reg", Out, i64),
                ("reg", In, i64),
                ("ax", Lost, Type::NOTHING),
                ("dx", Lost, Type::NOTHING),
                ("si", Lost, Type::NOTHING),
                ("di", Lost, Type::NOTHING),
                ("r8", Lost, Type::NOTHING),
                ("r9", Lost, Type::NOTHING),
                ("r10", Lost, Type::NOTHING),
                ("r12", Lost, Type::NOTHING),
                ("r13", Lost, Type::NOTHING),
                ("r14", Lost, Type::NOTHING),
            ],
            |v| vec![v[0].wrapping_mul(2)],
        ),
    ]
});

fn text(text: &str, operands: &[(&str, How, Type)], values: fn(&[u128]) -> Vec<u128>) -> Text {
    whole(text, operands, Does::Values(values))
}

fn in_memory(text: &str, operands: &[(&str, How, Type)], change: fn(u64) -> u64) -> Text {
    whole(text, operands, Does::Memory(change))
}

fn whole(text: &str, operands: &[(&str, How, Type)], does: Does) -> Text {
    let takes = |how: How| matches!(how, In | InOut | InLateOut | InLost);
    let all = operands.iter().map(|&(name, how, ty)| Operand {
        register: if name.contains("reg") { Register::Class(name.into()) } else { Register::Fixed(name.into()) },
        takes: takes(how),
        changes: match how {
            In => Changes::Never,
            Out | InOut | InLost | Lost => Changes::Early,
            LateOut | InLateOut | LateLost => Changes::Late,
        },
        gives: matches!(how, Out | LateOut | InOut | InLateOut).then_some(ty),
    });
    let mut parts = Vec::new();
    for piece in text.split_inclusive(['{', '}']) {
        match piece.strip_suffix('}') {
            Some(operand) => {
                let (number, modifier) = operand.split_once(':').unwrap_or((operand, ""));
                parts.push(Part::Operand(number.parse().expect("the number of an operand"), modifier.chars().next()));
            }
            None => parts.push(Part::Text(piece.trim_end_matches('{').to_owned())),
        }
    }
    Text {
        the: Assembly { text: parts, operands: all.collect(), options: 0 },
        takes: operands.iter().filter(|(_, how, _)| takes(*how)).map(|(.., ty)| *ty).collect(),
        does,
    }
}

/// Does in the interpreter what the text behind a link does.
pub fn carry_out(link: u32, args: &[Piece], memory: &mut Memory) -> Result {
    let unknown = || Stop::Unknown(format!("assembly {link}").into());
    let text = TEXTS.get(link.wrapping_sub(ASSEMBLY) as usize).ok_or_else(unknown)?;
    let change = match text.does {
        Does::Memory(change) => change,
        Does::Values(values) => {
            let (taken, places) = args.split_at(text.takes.len());
            let mut numbers = Vec::new();
            for (ty, piece) in text.takes.iter().zip(taken) {
                numbers.push(piece.as_number(ty.bytes().expect("a scalar"))?);
            }
            let given = text.the.operands.iter().filter_map(|operand| operand.gives);
            for ((ty, value), place) in given.zip(values(&numbers)).zip(places) {
                let bytes = ty.bytes().expect("a scalar");
                let value = value & (!0 >> (128 - 8 * bytes));
                memory.write_piece(place.as_address()?, bytes, &Piece::number(value))?;
            }
            return Ok(());
        }
    };
    let at = args[0].as_address()?;
    let old = memory.read_piece(at, 8)?.as_number(8)? as u64;
    Ok(memory.write_piece(at, 8, &Piece::number(change(old).into()))?)
}
