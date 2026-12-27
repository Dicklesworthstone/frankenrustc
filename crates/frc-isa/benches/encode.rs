//! How fast the encoders write machine code. `cargo bench -p frc-isa` prints bytes and instructions per second for one
//! core. The numbers depend on the machine and on what else runs there; they support no comparison by themselves.

use frc_isa::{Refused, a64, x64};
use std::hint::black_box;
use std::time::{Duration, Instant};

const FUNCTIONS: usize = 20_000;

/// A mix as in unoptimized code: moves between registers and the stack, arithmetic, comparisons, calls and branches.
fn x64_function(c: &mut x64::Code, i: usize) -> Result<usize, Refused<x64::Row>> {
    use x64::{Cond, Gpr, Mem};
    let a = Gpr::ALL[i % 4];
    let b = Gpr::ALL[8 + i % 7];
    let slot = |n: usize| Mem::base(Gpr::RSP, (8 * (n + i % 24)) as i32);
    x64::push_r64(c, Gpr::RBX)?;
    x64::sub_r64_i32(c, Gpr::RSP, 264)?;
    x64::mov_m64_r64(c, slot(0), a)?;
    x64::mov_r64_m64(c, b, slot(1))?;
    x64::lea_r64_mem(c, a, Mem::indexed(a, b, x64::Scale::Eight, 16))?;
    x64::add_r64_r64(c, a, b)?;
    x64::mov_m64_r64(c, slot(2), a)?;
    x64::mov_r32_u32(c, a, i as i64)?;
    x64::cmp_r64_i8(c, b, 10)?;
    x64::jcc_rel32(c, Cond::NE, 64)?;
    x64::movzx_r32_m8(c, a, slot(3))?;
    x64::imul_r64_r64(c, a, b)?;
    x64::test_r8_r8(c, a, a)?;
    x64::setcc_r8(c, Cond::E, a)?;
    x64::mov_r64_r64(c, Gpr::RDI, a)?;
    x64::call_rel32(c, 0)?;
    x64::mov_m64_r64(c, slot(4), Gpr::RAX)?;
    x64::add_r64_i32(c, Gpr::RSP, 264)?;
    x64::pop_r64(c, Gpr::RBX)?;
    x64::ret(c)?;
    Ok(20)
}

/// The same mix.
fn a64_function(c: &mut a64::Code, i: usize) -> Result<usize, Refused<a64::Row>> {
    use a64::{Cond, Gpr};
    let a = Gpr::x((i % 8) as u8);
    let b = Gpr::x((9 + i % 7) as u8);
    let slot = |n: usize| (8 * (n + i % 24)) as i64;
    a64::stp_x_pre(c, Gpr::FP, Gpr::LR, Gpr::SP, -16)?;
    a64::sub_xsp_xsp_u12(c, Gpr::SP, Gpr::SP, 256)?;
    a64::str_x_xsp_u12x8(c, a, Gpr::SP, slot(0))?;
    a64::ldr_x_xsp_u12x8(c, b, Gpr::SP, slot(1))?;
    a64::add_x_x_x_lsl_u6(c, a, a, b, 3)?;
    a64::add_x_x_x(c, a, a, b)?;
    a64::str_x_xsp_u12x8(c, a, Gpr::SP, slot(2))?;
    a64::movz_w_u16_lsl_u1x16(c, a, (i & 0xffff) as i64, 0)?;
    a64::subs_x_xsp_u12(c, Gpr::ZR, b, 10)?;
    a64::b_cc_rel19x4(c, Cond::NE, 64)?;
    a64::ldrb_w_xsp_u12(c, a, Gpr::SP, slot(3))?;
    a64::madd_x_x_x_x(c, a, a, b, Gpr::ZR)?;
    a64::ands_w_w_log32(c, Gpr::ZR, a, 0xff)?;
    a64::csinc_w_w_w_cc(c, a, Gpr::ZR, Gpr::ZR, Cond::NE)?;
    a64::orr_x_x_x(c, Gpr::x(0), Gpr::ZR, a)?;
    a64::bl_rel26x4(c, 0)?;
    a64::str_x_xsp_u12x8(c, Gpr::x(0), Gpr::SP, slot(4))?;
    a64::add_xsp_xsp_u12(c, Gpr::SP, Gpr::SP, 256)?;
    a64::ldp_x_post(c, Gpr::FP, Gpr::LR, Gpr::SP, 16)?;
    a64::ret_x30(c)?;
    Ok(20)
}

/// Runs `round`, which gives bytes and instructions, for about a second and prints the fastest round.
fn measure(name: &str, mut round: impl FnMut() -> (usize, usize)) {
    let begin = Instant::now();
    let mut best = Duration::MAX;
    let mut rounds = 0;
    let (mut bytes, mut instructions) = (0, 0);
    while begin.elapsed() < Duration::from_secs(1) {
        let start = Instant::now();
        (bytes, instructions) = round();
        best = best.min(start.elapsed());
        rounds += 1;
    }
    let rate = |n: usize| n as f64 / best.as_secs_f64() / 1e6;
    println!(
        "{name}: {:.0} MB/s, {:.0} million instructions/s ({bytes} bytes, fastest of {rounds} rounds)",
        rate(bytes),
        rate(instructions)
    );
}

fn main() {
    let mut code = x64::Code::with_capacity(&[], 4 << 20);
    measure("x86-64", || {
        code.clear();
        let count = (0..FUNCTIONS).map(|i| x64_function(&mut code, black_box(i)).expect("valid operands")).sum();
        (black_box(code.bytes()).len(), count)
    });
    let mut code = a64::Code::with_capacity(&[], 4 << 20);
    measure("aarch64", || {
        code.clear();
        let count = (0..FUNCTIONS).map(|i| a64_function(&mut code, black_box(i)).expect("valid operands")).sum();
        (black_box(code.bytes()).len(), count)
    });
}
