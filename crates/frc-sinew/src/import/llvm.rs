//! Functions of LLVM's own, which `core::arch` calls for what Rust has no operation for.
//!
//! On x86-64 most of them are one instruction, so they become assembly. What each instruction does is in Intel's manual, and
//! what `core::arch` expects of each function is next to where it declares it. How a result with two parts gets into the
//! memory of a Rust type: see `rustc_codegen_llvm/src/intrinsic.rs`.

use frc_export as x;
use frc_export::TyId;

use super::calls::Argument;
use super::function::{Base, Function, Held, Into, Spot};
use super::intrinsics::one;
use super::program::{Part, Shape};
use super::{Missing, Result, missing};
use crate::assembly::{Assembly, Changes, Operand, Piece, Register};
use crate::body::Value;
use crate::ops::{Flags, Op};
use crate::types::{Scalar, Type};

const OTHER: Missing = missing("a function of LLVM's with other arguments than expected");

/// Functions that are one instruction: the name after `llvm.x86.`, the name of the one for vectors of 32 bytes, and the text.
///
/// `{0}` stands for the first argument, and so on. `{imm}` stands for the last one, which has to be a number then. The result
/// is in `{to}`, or takes the place of the first argument if there is no `{to}`. An argument that the text does not mention
/// is in `xmm0`. Each half of a vector of 32 bytes is one of 16 bytes for these instructions.
#[rustfmt::skip]
const INSTRUCTIONS: [(&str, &str, &str); 100] = [
    ("ssse3.pshuf.b.128", "avx2.pshuf.b", "pshufb {0}, {1}"),
    ("ssse3.pmadd.ub.sw.128", "avx2.pmadd.ub.sw", "pmaddubsw {0}, {1}"),
    ("ssse3.pmul.hr.sw.128", "avx2.pmul.hr.sw", "pmulhrsw {0}, {1}"),
    ("ssse3.psign.b.128", "avx2.psign.b", "psignb {0}, {1}"),
    ("ssse3.psign.w.128", "avx2.psign.w", "psignw {0}, {1}"),
    ("ssse3.psign.d.128", "avx2.psign.d", "psignd {0}, {1}"),
    ("sse2.pmadd.wd", "avx2.pmadd.wd", "pmaddwd {0}, {1}"),
    ("sse2.pmulh.w", "avx2.pmulh.w", "pmulhw {0}, {1}"),
    ("sse2.pmulhu.w", "avx2.pmulhu.w", "pmulhuw {0}, {1}"),
    ("sse2.pavg.b", "avx2.pavg.b", "pavgb {0}, {1}"),
    ("sse2.pavg.w", "avx2.pavg.w", "pavgw {0}, {1}"),
    ("sse2.psad.bw", "avx2.psad.bw", "psadbw {0}, {1}"),
    ("sse2.packsswb.128", "avx2.packsswb", "packsswb {0}, {1}"),
    ("sse2.packssdw.128", "avx2.packssdw", "packssdw {0}, {1}"),
    ("sse2.packuswb.128", "avx2.packuswb", "packuswb {0}, {1}"),
    ("sse41.packusdw", "avx2.packusdw", "packusdw {0}, {1}"),
    ("sse41.phminposuw", "", "phminposuw {to}, {0}"),
    ("sse41.mpsadbw", "", "mpsadbw {0}, {1}, {imm}"),
    ("sse2.psll.w", "avx2.psll.w", "psllw {0}, {1}"),
    ("sse2.psll.d", "avx2.psll.d", "pslld {0}, {1}"),
    ("sse2.psll.q", "avx2.psll.q", "psllq {0}, {1}"),
    ("sse2.psrl.w", "avx2.psrl.w", "psrlw {0}, {1}"),
    ("sse2.psrl.d", "avx2.psrl.d", "psrld {0}, {1}"),
    ("sse2.psrl.q", "avx2.psrl.q", "psrlq {0}, {1}"),
    ("sse2.psra.w", "avx2.psra.w", "psraw {0}, {1}"),
    ("sse2.psra.d", "avx2.psra.d", "psrad {0}, {1}"),
    ("avx2.psllv.d", "avx2.psllv.d.256", "vpsllvd {to}, {0}, {1}"),
    ("avx2.psllv.q", "avx2.psllv.q.256", "vpsllvq {to}, {0}, {1}"),
    ("avx2.psrlv.d", "avx2.psrlv.d.256", "vpsrlvd {to}, {0}, {1}"),
    ("avx2.psrlv.q", "avx2.psrlv.q.256", "vpsrlvq {to}, {0}, {1}"),
    ("avx2.psrav.d", "avx2.psrav.d.256", "vpsravd {to}, {0}, {1}"),
    ("sse.min.ps", "avx.min.ps.256", "minps {0}, {1}"),
    ("sse.max.ps", "avx.max.ps.256", "maxps {0}, {1}"),
    ("sse2.min.pd", "avx.min.pd.256", "minpd {0}, {1}"),
    ("sse2.max.pd", "avx.max.pd.256", "maxpd {0}, {1}"),
    ("sse.min.ss", "", "minss {0}, {1}"),
    ("sse.max.ss", "", "maxss {0}, {1}"),
    ("sse2.min.sd", "", "minsd {0}, {1}"),
    ("sse2.max.sd", "", "maxsd {0}, {1}"),
    ("sse.cmp.ps", "avx.cmp.ps.256", "cmpps {0}, {1}, {imm}"),
    ("sse2.cmp.pd", "avx.cmp.pd.256", "cmppd {0}, {1}, {imm}"),
    ("sse.cmp.ss", "", "cmpss {0}, {1}, {imm}"),
    ("sse2.cmp.sd", "", "cmpsd {0}, {1}, {imm}"),
    ("sse.rcp.ps", "avx.rcp.ps.256", "rcpps {to}, {0}"),
    ("sse.rcp.ss", "", "rcpss {0}, {0}"),
    ("sse.rsqrt.ps", "avx.rsqrt.ps.256", "rsqrtps {to}, {0}"),
    ("sse.rsqrt.ss", "", "rsqrtss {0}, {0}"),
    ("sse41.round.ps", "avx.round.ps.256", "roundps {to}, {0}, {imm}"),
    ("sse41.round.pd", "avx.round.pd.256", "roundpd {to}, {0}, {imm}"),
    ("sse41.round.ss", "", "roundss {0}, {1}, {imm}"),
    ("sse41.round.sd", "", "roundsd {0}, {1}, {imm}"),
    ("sse41.dpps", "avx.dp.ps.256", "dpps {0}, {1}, {imm}"),
    ("sse41.dppd", "", "dppd {0}, {1}, {imm}"),
    ("sse41.insertps", "", "insertps {0}, {1}, {imm}"),
    ("avx.vpermilvar.ps", "avx.vpermilvar.ps.256", "vpermilps {to}, {0}, {1}"),
    ("avx.vpermilvar.pd", "avx.vpermilvar.pd.256", "vpermilpd {to}, {0}, {1}"),
    ("sse2.cvtps2dq", "avx.cvt.ps2dq.256", "cvtps2dq {to}, {0}"),
    ("sse2.cvttps2dq", "avx.cvtt.ps2dq.256", "cvttps2dq {to}, {0}"),
    ("sse2.cvtpd2dq", "", "cvtpd2dq {to}, {0}"),
    ("sse2.cvttpd2dq", "", "cvttpd2dq {to}, {0}"),
    ("sse.cvtss2si", "", "cvtss2si {to}, {0}"),
    ("sse.cvtss2si64", "", "cvtss2si {to}, {0}"),
    ("sse.cvttss2si", "", "cvttss2si {to}, {0}"),
    ("sse.cvttss2si64", "", "cvttss2si {to}, {0}"),
    ("sse2.cvtsd2si", "", "cvtsd2si {to}, {0}"),
    ("sse2.cvtsd2si64", "", "cvtsd2si {to}, {0}"),
    ("sse2.cvttsd2si", "", "cvttsd2si {to}, {0}"),
    ("sse2.cvttsd2si64", "", "cvttsd2si {to}, {0}"),
    ("sse2.cvtsd2ss", "", "cvtsd2ss {0}, {1}"),
    ("vcvtps2ph.128", "", "vcvtps2ph {to}, {0}, {imm}"),
    ("sse2.lfence", "", "lfence"),
    ("sse2.mfence", "", "mfence"),
    ("sse.sfence", "", "sfence"),
    ("sse2.clflush", "", "clflush [{0}]"),
    ("sse.ldmxcsr", "", "ldmxcsr [{0}]"),
    ("sse.stmxcsr", "", "stmxcsr [{0}]"),
    ("sse42.crc32.32.8", "", "crc32 {0}, {1}"),
    ("sse42.crc32.32.32", "", "crc32 {0}, {1}"),
    ("sse42.crc32.64.64", "", "crc32 {0}, {1}"),
    ("bmi.pdep.32", "", "pdep {to}, {0}, {1}"),
    ("bmi.pdep.64", "", "pdep {to}, {0}, {1}"),
    ("bmi.pext.32", "", "pext {to}, {0}, {1}"),
    ("bmi.pext.64", "", "pext {to}, {0}, {1}"),
    ("bmi.bzhi.32", "", "bzhi {to}, {0}, {1}"),
    ("bmi.bzhi.64", "", "bzhi {to}, {0}, {1}"),
    ("bmi.bextr.32", "", "bextr {to}, {0}, {1}"),
    ("aesni.aesenc", "", "aesenc {0}, {1}"),
    ("aesni.aesenclast", "", "aesenclast {0}, {1}"),
    ("aesni.aesdec", "", "aesdec {0}, {1}"),
    ("aesni.aesdeclast", "", "aesdeclast {0}, {1}"),
    ("aesni.aesimc", "", "aesimc {to}, {0}"),
    ("aesni.aeskeygenassist", "", "aeskeygenassist {to}, {0}, {imm}"),
    ("pclmulqdq", "", "pclmulqdq {0}, {1}, {imm}"),
    ("sha1rnds4", "", "sha1rnds4 {0}, {1}, {imm}"),
    ("sha1nexte", "", "sha1nexte {0}, {1}"),
    ("sha1msg1", "", "sha1msg1 {0}, {1}"),
    ("sha1msg2", "", "sha1msg2 {0}, {1}"),
    ("sha256msg1", "", "sha256msg1 {0}, {1}"),
    ("sha256msg2", "", "sha256msg2 {0}, {1}"),
    ("sha256rnds2", "", "sha256rnds2 {0}, {1}, xmm0"),
];

/// Some values of the processor in 64 bits, which come out of an instruction in two halves.
const JOIN: &str = "\nshl rdx, 32\nor rax, rdx";

/// Where assembly gives something back, and in which register.
struct Out<'a> {
    register: &'a str,
    ty: Type,
    spot: Spot,
}

/// A piece of a vector.
fn plain(ty: Type) -> Part {
    Part { ty, signed: false, valid: None, partial: false }
}

/// Which registers of `asm!` can hold a value.
fn class(ty: Type) -> &'static str {
    match ty.lane() {
        _ if ty.lanes().is_some() => "xmm_reg",
        Some(lane) if lane.is_float() => "xmm_reg",
        Some(Scalar::I8) => "reg_byte",
        _ => "reg",
    }
}

fn register(name: &str) -> Register {
    if name.contains("reg") { Register::Class(name.into()) } else { Register::Fixed(name.into()) }
}

/// The text as assembly has it. `types` are those of the operands, which decide how to write their registers, unless the text
/// says so.
fn pieces(text: &str, types: &[Type]) -> Vec<Piece> {
    let mut all = Vec::new();
    let mut rest = text;
    while let Some((before, tail)) = rest.split_once('{') {
        let (operand, tail) = tail.split_once('}').expect("braces are closed");
        let (number, modifier) = operand.split_once(':').unwrap_or((operand, ""));
        let number: usize = number.parse().expect("operands have numbers");
        let modifier = modifier.chars().next().or(match types[number] {
            Type::I32 => Some('e'),
            Type::I16 => Some('x'),
            _ => None,
        });
        all.push(Piece::Text(before.into()));
        all.push(Piece::Operand(number as u32, modifier));
        rest = tail;
    }
    all.push(Piece::Text(rest.into()));
    all
}

impl Function<'_, '_, '_> {
    /// Does what a function of LLVM's does, and says what it gives back. None if this file does not know it.
    pub fn function_of_llvm(&mut self, name: &str, args: &[Argument], into: Into) -> Result<Option<Held>> {
        let nothing = Some(Held::Nothing);
        let Some(short) = name.strip_prefix("llvm.x86.") else {
            return Ok(match name {
                "llvm.prefetch.p0" => {
                    let (address, near) = (one(args, 0)?, self.immediate(args, 2)?);
                    // Data that is read or written, or code.
                    let what = if self.immediate(args, 3)? == 0 { 2 } else { self.immediate(args, 1)? };
                    self.b.push(Op::Prefetch, Flags::NONE, Type::NOTHING, [address.0, what.into(), near.into(), 0]);
                    nothing
                }
                "llvm.aarch64.isb" => self.pause(),
                _ => None,
            });
        };
        let is_name = |(small, large, _): &&(&str, &str, &str)| short == *small || short == *large;
        if let Some((.., text)) = INSTRUCTIONS.iter().find(is_name) {
            return self.instruction(text, args, into).map(Some);
        }
        let (family, of) = short.rsplit_once('.').unwrap_or((short, ""));
        Ok(match (family, of) {
            ("sse2", "pause") => self.pause(),
            // Nothing here uses the upper halves of the registers, so they are zero already.
            ("avx", "vzeroupper" | "vzeroall") => nothing,
            ("sse3.ldu", "dq") | ("avx.ldu.dq", "256") => {
                let to = self.wanted_ty(into);
                let from =
                    Spot { base: Base::Address(one(args, 0)?), offset: 0, meta: None, align: 1, fixed: false, ty: to };
                Some(self.load(from)?)
            }
            ("addcarry", _) => Some(self.with_carry(Op::Add, args, into)?),
            ("subborrow", _) => Some(self.with_carry(Op::Sub, args, into)?),
            ("avx2", "permd" | "permps") => Some(self.permute(args, &[0], into)?),
            // The numbers of the lanes are between the two vectors with the lanes.
            (
                "avx512.vpermi2var.qi"
                | "avx512.vpermi2var.hi"
                | "avx512.vpermi2var.d"
                | "avx512.vpermi2var.q"
                | "avx512.vpermi2var.ps"
                | "avx512.vpermi2var.pd",
                _,
            ) => Some(self.permute(args, &[0, 2], into)?),
            ("vcvtps2ph", "256") => {
                let [low, high] = self.halves(one(args, 0)?, args[0].ty)?.ok_or(OTHER)?;
                let how = self.immediate(args, 1)?;
                let to = self.wanted_ty(into);
                let Shape::One(part) = self.p.shape(to)? else { return Err(OTHER) };
                let out = Out { register: "xmm_reg", ty: part.ty, spot: self.room(to)? };
                let text =
                    format!("vcvtps2ph {{0}}, {{1}}, {how}\nvcvtps2ph {{2}}, {{2}}, {how}\npunpcklqdq {{0}}, {{2}}");
                let used_up = Operand { takes: true, ..Operand::changed(register("xmm_reg")) };
                let inputs = [(Operand::read(register("xmm_reg")), low), (used_up, high)];
                self.assembled(&text, &[&out], &inputs, &[]);
                Some(self.load(out.spot)?)
            }
            ("sse42.crc32.32", "16") => {
                let (sum, word) = (one(args, 0)?, one(args, 1)?);
                let word = self.resize(word, false, Type::I32);
                let to = self.wanted_ty(into);
                let out = Out { register: "reg", ty: Type::I32, spot: self.room(to)? };
                let text = "mov {0:e}, {1:e}\ncrc32 {0:e}, {2:l}\nshr {2:e}, 8\ncrc32 {0:e}, {2:l}";
                let used_up = Operand { takes: true, ..Operand::changed(register("reg")) };
                self.assembled(text, &[&out], &[(Operand::read(register("reg")), sum), (used_up, word)], &[]);
                Some(self.load(out.spot)?)
            }
            ("rdtsc" | "xgetbv", "") => {
                let to = self.wanted_ty(into);
                let out = Out { register: "ax", ty: Type::I64, spot: self.room(to)? };
                let which = args.first().map(|_| one(args, 0)).transpose()?;
                let which = which.map(|which| (Operand::read(register("cx")), which));
                self.assembled(&format!("{family}{JOIN}"), &[&out], which.as_slice(), &["dx"]);
                Some(self.load(out.spot)?)
            }
            ("rdtscp", "") => {
                let (first, second, whole) = self.two_parts(into)?;
                let time = Out { register: "ax", ty: Type::I64, spot: first };
                let processor = Out { register: "cx", ty: Type::I32, spot: second };
                self.assembled(&format!("rdtscp{JOIN}"), &[&time, &processor], &[], &["dx"]);
                Some(self.load(whole)?)
            }
            ("rdrand" | "rdseed", _) => {
                let ty = match of {
                    "16" => Type::I16,
                    "32" => Type::I32,
                    _ => Type::I64,
                };
                let (first, second, whole) = self.two_parts(into)?;
                let number = Out { register: "reg", ty, spot: first };
                let is_one = Out { register: "reg", ty: Type::I32, spot: second };
                let text = format!("mov {{1:e}}, 0\n{family} {{0}}\nsetc {{1:l}}");
                self.assembled(&text, &[&number, &is_one], &[], &[]);
                Some(self.load(whole)?)
            }
            _ => match family.strip_prefix("sse2.").or(family.strip_prefix("sse.")) {
                // `ucomi` and `comi` differ only in which numbers raise a flag that nobody asks for.
                Some(how) if matches!(of, "ss" | "sd") => {
                    let op = match how.strip_prefix("ucomi").or(how.strip_prefix("comi")) {
                        Some("eq") => x::Binary::Eq,
                        Some("neq") => x::Binary::Ne,
                        Some("lt") => x::Binary::Lt,
                        Some("le") => x::Binary::Le,
                        Some("gt") => x::Binary::Gt,
                        Some("ge") => x::Binary::Ge,
                        _ => return Ok(None),
                    };
                    let (a, b) = (self.first_lane(one(args, 0)?)?, self.first_lane(one(args, 1)?)?);
                    let is_so = self.compare(op, a, b, false);
                    Some(Held::One(self.resize(is_so, false, Type::I32)))
                }
                _ => None,
            },
        })
    }

    /// What `spin_loop` does.
    fn pause(&mut self) -> Option<Held> {
        self.b.push(Op::Pause, Flags::NONE, Type::NOTHING, [0; 4]);
        Some(Held::Nothing)
    }

    /// An argument that is a number in every run. None of these instructions has room for more than a byte.
    fn immediate(&self, args: &[Argument], n: usize) -> Result<u8> {
        let number = self.computed(one(args, n)?);
        number.map(|number| number as u8).ok_or(missing("a function of LLVM's with a number that is not constant"))
    }

    /// What `core` makes out of a constant parameter before it hands it to LLVM. `_mm_prefetch` takes one apart.
    fn computed(&self, value: Value) -> Option<u128> {
        let inst = self.b.body().inst(value);
        let bits = 8 * inst.ty.bytes()?;
        let [a, b] = [inst.words[0], inst.words[1]].map(Value);
        let is_signed = inst.flags.has(Flags::SIGNED);
        // The number with its sign in all upper bits, if it has one.
        let whole = |value: Value, signed: bool| {
            let (number, above) = (self.computed(value)?, 128 - 8 * self.ty(value).bytes()?);
            Some(if signed { ((number << above) as i128 >> above) as u128 } else { number })
        };
        let number = match inst.op {
            Op::Const => inst.bits(),
            Op::Truncate | Op::Bits => whole(a, false)?,
            Op::Extend => whole(a, is_signed)?,
            Op::And => whole(a, false)? & whole(b, false)?,
            Op::Shr => {
                let distance = whole(b, false)? as u64 & (bits - 1);
                let number = whole(a, is_signed)?;
                if is_signed { (number as i128 >> distance) as u128 } else { number >> distance }
            }
            _ => return None,
        };
        Some(number & (!0 >> (128 - bits)))
    }

    fn first_lane(&mut self, vector: Value) -> Result<Value> {
        let lane = Type::scalar(self.ty(vector).lane().ok_or(OTHER)?);
        Ok(self.b.push(Op::Lane, Flags::NONE, lane, [vector.0, 0, 0, 0]))
    }

    /// One instruction, or one for each half.
    fn instruction(&mut self, text: &str, args: &[Argument], into: Into) -> Result<Held> {
        let to = self.wanted_ty(into);
        let result = match self.p.shape(to)? {
            Shape::Nothing => None,
            Shape::One(part) => Some((part.ty, self.room(to)?)),
            _ => return Err(OTHER),
        };
        let (mut text, mut args) = (text.to_owned(), args);
        if text.contains("{imm}") {
            let last = args.len().checked_sub(1).ok_or(OTHER)?;
            let number = self.immediate(args, last)?;
            if text.starts_with("cmp") && number > 7 {
                // Only the newer form knows more than eight comparisons.
                text = format!("v{}", text.replace("{0}", "{to}, {0}"));
            }
            text = text.replace("{imm}", &number.to_string());
            args = &args[..last];
        }
        // The operands are the result, if it has a register of its own, and then the arguments.
        let is_own = text.contains("{to}");
        if is_own {
            text = text.replace("{1}", "{2}").replace("{0}", "{1}").replace("{to}", "{0}");
        }

        let halves = if result.is_some_and(|(ty, _)| ty.bytes() == Some(32)) { 2 } else { 1 };
        let mut values = Vec::with_capacity(args.len());
        for n in 0..args.len() {
            let value = one(args, n)?;
            values.push(match self.halves(value, args[n].ty)? {
                Some(both) if halves == 2 => both,
                None => [value; 2],
                Some(_) => return Err(OTHER),
            });
        }
        for half in 0..halves {
            let mut inputs = Vec::with_capacity(values.len());
            for (n, both) in values.iter().enumerate() {
                let value = both[half];
                let number = n + usize::from(is_own);
                let name = if text.contains(&format!("{{{number}}}")) { class(self.ty(value)) } else { "xmm0" };
                inputs.push((Operand::read(register(name)), value));
            }
            let Some((ty, room)) = result else {
                self.assembled(&text, &[], &inputs, &[]);
                break;
            };
            let part = half_of(ty, halves as u32)?;
            let spot = room.plus(16 * half as u64, to);
            if is_own {
                self.assembled(&text, &[&Out { register: class(part), ty: part, spot }], &inputs, &[]);
            } else {
                let (first, _) = inputs.first_mut().ok_or(OTHER)?;
                (first.changes, first.gives) = (Changes::Early, Some(part));
                let types: Vec<Type> = inputs.iter().map(|(_, value)| self.ty(*value)).collect();
                let (operands, mut values): (Vec<_>, Vec<_>) = inputs.into_iter().unzip();
                values.push(self.address(spot));
                self.write_assembly(Assembly { text: pieces(&text, &types), operands, options: 0 }, &values);
            }
        }
        result.map_or(Ok(Held::Nothing), |(_, room)| self.load(room))
    }

    /// The two halves of a vector of 32 bytes.
    fn halves(&mut self, value: Value, ty: TyId) -> Result<Option<[Value; 2]>> {
        let whole = self.ty(value);
        if whole.bytes() != Some(32) {
            return Ok(None);
        }
        let half = plain(half_of(whole, 2)?);
        let room = self.larger_room(ty, 32, 16);
        self.store_as(room, 0, value, Flags::NONE);
        Ok(Some([0, 16].map(|at| self.load_as(room, at, half, Flags::NONE))))
    }

    /// The lanes that the second argument names, out of these other ones. Their number is a power of two, and the numbers in
    /// the second argument may have further bits, which count for nothing.
    fn permute(&mut self, args: &[Argument], from: &[usize], into: Into) -> Result<Held> {
        let which = one(args, 1)?;
        let vector = self.ty(one(args, from[0])?);
        let (Some(lane), Some(lanes), Some(size)) = (vector.lane(), vector.lanes(), vector.bytes()) else {
            return Err(OTHER);
        };
        let to = self.wanted_ty(into);
        let (table, room) = (self.larger_room(args[from[0]].ty, size * from.len() as u64, 16), self.room(to)?);
        for (at, n) in (0..).step_by(size as usize).zip(from) {
            self.store_as(table, at, one(args, *n)?, Flags::NONE);
        }
        let table = self.address(table);
        let number = Type::scalar(self.ty(which).lane().ok_or(OTHER)?);
        let last = self.b.number(number, u128::from(lanes) * from.len() as u128 - 1);
        for n in 0..lanes {
            let index = self.b.push(Op::Lane, Flags::NONE, number, [which.0, n, 0, 0]);
            let index = self.b.two(Op::And, Flags::NONE, number, index, last);
            let index = self.resize(index, false, Type::I64);
            let there = Base::Address(self.index(table, index, lane.bytes(), 0, true));
            let there = Spot { base: there, offset: 0, meta: None, align: lane.bytes(), fixed: false, ty: to };
            let value = self.load_as(there, 0, plain(Type::scalar(lane)), Flags::NONE);
            self.store_as(room, lane.bytes() * u64::from(n), value, Flags::NONE);
        }
        self.load(room)
    }

    /// `b` and a carry added to `a`, or taken from it. The first part of the result is the next carry.
    fn with_carry(&mut self, op: Op, args: &[Argument], into: Into) -> Result<Held> {
        let (carry, a, b) = (one(args, 0)?, one(args, 1)?, one(args, 2)?);
        let ty = self.ty(a);
        let zero = self.b.number(self.ty(carry), 0);
        let carry = self.compare(x::Binary::Ne, carry, zero, false);
        let carry = self.resize(carry, false, ty);
        let first = self.b.two(op, Flags::NONE, ty, a, b);
        let second = self.b.two(op, Flags::NONE, ty, first, carry);
        // A sum is less than what it was made from if it does not fit, and a difference is more.
        let is_less = if op == Op::Add { x::Binary::Lt } else { x::Binary::Gt };
        let once = self.compare(is_less, first, a, false);
        let twice = self.compare(is_less, second, first, false);
        let next = self.b.two(Op::Or, Flags::NONE, Type::BOOL, once, twice);
        let next = self.resize(next, false, Type::I8);
        let (to_carry, to_number, whole) = self.two_parts(into)?;
        self.store_as(to_carry, 0, next, Flags::NONE);
        self.store_as(to_number, 0, second, Flags::NONE);
        self.load(whole)
    }

    /// Memory for a result with two parts, and where they are in it.
    fn two_parts(&mut self, into: Into) -> Result<(Spot, Spot, Spot)> {
        let to = self.wanted_ty(into);
        let room = self.room(to)?;
        Ok((room.plus(self.p.field(to, None, 0)?, to), room.plus(self.p.field(to, None, 1)?, to), room))
    }

    /// Assembly whose first operands are results. `changed` are registers that it uses for itself.
    fn assembled(&mut self, text: &str, outs: &[&Out<'_>], inputs: &[(Operand, Value)], changed: &[&str]) {
        let mut operands = Vec::with_capacity(outs.len() + inputs.len() + changed.len());
        let (mut types, mut values) = (Vec::new(), Vec::new());
        for out in outs {
            operands.push(Operand { gives: Some(out.ty), ..Operand::changed(register(out.register)) });
            types.push(out.ty);
        }
        for (operand, value) in inputs {
            operands.push(operand.clone());
            types.push(self.ty(*value));
            values.push(*value);
        }
        operands.extend(changed.iter().map(|name| Operand::changed(register(name))));
        for out in outs {
            values.push(self.address(out.spot));
        }
        self.write_assembly(Assembly { text: pieces(text, &types), operands, options: 0 }, &values);
    }
}

/// The type of one of so many equal parts of a vector.
fn half_of(ty: Type, parts: u32) -> Result<Type> {
    match (ty.lane(), ty.lanes()) {
        _ if parts == 1 => Ok(ty),
        (Some(lane), Some(lanes)) => Ok(Type::vector(lane, lanes / parts)),
        _ => Err(OTHER),
    }
}
