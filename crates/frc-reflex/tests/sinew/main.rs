//! The generator from Sinew to x86-64, compared with the interpreter: the same functions with the same arguments have to
//! give the same results, with all registers and with very few.
//!
//! `FRC_ROUNDS` sets how many random functions there are, `FRC_SEED` which one comes first.

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod limits;
mod random;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod run;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod shapes;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "../../../frc-sinew/tests/support/shrink.rs"]
mod shrink;
#[path = "../../../frc-sinew/tests/support/mod.rs"]
mod support;
#[cfg_attr(not(all(target_os = "linux", target_arch = "x86_64")), allow(dead_code))]
#[path = "../../../frc-sinew/tests/support/world.rs"]
mod world;

use frc_export::StrId;
use frc_reflex::machine::{Distance, Symbol};
use frc_reflex::sinew::{Code, Generator, Links};
use frc_sinew::*;

/// The links of a body lead to what has the same number in the world of the interpreter.
struct ToWorld<'b> {
    body: &'b Body,
    distance: Distance,
}

impl Links for ToWorld<'_> {
    fn link(&self, link: Link) -> (Symbol, Distance) {
        (Symbol::Named(StrId(self.body.links[link.index()])), self.distance)
    }
}

/// Registers by their numbers. A shift needs `rcx`, a choice between two floats that are both needed later takes three
/// registers, and storing to an address with an index can take four.
const SETS: [(&str, &[u8]); 4] = [
    ("all registers", &[]),
    ("rax rcx rdx rbx and xmm0 to xmm2", &[0, 1, 2, 3, 32, 33, 34]),
    ("rcx rsi r8 r13 and xmm1 xmm9 xmm14", &[1, 6, 8, 13, 33, 41, 46]),
    ("rcx r12 r14 r15 and xmm2 to xmm4", &[1, 12, 14, 15, 34, 35, 36]),
];

fn number(name: &str, otherwise: u64) -> u64 {
    match std::env::var(name) {
        Ok(text) => text.parse().unwrap_or_else(|_| panic!("{name}={text} is no number")), // ubs:ignore - a test fails
        Err(_) => otherwise,
    }
}

fn try_code(generator: &mut Generator, body: &Body, registers: &[u8]) -> frc_reflex::machine::Result<Code> {
    // Some take addresses from the linker's table, and some have them in the code.
    let distance = if registers.contains(&14) { Distance::Elsewhere } else { Distance::Here };
    let links = ToWorld { body, distance };
    match registers {
        [] => generator.x64(body, &links),
        some => generator.x64_with(body, &links, some),
    }
}

fn code(generator: &mut Generator, body: &Body, registers: &[u8]) -> Code {
    match try_code(generator, body, registers) {
        Ok(code) => code,
        Err(why) => panic!("no code with {registers:?}: {} in\n{}", why.0, print(body, &Numbered)), // ubs:ignore
    }
}

/// What a generator has done before leaves no trace in the next function.
#[test]
fn the_same_function_gets_the_same_code() {
    let mut used = Generator::default();
    for seed in support::seeds(300) {
        let (body, _) = random::function(seed);
        if let Err(flaw) = verify(&body) {
            panic!("seed {seed:#x}: {flaw} in\n{}", print(&body, &Numbered)); // ubs:ignore - a test fails here
        }
        for (_, registers) in SETS {
            let fresh = code(&mut Generator::default(), &body, registers);
            assert_eq!(code(&mut used, &body, registers), fresh, "seed {seed:#x}");
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod for_real {
    use std::time::Duration;

    use frc_sinew::interpret::memory::{Kind as MemoryKind, Numbers, Piece};
    use frc_sinew::interpret::{End, Machine, Stop, World};

    use super::support::{Random, seeds};
    use super::*;
    use crate::run::{FIXED_AT, Left, PANICKED, Run, run};
    use crate::world::{FIXED, Few};
    use crate::{limits, shapes, shrink, world};

    /// A function, and what tells it apart from others in a message.
    struct Case {
        what: String,
        body: Body,
        signature: SignatureData,
        args: Vec<Vec<u128>>,
    }

    /// A call that does not do what the interpreter says.
    struct Wrong {
        case: usize,
        args: Vec<u128>,
        /// The same for all functions that fail for the same reason, as far as anybody can tell.
        kind: &'static str,
        how: String,
    }

    /// What becomes of a call.
    #[derive(Clone, PartialEq, Eq, Debug)]
    enum Outcome {
        Returned(Vec<u128>),
        /// A check failed, and called its function with these arguments.
        Panicked(Vec<u64>),
    }

    /// What the interpreter says, or nothing if it takes too long.
    fn expected(case: &Case, args: &[u128]) -> std::result::Result<Option<Outcome>, String> {
        let result = interpreted(case, args, 0)?;
        // With everything elsewhere in memory. The code runs at other addresses as well.
        if interpreted(case, args, 0x1230)? != result {
            return Err("a result that depends on where memory is".to_owned());
        }
        Ok(result)
    }

    /// What the last function without a body got, with the addresses that the generated program has.
    fn noted(machine: &mut Machine<Few>) -> std::result::Result<Vec<u64>, String> {
        let (_, args) = machine.world.noted.pop().ok_or("a panic that nobody noted")?;
        let fixed = machine.world.address(0, FIXED, &mut machine.memory).map_err(|stop| format!("{stop:?}"))?;
        let number = |arg: &Piece| {
            let at = arg.as_address().map_err(|error| error.to_string())?;
            Ok(if at.object == fixed.object { FIXED_AT + (at.number - fixed.number) } else { at.number })
        };
        args.iter().map(number).collect()
    }

    fn interpreted(case: &Case, args: &[u128], before: u64) -> std::result::Result<Option<Outcome>, String> {
        let mut machine = world::machine([case.body.clone()], Numbers::Visible);
        machine.memory.allocate(before, 16, MemoryKind::Static).map_err(|error| error.to_string())?;
        let args: Vec<_> = args.iter().map(|arg| Piece::number(*arg)).collect();
        let pieces = match machine.run(0, &args) {
            Ok(End::Returned(pieces)) => pieces,
            Ok(End::Unwound(_)) => return noted(&mut machine).map(|args| Some(Outcome::Panicked(args))),
            Err(failure) if failure.stop == Stop::TooLong => return Ok(None),
            other => return Err(format!("the interpreter says {other:?}")),
        };
        let ty = case.signature.result.0;
        let of = |n: usize| match ty.kind() {
            Kind::Tuple { .. } => ty.part(n as u32).and_then(Type::bytes),
            _ => ty.bytes(),
        };
        let number = |(n, piece): (usize, &Piece)| {
            let bytes = of(n).ok_or("a result without a size")?;
            piece.as_number(bytes).map_err(|_| "a result without a value".to_owned())
        };
        let result = pieces.iter().enumerate().map(number).collect::<std::result::Result<_, _>>()?;
        Ok(Some(Outcome::Returned(result)))
    }

    /// Whether the interpreter says that a call has undefined behaviour.
    fn is_undefined(case: &Case, args: &[u128]) -> bool {
        let args: Vec<_> = args.iter().map(|arg| Piece::number(*arg)).collect();
        let end = world::machine([case.body.clone()], Numbers::Visible).run(0, &args);
        matches!(end, Err(failure) if failure.stop.is_undefined())
    }

    /// The parts of the result as the registers hold them.
    fn found(signature: &SignatureData, left: &Left) -> Vec<u128> {
        let (ty, pass) = signature.result;
        let parts: Vec<Type> = match ty.kind() {
            Kind::Nothing => Vec::new(),
            Kind::Tuple { parts } => (0..parts).filter_map(|n| ty.part(n)).collect(),
            _ => vec![ty],
        };
        let (mut ints, mut floats) = (left.general.iter(), left.floats.iter());
        let mut int = || u128::from(*ints.next().expect("results have at most two"));
        let mut result = Vec::new();
        for part in parts {
            let of = part.as_scalar().expect("a scalar");
            result.push(match of {
                Scalar::I128 => int() | int() << 64,
                of if of.is_float() => u128::from(*floats.next().expect("results have at most two")) & mask(of),
                of => {
                    let word = int();
                    let low = word & mask(of);
                    let above = 64 - 8 * of.bytes();
                    // The convention says what the rest of the register holds. If it does not, the result is wrong.
                    let is_whole = match pass {
                        Pass::Zeros => word == low,
                        Pass::Sign => word as u64 == ((low << above) as u64 as i64 >> above) as u64,
                        _ => true,
                    };
                    if is_whole { low } else { u128::MAX }
                }
            });
        }
        result
    }

    /// Makes all calls. Says how many there were, or what is wrong with the first one that does something else.
    fn check(name: &str, cases: &[Case], registers: &[u8]) -> std::result::Result<usize, Wrong> {
        let mut generator = Generator::default();
        let mut functions = Vec::new();
        // Which case each run is of, with its arguments and its result.
        let (mut runs, mut wanted) = (Vec::new(), Vec::new());
        for (n, case) in cases.iter().enumerate() {
            let wrong = |kind, args: &[u128], how: String| Err(Wrong { case: n, args: args.to_vec(), kind, how });
            match try_code(&mut generator, &case.body, registers) {
                Ok(code) => functions.push(code),
                Err(why) => return wrong(why.0, &case.args[0], format!("no code: {}", why.0)),
            }
            for args in &case.args {
                match expected(case, args) {
                    Ok(Some(result)) => {
                        // The same as when this case is alone.
                        let mut random = Random(0x5555_1234_9876_5431);
                        let word = || random.below(1 << 32) as u64 | (random.below(1 << 32) as u64) << 32;
                        runs.push(Run::new(n, &case.signature, args, word));
                        wanted.push((n, args, result));
                    }
                    Ok(None) => {}
                    Err(how) => return wrong("the interpreter", args, how),
                }
            }
        }
        // The interpreter stops after 100,000 steps, so one function alone is done in less than a millisecond. While one
        // that never ends is made small, hundreds of programs run until they are stopped.
        let limit = Duration::from_millis(if cases.len() == 1 { 250 } else { 20_000 });
        let (left, end) = match run(name, &functions, &runs, limit) {
            Ok(left) => (left, None),
            Err((left, end)) => (left, Some(end)),
        };
        for ((one, left), &(case, args, ref result)) in runs.iter().zip(&left).zip(&wanted) {
            let (found, is_kept) = if left.moved == PANICKED {
                // Three registers may have arguments, and the interpreter knows how many do.
                let args = [left.general[0], left.general[1], left.floats[0]];
                let count = if let Outcome::Panicked(args) = result { args.len() } else { args.len() };
                (Outcome::Panicked(args[..count].to_vec()), true)
            } else {
                let is_kept = left.kept == one.kept && left.moved == 0;
                (Outcome::Returned(found(&cases[case].signature, left)), is_kept)
            };
            let is_same = found == *result; // ubs:ignore - what a call gave back, no secret
            if !is_same || !is_kept {
                let how = format!("not {result:x?}, but {found:x?}, from {one:x?} to {left:x?}");
                return Err(Wrong { case, args: args.clone(), kind: "another result", how });
            }
        }
        match end {
            Some(end) => {
                let (case, args, _) = &wanted[left.len().min(wanted.len() - 1)];
                let (kind, how) = match end {
                    Some(end) => ("a crash", format!("it ended with {end:?}")),
                    None => ("no end", format!("it did not end within {limit:?}")),
                };
                Err(Wrong { case: *case, args: args.to_vec(), kind, how })
            }
            None => Ok(runs.len()),
        }
    }

    /// Compares all calls, and says how many there were. A function that fails is made as small as possible first.
    fn compare(name: &str, cases: &[Case], set: usize) -> usize {
        let (called, registers) = SETS[set];
        let wrong = match check(&format!("{name}-{set}"), cases, registers) {
            Ok(count) => return count,
            Err(wrong) => wrong,
        };
        let case = &cases[wrong.case];
        let small = format!("{name}-{set}-small");
        let mut last = wrong.how;
        let mut fails = |body: &Body, args: &[u128]| {
            let signature = body.signature(body.signature.expect("the text has one"));
            let case = Case { what: String::new(), body: body.clone(), signature, args: vec![args.to_vec()] };
            match check(&small, &[case], registers) {
                Err(other) if other.kind == wrong.kind => {
                    last = other.how;
                    true
                }
                _ => false,
            }
        };
        let (body, args) = if fails(&case.body, &wrong.args) {
            shrink::shrink(&case.body, &wrong.args, fails)
        } else {
            (case.body.clone(), wrong.args)
        };
        panic!("{} with {called}: {last} for {args:x?} in\n{}", case.what, print(&body, &Numbered)) // ubs:ignore
    }

    fn some_args(signature: &SignatureData, random: &mut Random) -> Vec<u128> {
        let mut arg = |(ty, _): &(Type, Pass)| {
            let all = mask(ty.as_scalar().expect("a scalar"));
            let wide = (0..5).fold(0_u128, |all, _| all << 32 | random.below(1 << 32) as u128);
            all & match random.below(5) {
                0 => 0,
                1 => all,
                2 => all >> 1,
                3 => wide % 7,
                _ => wide,
            }
        };
        signature.params.iter().map(&mut arg).collect()
    }

    /// Blocks with several ways in, where each way has its values in other registers.
    #[test]
    fn random_flow_gives_the_results_of_the_interpreter() {
        let (first, rounds) = (number("FRC_SEED", 1), number("FRC_ROUNDS", 2000));
        let mut calls = 0;
        // Not too many at once, so that a file does not get too large.
        for (n, seeds) in seeds(first + rounds - 1).skip(first as usize - 1).collect::<Vec<_>>().chunks(500).enumerate()
        {
            let cases: Vec<_> = seeds
                .iter()
                .map(|seed| {
                    let (body, signature) = random::function(*seed);
                    let mut random = Random(seed.rotate_left(17) | 1);
                    let args = (0..3).map(|_| some_args(&signature, &mut random)).collect();
                    Case { what: format!("seed {seed:#x}"), body, signature, args }
                })
                .collect();
            for set in 0..SETS.len() {
                calls += compare(&format!("flow{first}"), &cases, set);
            }
            if n % 100 == 99 {
                println!("{calls} calls so far");
            }
        }
        // Few run too long for the interpreter.
        assert!(calls as u64 > rounds * 3 * SETS.len() as u64 * 9 / 10, "only {calls} calls");
    }

    /// Compares with each set of registers, and none of the calls may be left out.
    fn compare_all(name: &str, cases: &[Case]) {
        let calls = cases.iter().map(|case| case.args.len()).sum::<usize>();
        for set in 0..SETS.len() {
            assert_eq!(compare(name, cases, set), calls);
        }
    }

    fn compare_limits(name: &str, all: Vec<limits::One>) {
        let mut cases = Vec::new();
        for one in all {
            if let Err(flaw) = verify(&one.body) {
                panic!("{}: {flaw} in\n{}", one.what, print(&one.body, &Numbered)); // ubs:ignore - a test fails here
            }
            let mut case = Case { what: one.what, body: one.body, signature: one.signature, args: Vec::new() };
            // For the others, undefined behaviour is an error of the interpreter or of this test.
            case.args = one.args.into_iter().filter(|args| !one.is_partial || !is_undefined(&case, args)).collect();
            if case.args.is_empty() {
                assert!(case.what.ends_with("the last one 0x0"), "nothing is left of {}", case.what);
                continue;
            }
            cases.push(case);
        }
        for (n, cases) in cases.chunks(1000).enumerate() {
            compare_all(&format!("{name}-{n}"), cases);
        }
    }

    #[test]
    fn operations_on_two_integers_are_right_at_the_limits_of_each_width() {
        compare_limits("two-ints", limits::two_ints());
    }

    #[test]
    fn other_operations_on_integers_are_right_at_the_limits_of_each_width() {
        compare_limits("other-ints", limits::other_ints());
    }

    /// Whoever is called learns what the check compared and where it stands in the source. If the check holds, nothing has
    /// changed for what comes after it.
    #[test]
    fn checks_fail_exactly_when_they_should() {
        compare_limits("checks", limits::checks());
    }

    #[test]
    fn operations_on_floats_are_right_where_something_changes() {
        compare_limits("floats", limits::all_floats());
    }

    /// A value may be in the frame on one way into a loop, and only in a register on the other one.
    #[test]
    fn loops_with_two_ways_in_find_all_values_on_both() {
        let shapes = (1..=6).flat_map(|kept| (1..=12).map(move |busy| (kept, busy)));
        let cases: Vec<_> = shapes
            .map(|(kept, busy)| {
                let (body, signature) = shapes::two_ways_in(kept, busy);
                let args = (0..6).map(|n| vec![0x1234_5678_9abc_def1 + n, n % 2, n / 2 + 1]).collect();
                Case { what: format!("{kept} kept and {busy} others"), body, signature, args }
            })
            .collect();
        compare_all("two-ways-in", &cases);
    }

    /// When registers are few, an address is put aside while the others are made. After that it is nowhere again.
    #[test]
    fn addresses_that_go_on_several_ways_are_made_on_each() {
        let mut random = Random(0x0dd5_eed5_1234_5679);
        let shapes = (1..=6).flat_map(|count| (0..=8).map(move |busy| (count, busy)));
        let cases: Vec<_> = shapes
            .map(|(count, busy)| {
                let (body, signature) = shapes::addresses(count, busy);
                let mut args = vec![vec![0x1234_5678_9abc_def1, 0], vec![0x1234_5678_9abc_def1, 1]];
                args.iter_mut().for_each(|args| args.extend((0..count).map(|_| random.below(8) as u128)));
                Case { what: format!("{count} addresses and {busy} others"), body, signature, args }
            })
            .collect();
        compare_all("addresses", &cases);
    }

    /// The simplest cycle first: two registers that change places. Then longer ones, two at once, and so many values that
    /// most of them are in the frame.
    #[test]
    fn values_that_change_places_at_an_edge_all_arrive() {
        let mut orders: Vec<(Vec<Type>, Vec<usize>)> = vec![
            (vec![Type::I64; 2], vec![1, 0]),
            (vec![Type::F64; 2], vec![1, 0]),
            (vec![Type::I128; 2], vec![1, 0]),
            (vec![Type::I64; 3], vec![1, 2, 0]),
            (vec![Type::I64; 4], vec![1, 0, 3, 2]),
            // One of them goes to two places, and one is lost.
            (vec![Type::I64; 3], vec![1, 0, 0]),
            (vec![Type::I64, Type::F64, Type::I64, Type::F64], vec![2, 3, 0, 1]),
        ];
        let mut random = Random(0x1234_5678_9abc_def1);
        for count in 2..=16 {
            for ty in [Type::I64, Type::F64, Type::I128, Type::I8] {
                orders.push((vec![ty; count], (0..count).map(|n| (n + 1) % count).collect()));
                orders.push((vec![ty; count], (0..count).rev().collect()));
                orders.push((vec![ty; count], (0..count).map(|_| random.below(count)).collect()));
            }
            // Of each type, wherever it stands.
            let types: Vec<_> = (0..count).map(|_| random.one(&[Type::I32, Type::F64])).collect();
            let others = |n: usize| (0..count).filter(|m| types[*m] == types[n]).collect::<Vec<_>>();
            let order = (0..count).map(|n| random.one(&others(n))).collect();
            orders.push((types, order));
        }
        let cases: Vec<_> = orders
            .iter()
            .map(|(types, order)| {
                let (body, signature) = shapes::circle(types, order);
                let args = (1..8)
                    .map(|rounds| {
                        let mut args = some_args(&signature, &mut random);
                        // All of them differ, or a value in the wrong place would not be noticed.
                        for (n, (arg, ty)) in args.iter_mut().zip(types).enumerate() {
                            let all = mask(ty.as_scalar().expect("a scalar"));
                            *arg = (*arg & !0x1f | (n as u128 + 1)) & all;
                        }
                        *args.last_mut().expect("the number of rounds") = rounds;
                        args
                    })
                    .collect();
                Case { what: format!("{types:?} in the order {order:?}"), body, signature, args }
            })
            .collect();
        compare_all("circle", &cases);
    }
}
