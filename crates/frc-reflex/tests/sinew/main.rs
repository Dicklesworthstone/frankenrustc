//! The generator from Sinew to x86-64, compared with the interpreter: the same functions with the same arguments have to
//! give the same results, with all registers and with very few.
//!
//! `FRC_ROUNDS` sets how many random functions there are, `FRC_SEED` which one comes first.

#[cfg_attr(not(all(target_os = "linux", target_arch = "x86_64")), allow(dead_code))]
mod assembly;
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
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "../../../frc-sinew/tests/support/vectors.rs"]
mod vectors;
#[cfg_attr(not(all(target_os = "linux", target_arch = "x86_64")), allow(dead_code))]
#[path = "../../../frc-sinew/tests/support/world.rs"]
mod world;

use frc_export::StrId;
use frc_reflex::machine::{Distance, RelocationKind, Symbol};
use frc_reflex::sinew::{Code, Generator, Links};
use frc_sinew::assembly::Assembly;
use frc_sinew::ops::{Flags, Op};
use frc_sinew::*;

/// The links of a body lead to what has the same number in the world of the interpreter.
struct ToWorld<'b> {
    body: &'b Body,
    distance: Distance,
    of_threads: Distance,
}

impl Links for ToWorld<'_> {
    fn link(&self, link: Link) -> (Symbol, Distance) {
        (Symbol::Named(StrId(self.body.links[link.index()])), self.distance)
    }

    fn thread_local(&self, link: Link) -> (Symbol, Distance) {
        (self.link(link).0, self.of_threads)
    }

    fn abort(&self) -> Option<Symbol> {
        Some(Symbol::Named(StrId(world::ENDS)))
    }

    fn assembly(&self, link: Link) -> Option<&Assembly> {
        let n = self.body.links[link.index()].checked_sub(assembly::ASSEMBLY)?;
        assembly::TEXTS.get(n as usize).map(|text| &text.the)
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
    let of_threads = if registers.contains(&6) || registers.contains(&2) { Distance::Loaded } else { distance };
    let links = ToWorld { body, distance, of_threads };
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

/// Memory that is wanted soon. No result tells which instruction asked for it.
#[test]
fn memory_is_fetched_before_it_is_used() {
    let fetches = |what: u32, near: u32, registers: &[u8]| {
        let mut b = Builder::new(State::Concrete);
        let params = vec![(Type::ADDRESS, Pass::Plain)];
        let result = (Type::NOTHING, Pass::Plain);
        b.called_as(&SignatureData { convention: Convention::Rust, variadic: None, result, params }, false);
        let start = b.block(false);
        b.enter(start);
        let at = b.param(Type::ADDRESS);
        b.push(Op::Prefetch, Flags::NONE, Type::NOTHING, [at.0, what, near, 0]);
        b.give_back(None);
        let code = code(&mut Generator::default(), &b.finish(), registers);
        let start = code.bytes.windows(2).position(|two| two == [0x0f, 0x18]);
        start.map(|start| code.bytes[start + 2] >> 3 & 7)
    };
    for (_, registers) in SETS {
        for what in [0, 1] {
            let numbers = [0, 1, 2, 3].map(|near| fetches(what, near, registers));
            assert_eq!(numbers, [Some(0), Some(3), Some(2), Some(1)], "{registers:?}");
        }
        assert_eq!(fetches(2, 3, registers), None);
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod for_real {
    use std::os::unix::process::ExitStatusExt;
    use std::time::Duration;

    use frc_reflex::unwind::Action;
    use frc_sinew::interpret::memory::{Kind as MemoryKind, Numbers, Piece};
    use frc_sinew::interpret::{End, Machine, Stop, World};

    use super::support::{Random, seeds};
    use super::*;
    use crate::run::{FIXED_AT, GUARD_AT, How, Left, Run, Stack, Unit, failed, heard, run};
    use crate::world::{ALWAYS, CALLED, ENDS, FIXED, Few, PANICS, THROWS, known};
    use crate::{limits, shapes, shrink, vectors, world};

    /// A function, and what tells it apart from others in a message.
    struct Case {
        what: String,
        body: Body,
        signature: SignatureData,
        args: Vec<Vec<u128>>,
        /// What it can call: functions with the numbers from 1 on, and the signatures of those that only note what they
        /// get.
        others: Vec<Body>,
        called: Vec<SignatureData>,
        /// Which calls of those panic, as in [`Few::throws`].
        throws: u64,
    }

    impl Case {
        /// A function that calls nobody.
        fn alone(what: String, (body, signature): (Body, SignatureData), args: Vec<Vec<u128>>) -> Case {
            Case { what, body, signature, args, others: Vec::new(), called: Vec::new(), throws: 0 }
        }

        fn bodies(&self) -> impl Iterator<Item = &Body> {
            std::iter::once(&self.body).chain(&self.others)
        }

        fn machine(&self) -> Machine<Few> {
            let mut machine = world::machine(self.bodies().cloned(), Numbers::Visible);
            machine.world.called = self.called.clone();
            machine.world.throws = self.throws;
            machine.world.last = Some(ENDS);
            machine.world.assembly = Some(assembly::carry_out);
            machine
        }
    }

    /// A call that does not do what the interpreter says.
    struct Wrong {
        case: usize,
        args: Vec<u128>,
        /// The same for all functions that fail for the same reason, as far as anybody can tell.
        kind: String,
        how: String,
    }

    /// What becomes of a call.
    #[derive(Clone, PartialEq, Eq, Debug)]
    enum Outcome {
        Returned(Vec<u128>),
        /// A panic has left the function.
        Unwound,
        /// A panic went where none may go, so the program ends.
        Ended,
        /// Only the unwinder of the test says this, and it is always wrong.
        Lost,
    }

    #[derive(PartialEq, Eq, Debug)]
    struct Expected {
        outcome: Outcome,
        /// The arguments that the last failed check gave to its function.
        panic: Option<Vec<u64>>,
        /// What others got from it, added up, and how often one of them was called.
        sum: u64,
        count: u64,
    }

    /// Why a case is good for nothing: in a few words, and with everything that is known.
    struct Useless {
        kind: String,
        how: String,
    }

    impl From<String> for Useless {
        fn from(how: String) -> Self {
            Useless { kind: how.clone(), how }
        }
    }

    impl From<&str> for Useless {
        fn from(how: &str) -> Self {
            how.to_owned().into()
        }
    }

    /// What the interpreter says, or nothing if it takes too long.
    fn expected(case: &Case, args: &[u128]) -> std::result::Result<Option<Expected>, Useless> {
        let result = interpreted(case, args, 0)?;
        // With everything elsewhere in memory. The code runs at other addresses as well.
        let other = interpreted(case, args, 0x1230)?;
        if other != result {
            let kind = "a result that depends on where memory is".to_owned();
            let how = format!("{kind}: {result:x?} or {other:x?}");
            return Err(Useless { kind, how });
        }
        Ok(result)
    }

    /// What the function of the last failed check got, with the addresses that the generated program has.
    fn last_panic(machine: &mut Machine<Few>) -> std::result::Result<Option<Vec<u64>>, String> {
        let last = machine.world.noted.iter().rev().find(|(function, _)| *function == PANICS);
        let Some((_, args)) = last.cloned() else { return Ok(None) };
        let fixed = machine.world.address(0, FIXED, &mut machine.memory).map_err(|stop| format!("{stop:?}"))?;
        let number = |arg: &Piece| {
            let at = arg.as_address().map_err(|error| error.to_string())?;
            Ok(if at.object == fixed.object { FIXED_AT + (at.number - fixed.number) } else { at.number })
        };
        args.iter().map(number).collect::<std::result::Result<_, _>>().map(Some)
    }

    fn interpreted(case: &Case, args: &[u128], before: u64) -> std::result::Result<Option<Expected>, Useless> {
        let mut machine = case.machine();
        machine.memory.allocate(before, 16, MemoryKind::Static).map_err(|error| error.to_string())?;
        let pieces: Vec<_> = args.iter().map(|arg| Piece::number(*arg)).collect();
        let outcome = match machine.run(0, &pieces) {
            Ok(End::Returned(pieces)) => Outcome::Returned(match address_of_result(&case.signature) {
                Some(n) => vec![args[n]],
                None => numbers(&case.signature, &pieces)?,
            }),
            Ok(End::Unwound(_)) => Outcome::Unwound,
            Err(failure) if failure.stop == Stop::Aborted => Outcome::Ended,
            Err(failure) if failure.stop == Stop::TooLong => return Ok(None),
            Err(failure) => {
                let (kind, how) = (format!("{:?}", failure.stop), format!("the interpreter says {failure:?}"));
                return Err(Useless { kind, how });
            }
        };
        let panic = last_panic(&mut machine)?;
        let mut sum = 0;
        for (function, args) in &machine.world.noted {
            sum = match known(*function) {
                Some((signature, _)) => heard(sum, &case.called[signature], args)?,
                None => failed(sum),
            };
        }
        Ok(Some(Expected { outcome, panic, sum, count: machine.world.noted.len() as u64 }))
    }

    /// Which argument is the address where a C function puts its result. It gives that back.
    fn address_of_result(signature: &SignatureData) -> Option<usize> {
        let at = signature.params.iter().position(|(_, pass)| *pass == Pass::Result); // ubs:ignore - no secret
        at.filter(|_| signature.convention == Convention::C)
    }

    /// The parts of a result as numbers.
    fn numbers(signature: &SignatureData, pieces: &[Piece]) -> std::result::Result<Vec<u128>, String> {
        let ty = signature.result.0;
        let of = |n: usize| match ty.kind() {
            Kind::Tuple { .. } => ty.part(n as u32).and_then(Type::bytes),
            _ => ty.bytes(),
        };
        let number = |(n, piece): (usize, &Piece)| {
            let bytes = of(n).ok_or("a result without a size")?;
            piece.as_number(bytes).map_err(|_| "a result without a value".to_owned())
        };
        pieces.iter().enumerate().map(number).collect()
    }

    /// Whether the interpreter says that a call has undefined behaviour.
    fn is_undefined(case: &Case, args: &[u128]) -> bool {
        let args: Vec<_> = args.iter().map(|arg| Piece::number(*arg)).collect();
        let end = case.machine().run(0, &args);
        matches!(end, Err(failure) if failure.stop.is_undefined())
    }

    /// The parts of the result as the registers hold them.
    fn found(signature: &SignatureData, left: &Left) -> Vec<u128> {
        let (ty, pass) = signature.result;
        let ty = if address_of_result(signature).is_some() { Type::ADDRESS } else { ty };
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
        let mut units = Vec::new();
        // Which case each run is of, with its arguments and its result.
        let (mut runs, mut wanted) = (Vec::new(), Vec::new());
        for (n, case) in cases.iter().enumerate() {
            let wrong = |kind: &str, args: &[u128], how| {
                Err(Wrong { case: n, args: args.to_vec(), kind: kind.to_owned(), how })
            };
            let mut codes = Vec::new();
            for body in case.bodies() {
                match try_code(&mut generator, body, registers) {
                    Ok(code) => codes.push(code),
                    Err(why) => return wrong(why.0, &case.args[0], format!("no code: {}", why.0)),
                }
            }
            units.push(Unit { codes, called: &case.called });
            for args in &case.args {
                match expected(case, args) {
                    Ok(Some(result)) => {
                        // The same as when this case is alone.
                        let mut random = Random(0x5555_1234_9876_5431);
                        let word = || random.below(1 << 32) as u64 | (random.below(1 << 32) as u64) << 32;
                        runs.push(Run { throws: case.throws, ..Run::new(n, &case.signature, args, word) });
                        wanted.push((n, args, result));
                    }
                    Ok(None) => {}
                    Err(why) => return wrong(&why.kind, args, why.how),
                }
            }
        }
        // The interpreter stops after 100,000 steps, so one function alone is done in less than a millisecond. While one
        // that never ends is made small, hundreds of programs run until they are stopped.
        let limit = Duration::from_millis(if cases.len() == 1 { 250 } else { 20_000 });
        let (left, end) = match run(name, &units, &runs, Stack::Large, limit) {
            Ok(left) => (left, None),
            Err((left, end)) => (left, Some(end)),
        };
        for ((one, left), &(case, args, ref result)) in runs.iter().zip(&left).zip(&wanted) {
            let is_kept = left.kept == one.kept && left.moved == 0;
            let (outcome, is_kept) = match left.how {
                How::Returned => (Outcome::Returned(found(&cases[case].signature, left)), is_kept),
                How::Unwound => (Outcome::Unwound, is_kept),
                How::Ended => (Outcome::Ended, true),
                How::Lost => (Outcome::Lost, true),
            };
            // Three registers may have arguments, and the interpreter knows how many do.
            let panic = result.panic.as_ref().map(|args| left.panic[..args.len()].to_vec());
            let found = Expected { outcome, panic, sum: left.sum, count: left.count };
            if found != *result || !is_kept {
                let how = format!("not {result:x?}, but {found:x?}, from {one:x?} to {left:x?}");
                // First of all, others got something else.
                let is_heard = (left.sum, left.count) == (result.sum, result.count);
                let kind = if is_heard { "another result" } else { "another call" };
                return Err(Wrong { case, args: args.clone(), kind: kind.to_owned(), how });
            }
        }
        match end {
            Some(end) => {
                let (case, args, _) = &wanted[left.len().min(wanted.len() - 1)];
                let (kind, how) = match end {
                    Some(end) => ("a crash", format!("it ended with {end:?}")),
                    None => ("no end", format!("it did not end within {limit:?}")),
                };
                Err(Wrong { case: *case, args: args.to_vec(), kind: kind.to_owned(), how })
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
        let mut fails = |bodies: &[Body], args: &[u128]| {
            let [body, others @ ..] = bodies else { return false };
            let signature = body.signature(body.signature.expect("the text has one"));
            // An address as the result would always depend on where memory is, whatever was wrong before.
            let gives_address = |of: &SignatureData| matches!(of.result.0, Type::ADDRESS);
            if gives_address(&signature) && !gives_address(&case.signature) {
                return false;
            }
            // The driver only looks at the first half of a register for floats.
            if signature.result.0.lanes().is_some() {
                return false;
            }
            let mut small_case = Case::alone(String::new(), (body.clone(), signature), vec![args.to_vec()]);
            small_case.others = others.to_vec();
            small_case.called = case.called.clone();
            small_case.throws = case.throws;
            match check(&small, &[small_case], registers) {
                Err(other) if other.kind == wrong.kind => {
                    last = other.how;
                    true
                }
                _ => false,
            }
        };
        let (mut bodies, mut args) = (case.bodies().cloned().collect::<Vec<_>>(), wrong.args);
        if fails(&bodies, &args) {
            // One that is smaller may let another one become smaller as well.
            for n in (0..bodies.len()).cycle().take(2 * bodies.len()) {
                let with = |body: &Body| {
                    let mut all = bodies.clone();
                    all[n] = body.clone();
                    all
                };
                if n == 0 {
                    let (body, fewer) = shrink::shrink(&bodies[0], &args, |body, args| fails(&with(body), args));
                    (bodies[0], args) = (body, fewer);
                } else {
                    // Its arguments come from its callers.
                    let signature = bodies[n].signature(bodies[n].signature.expect("every body here has one"));
                    let none = vec![0; signature.params.len()];
                    bodies[n] = shrink::shrink(&bodies[n], &none, |body, _| fails(&with(body), &args)).0;
                }
            }
        }
        let is_linked = |number: u32| bodies.iter().any(|body| body.links.contains(&number));
        let mut text = print(&bodies[0], &Numbered);
        for (n, other) in (1..).zip(&bodies[1..]).filter(|(n, _)| is_linked(*n)) {
            text += &format!("\nfunction {n}:\n{}", print(other, &Numbered));
        }
        for first in [CALLED, THROWS, ALWAYS] {
            for (n, signature) in (first..).zip(&case.called).filter(|(n, _)| is_linked(*n)) {
                text += &format!("\nfunction {n} has {signature:?}");
            }
        }
        text += &format!("\nthe calls that panic are {:#x}", case.throws);
        panic!("{} with {called}: {last} for {args:x?} in\n{text}", case.what) // ubs:ignore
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
        compare_random("flow", 2000, |seed| Case::alone(String::new(), random::function(seed), Vec::new()));
    }

    /// Functions that call each other, and others of which nobody knows more than the signature: with arguments of all
    /// kinds, in registers and on the stack. Some calls panic, and find everything in the cleanups that they need there.
    #[test]
    fn random_calls_give_the_results_of_the_interpreter() {
        compare_random("calls", 1000, |seed| {
            let random::Program { mut bodies, called, throws } = random::program(seed);
            let others = bodies.split_off(1).into_iter().map(|(body, _)| body).collect();
            Case { others, called, throws, ..Case::alone(String::new(), bodies.remove(0), Vec::new()) }
        });
    }

    /// Vectors of all sizes: with the instructions that the processor has, and lane by lane.
    #[test]
    fn random_functions_with_vectors_give_the_results_of_the_interpreter() {
        compare_random("vectors", 1000, |seed| {
            Case::alone(String::new(), (vectors::vectors(seed), vectors::signature()), Vec::new())
        });
    }

    /// Compares random functions, each one with three lists of arguments.
    fn compare_random(name: &str, rounds: u64, make: impl Fn(u64) -> Case) {
        let (first, rounds) = (number("FRC_SEED", 1), number("FRC_ROUNDS", rounds));
        let mut calls = 0;
        // Not too many at once, so that a file does not get too large.
        for (n, seeds) in seeds(first + rounds - 1).skip(first as usize - 1).collect::<Vec<_>>().chunks(500).enumerate()
        {
            let cases: Vec<_> = seeds
                .iter()
                .map(|seed| {
                    let mut random = Random(seed.rotate_left(17) | 1);
                    let mut case = make(*seed);
                    case.what = format!("seed {seed:#x}");
                    case.args = (0..3).map(|_| some_args(&case.signature, &mut random)).collect();
                    case
                })
                .collect();
            for set in 0..SETS.len() {
                calls += compare(&format!("{name}{first}"), &cases, set);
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
            let mut case = Case::alone(one.what, (one.body, one.signature), Vec::new());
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

    /// What was there before, what is there afterwards, and nothing beside it. That nobody comes in between, one thread
    /// alone cannot show. For that, `tests/agree.rs` of Igor runs a program with several.
    #[test]
    fn small_atomic_operations_give_the_old_value_and_leave_the_new_one() {
        compare_limits("small-atomics", limits::atomics(&[Type::I8, Type::I16]));
    }

    #[test]
    fn large_atomic_operations_give_the_old_value_and_leave_the_new_one() {
        compare_limits("large-atomics", limits::atomics(&[Type::I32, Type::I64, Type::ADDRESS]));
    }

    #[test]
    fn each_lane_has_one_bit_and_nothing_is_above_them() {
        compare_limits("lane-bits", limits::bits_of_lanes());
    }

    #[test]
    fn operations_on_floats_are_right_where_something_changes() {
        compare_limits("floats", limits::all_floats());
    }

    /// Each number is looked for, and what differs from it in one bit. For 128 bits some differ in one half only.
    #[test]
    fn switches_find_every_number_and_no_other_one() {
        let halves = [0, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff_8000_0000, 0x1234_5678_9abc_def0, u64::MAX];
        let pairs = halves.iter().flat_map(|low| halves.map(|high| u128::from(*low) | u128::from(high) << 64));
        let pairs: Vec<_> = pairs.collect();
        let mut cases = Vec::new();
        for (ty, bits) in [(Type::I8, 8), (Type::I16, 16), (Type::I32, 32), (Type::I64, 64), (Type::I128, 128)] {
            let mask = u128::MAX >> (128 - bits);
            let mut all: Vec<_> = pairs.iter().map(|number| number & mask).collect();
            all.sort_unstable();
            all.dedup();
            // Each number is once first, where only the others can hide a mistake, and once last.
            for few in [1, 2, 5, all.len()] {
                for numbers in all.chunks(few) {
                    let near = |number: &u128| (0..bits).step_by(7).map(|bit| number ^ 1 << bit).collect::<Vec<_>>();
                    let args = numbers.iter().flat_map(|number| [vec![*number], near(number)].concat());
                    let args = args.chain([0, mask]).map(|number| vec![number, 0x1234_5678_9abc_def1]).collect();
                    cases.push(Case::alone(format!("{ty:?} is one of {numbers:x?}"), shapes::which(ty, numbers), args));
                }
            }
        }
        compare_all("switches", &cases);
    }

    /// Its operands are where it wants them, its results arrive, and all other values are still there. What it changes in
    /// memory is seen behind it.
    #[test]
    fn assembly_gets_its_operands_and_destroys_no_other_value() {
        let mut random = Random(0x1234_5678_9abc_def1);
        let mut cases = Vec::new();
        for n in 0..assembly::TEXTS.len() {
            for busy in 0..=16 {
                for is_same in [false, true] {
                    let (body, signature) = shapes::assembly(n, busy, is_same);
                    let args = (0..5).map(|_| some_args(&signature, &mut random)).collect();
                    let how = if is_same { "the same" } else { "other" };
                    cases.push(Case::alone(
                        format!("text {n} of {how} values with {busy} more"),
                        (body, signature),
                        args,
                    ));
                }
            }
        }
        compare_all("assembly", &cases);
    }

    /// A value may be in the frame on one way into a loop, and only in a register on the other one.
    #[test]
    fn loops_with_two_ways_in_find_all_values_on_both() {
        let shapes = (1..=6).flat_map(|kept| (1..=12).map(move |busy| (kept, busy)));
        let cases: Vec<_> = shapes
            .map(|(kept, busy)| {
                let args = (0..6).map(|n| vec![0x1234_5678_9abc_def1 + n, n % 2, n / 2 + 1]).collect();
                Case::alone(format!("{kept} kept and {busy} others"), shapes::two_ways_in(kept, busy), args)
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
                let mut args = vec![vec![0x1234_5678_9abc_def1, 0], vec![0x1234_5678_9abc_def1, 1]];
                args.iter_mut().for_each(|args| args.extend((0..count).map(|_| random.below(8) as u128)));
                Case::alone(format!("{count} addresses and {busy} others"), shapes::addresses(count, busy), args)
            })
            .collect();
        compare_all("addresses", &cases);
    }

    /// So that both ways to write a copy have each remainder.
    fn sizes() -> impl Iterator<Item = u32> {
        (1..=180).chain([255, 256, 257, 511, 1000])
    }

    /// The callee gets every byte, and all other arguments are where they belong.
    #[test]
    fn copies_on_the_stack_arrive_whole() {
        let sizes = sizes().flat_map(|size| [(size, 8, 5), (size, 16, 7), (size, 1, 0)]);
        // The stack has to be at a multiple of the alignment as well, and the driver leaves it at one of 16.
        let far = [32, 64, 128, 4096].into_iter().flat_map(|align| [(8, align, 9), (align, align, 0), (200, align, 7)]);
        let cases: Vec<_> = sizes
            .chain(far)
            .map(|(size, align, ahead)| {
                let (body, signature, called) = shapes::copy(size, align, ahead, false);
                let what = format!("{size} bytes aligned to {align} behind {ahead} others");
                Case { called: vec![called], ..Case::alone(what, (body, signature), vec![Vec::new()]) }
            })
            .collect();
        compare_all("copies", &cases);
    }

    /// A frame is only at a multiple of 16. In one with several places, another distance would write into a neighbour.
    #[test]
    fn a_slot_can_need_more_than_the_frame_has() {
        let aligns = [8, 16, 32, 64, 128, 4096];
        let shapes = aligns.into_iter().flat_map(|align| [8, 64, 4096].map(|size| (size, align)));
        let cases: Vec<_> = shapes
            .map(|(size, align)| {
                let what = format!("a slot of {size} bytes aligned to {align}");
                Case::alone(what, shapes::aligned_slot(size, align), vec![vec![1], vec![!0 >> 64]])
            })
            .collect();
        compare_all("aligned-slots", &cases);
    }

    /// Nobody knows what comes behind the last byte. Here nobody may read it.
    #[test]
    fn copies_on_the_stack_read_no_byte_too_many() {
        let mut generator = Generator::default();
        let mut calleds = Vec::new();
        let (mut codes, mut runs, mut sums) = (Vec::new(), Vec::new(), Vec::new());
        for (n, size) in sizes().enumerate() {
            let (body, signature, called) = shapes::copy(size, 8, n % 8, true);
            codes.push(code(&mut generator, &body, &[]));
            runs.push(Run::new(n, &signature, &[u128::from(GUARD_AT) - u128::from(size)], || 0));
            // There are only zeros. The numbers beside them are those of the same function with a slot.
            let (body, signature, _) = shapes::copy(size, 8, n % 8, false);
            let mut machine = world::machine([body], Numbers::Visible);
            machine.world.called = vec![called.clone()];
            assert!(machine.run(0, &[]).is_ok(), "{signature:?}");
            let (_, mut args) = machine.world.noted.pop().expect("a call");
            args[n % 8..][..size.div_ceil(8) as usize].fill(Piece::number(0));
            sums.push(heard(0, &called, &args).expect("numbers"));
            calleds.push([called]);
        }
        let units: Vec<_> =
            codes.into_iter().zip(&calleds).map(|(code, called)| Unit { codes: vec![code], called }).collect();
        match run("no-byte-too-many", &units, &runs, Stack::Large, Duration::from_secs(20)) {
            Ok(left) => assert!(left.iter().map(|left| left.sum).eq(sums), "another call"),
            Err((left, end)) => panic!("after {} calls: {end:?}", left.len()), // ubs:ignore - a test fails here
        }
    }

    /// Whether the size is known or not, whether the bytes overlap or not, and no byte beside them changes.
    #[test]
    fn operations_on_memory_take_their_bytes_and_no_others() {
        let mut all = Vec::new();
        for size in (0..=136).chain([200, 257]) {
            let mut add = |op, to, from, changed| {
                for is_known in [true, false] {
                    all.push(shapes::Bytes { op, size, is_known, to, from, changed });
                }
            };
            add(Op::Copy, 1, size + 3, None);
            add(Op::Copy, size + 2, 1, None);
            add(Op::Move, 1, 4, None);
            add(Op::Move, 4, 1, None);
            add(Op::Fill, 1, 0, None);
            add(Op::Fill, 1, 0xa5, None);
            add(Op::CompareBytes, 1, 252, None);
            // Behind the last byte, at it, and at the first one, which is more or less than the other.
            add(Op::CompareBytes, 1, 252, Some(252 + size));
            add(Op::CompareBytes, 1, 252, Some(251 + size));
            add(Op::CompareBytes, 1, 252, Some(1));
        }
        let case = |one: &shapes::Bytes| {
            Case::alone(format!("{one:?}"), shapes::memory(*one), vec![vec![u128::from(one.size)]])
        };
        for (n, some) in all.chunks(700).enumerate() {
            compare_all(&format!("memory-{n}"), &some.iter().map(case).collect::<Vec<_>>());
        }
    }

    /// Nobody may touch what lies behind these bytes.
    #[test]
    fn operations_on_memory_do_not_touch_what_lies_behind() {
        let mut generator = Generator::default();
        let (mut codes, mut runs) = (Vec::new(), Vec::new());
        for size in (1..=136).chain([200, 257]) {
            for (op, writes) in
                [(Op::Copy, false), (Op::Copy, true), (Op::Move, false), (Op::Move, true), (Op::Fill, true)]
            {
                let (body, signature) = shapes::memory_there(op, size, writes);
                runs.push(Run::new(codes.len(), &signature, &[u128::from(GUARD_AT) - u128::from(size)], || 0));
                codes.push(code(&mut generator, &body, &[]));
            }
        }
        let count = runs.len();
        let units: Vec<_> = codes.into_iter().map(|code| Unit { codes: vec![code], called: &[] }).collect();
        match run("memory-behind", &units, &runs, Stack::Large, Duration::from_secs(20)) {
            Ok(left) => assert_eq!(left.len(), count),
            Err((left, end)) => panic!("after {} calls: {end:?}", left.len()), // ubs:ignore - a test fails here
        }
    }

    /// Whichever of the calls panics, the cleanup has every value, wherever that was at the time.
    #[test]
    fn a_panic_at_every_call_finds_every_value() {
        const CALLS: usize = 5;
        let shapes = (0..=20).flat_map(|busy| (0..=CALLS).map(move |call| (busy, call)));
        let cases: Vec<_> = shapes
            .map(|(busy, call)| {
                let (body, signature, called) = shapes::panics(busy, CALLS);
                let args = vec![vec![0x1234_5678_9abc_def1], vec![0xfedc_ba98_7654_3210]];
                let what = format!("{busy} values and a panic in call {call} of {CALLS}");
                // The last time, there is no panic.
                let throws = if call < CALLS { 1 << (63 - call) } else { 0 };
                Case { called, throws, ..Case::alone(what, (body, signature), args) }
            })
            .collect();
        compare_all("panics", &cases);
    }

    /// No result takes the registers of these values, and an address is made before the call, since what it is made of
    /// may be nowhere after it.
    #[test]
    fn what_only_a_panic_needs_is_still_there() {
        let all = [shapes::Panics::Check, shapes::Panics::Call, shapes::Panics::Caught];
        let shapes = all.into_iter().flat_map(|panics| (0..18).map(move |n| (panics, n / 2, n % 2 != 0)));
        let cases: Vec<_> = shapes
            .flat_map(|(panics, busy, again)| {
                let (body, signature, called) = shapes::last_use(panics, busy, again);
                if let Err(flaw) = verify(&body) {
                    panic!("{panics:?}: {flaw} in\n{}", print(&body, &Numbered)); // ubs:ignore - a test fails here
                }
                // The first sum fits, and the second one does not.
                let args = [1, 1 << 60].map(|number| vec![0x1234_5678_9abc_def1, number, 0x7654_3210_0ff0]).to_vec();
                [0, 1 << 63].map(|throws| {
                    let what = format!("{panics:?} with {busy} others, again: {again}, and the panics {throws:#x}");
                    let (called, alone) = (called.clone(), (body.clone(), signature.clone()));
                    Case { called, throws, ..Case::alone(what, alone, args.clone()) }
                })
            })
            .collect();
        compare_all("last-use", &cases);
    }

    /// The real unwinder first looks for somebody who ends a panic, and only then cleans up. The one here does not, so it
    /// would not notice the difference between a cleanup and the end of the program.
    #[test]
    fn a_landing_pad_says_what_it_is_for() {
        let code = code(&mut Generator::default(), &shapes::all_kinds(), &[]);
        let found: Vec<_> = code.calls.iter().map(|call| call.pad.map(|(_, action)| action)).collect();
        let (cleans, catches, stops) = (Some(Action::Cleans), Some(Action::Catches), Some(Action::Stops));
        // The third is a call that no panic leaves. The search for a handler still comes through it. Apart from what runs
        // without a panic are the call of the handler, the cleanup, and then two calls in one entry: the panic goes on,
        // and the program ends.
        assert_eq!(found, [None, catches, None, cleans, stops, None, stops, None]);
        assert!(code.calls.is_sorted_by(|one, other| one.end <= other.start), "{:?}", code.calls);
        // Nothing goes on behind the function that ends the program.
        let ends = Symbol::Named(StrId(world::ENDS));
        let calls = code.relocations.iter().filter(|call| call.kind == RelocationKind::X64Call && call.to != ends);
        for call in calls.map(|call| call.at) {
            let is_named = code.calls.iter().any(|entry| entry.start <= call && call < entry.end);
            assert!(is_named, "the table does not name the call at {call}: {:?}", code.calls);
        }
    }

    /// A C function returns the address of a result in memory, whatever it did in between.
    #[test]
    fn c_functions_give_back_the_address_of_their_result() {
        let cases: Vec<_> = (0..=9)
            .map(|busy| {
                let (body, signature, called) = shapes::result_in_memory(busy);
                let args = [0, 1].map(|way| vec![0x7654_3210_0ff0, 0x1234_5678_9abc_def1, way]).to_vec();
                Case { called: vec![called], ..Case::alone(format!("{busy} others"), (body, signature), args) }
            })
            .collect();
        compare_all("result-in-memory", &cases);
    }

    /// If a function needs more than a page of the stack, it touches each one on its way down, so that it finds the page
    /// that nobody may touch, and does not write to whatever lies behind that.
    #[test]
    fn large_frames_do_not_step_over_the_guard_page() {
        // One with 7000 bytes begins and ends beyond the guard page, although it is smaller than two pages.
        let sizes = [16, 1000, 4000, 4064, 4080, 4096, 4112, 5000, 7000, 8176, 8192, 8208, 12_000, 100_000, 200_000];
        let from_end_to_end = |size: &u32| {
            let (what, args) = (format!("a slot of {size} bytes"), vec![vec![1], vec![!0 >> 64]]);
            Case::alone(what, shapes::large_frame(*size, (size - 8) / 8), args)
        };
        compare_all("large-frames", &sizes.iter().map(from_end_to_end).collect::<Vec<_>>());

        let mut generator = Generator::default();
        let mut has_room =
            |name: &str, body: &Body, signature: &SignatureData, called: &[SignatureData], stack: u64| {
                let units = [Unit { codes: vec![code(&mut generator, body, &[])], called }];
                let args: &[u128] = if signature.params.is_empty() { &[] } else { &[1] };
                let runs = [Run::new(0, signature, args, || 0)];
                match run(&format!("small-stack-{name}"), &units, &runs, Stack::Small(stack), Duration::from_secs(5)) {
                    Ok(_) => true,
                    Err((_, Some(end))) if end.signal() == Some(11) => false,
                    Err((_, end)) => panic!("{name} ended with {end:?}"), // ubs:ignore - a test fails here
                }
            };
        for size in sizes {
            // Only the lowest addresses, which may lie behind the guard page.
            let (body, signature) = shapes::large_frame(size, 8.min((size - 8) / 8));
            // The small stack has room for the first two.
            assert_eq!(has_room(&format!("frame-{size}"), &body, &signature, &[], 2048), size <= 1000, "{size} bytes");
        }
        // The stack pointer goes down to a multiple of what an argument needs. That can lie behind the guard page as well.
        let (body, signature, called) = shapes::copy(8, 1 << 15, 0, false);
        for (stack, is_enough) in [(5 * 4096, false), (12 * 4096, true)] {
            let name = format!("argument-{stack}");
            assert_eq!(has_room(&name, &body, &signature, std::slice::from_ref(&called), stack), is_enough, "{name}");
        }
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
                Case::alone(format!("{types:?} in the order {order:?}"), (body, signature), args)
            })
            .collect();
        compare_all("circle", &cases);
    }
}
