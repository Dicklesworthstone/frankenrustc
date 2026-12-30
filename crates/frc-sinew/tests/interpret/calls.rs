//! Functions that call each other, panics on their way through them, and programs without an end.

use frc_sinew::interpret::memory::{Error, Kind, Numbers, Piece};
use frc_sinew::interpret::{End, Machine, Stop, World};
use frc_sinew::*;

use crate::read;
use crate::world::{EXCEPTION, FIXED, Few, LIMITS, NOTES, PANICS, ROOM, machine};

fn with(bodies: &[&str]) -> Machine<Few> {
    machine(bodies.iter().map(|text| read(text)), Numbers::Visible)
}

fn numbers<const N: usize>(numbers: [u128; N]) -> Vec<Piece> {
    numbers.map(Piece::number).to_vec()
}

fn returns<const N: usize>(result: [u128; N]) -> Result<End, interpret::Failure> {
    Ok(End::Returned(numbers(result)))
}

/// What the functions without a body got, if those are numbers.
fn noted(machine: &Machine<Few>) -> Vec<(u32, Vec<u128>)> {
    let number = |piece: &Piece| piece.as_number(8).expect("a number");
    machine.world.noted.iter().map(|(to, args)| (*to, args.iter().map(number).collect())).collect()
}

const FACTORIAL: &str = "concrete links \"0\" signature rust(i64) -> i64
    b0: v0: i64 = param 0 v1: i64 = const 0 v2: bool = eq v0 v1 branch v2 b1() b2()
    b1: v4: i64 = const 1 return v4
    b2: v6: i64 = const 1 v7: i64 = sub v0 v6 v8: i64 = call.leaves l0 (v7) rust(i64) -> i64 - v9: i64 = mul v0 v8 return v9";

#[test]
fn a_function_calls_itself() {
    let mut machine = with(&[FACTORIAL]);
    assert_eq!(machine.run(0, &numbers([20])), returns([2_432_902_008_176_640_000]));
    assert_eq!(machine.run(0, &numbers([0])), returns([1]));
}

/// The arguments of the edge are all taken before the first one is written.
#[test]
fn a_loop_changes_its_values_at_once() {
    let fibonacci = "concrete signature rust(i64) -> i64
        b0: v0: i64 = param 0 v1: i64 = const 0 v2: i64 = const 1 jump b1(v0 v1 v2)
        b1: v4: i64 = param 0 v5: i64 = param 1 v6: i64 = param 2 v7: bool = eq v4 v1 branch v7 b2() b3()
        b2: return v5
        b3: v10: i64 = sub v4 v2 v11: i64 = add v5 v6 jump b1(v10 v6 v11)";
    let swaps = "concrete signature rust(i64, i64, i64) -> i64
        b0: v0: i64 = param 0 v1: i64 = param 1 v2: i64 = param 2 v3: i64 = const 0 v4: i64 = const 1 jump b1(v0 v1 v2)
        b1: v6: i64 = param 0 v7: i64 = param 1 v8: i64 = param 2 v9: bool = eq v6 v3 branch v9 b2() b3()
        b2: return v7
        b3: v12: i64 = sub v6 v4 jump b1(v12 v8 v7)";
    let mut machine = with(&[fibonacci, swaps]);
    assert_eq!(machine.run(0, &numbers([90])), returns([2_880_067_194_370_816_120]));
    assert_eq!(machine.run(1, &numbers([4, 10, 20])), returns([10]));
    assert_eq!(machine.run(1, &numbers([5, 10, 20])), returns([20]));
}

#[test]
fn a_program_without_an_end_is_stopped() {
    let recursion = "concrete links \"0\" signature rust(i64) -> i64
        b0: v0: i64 = param 0 v1: i64 = call.leaves l0 (v0) rust(i64) -> i64 - return v1";
    let endless = "concrete signature rust() -> nothing b0: jump b1() b1: jump b1()";
    // The frame is gone before the next call, so this can go on for as long as there are steps.
    let tail = "concrete links \"2\" signature rust(i64) -> i64
        b0: v0: i64 = param 0 v1: i64 = const 0 v2: bool = eq v0 v1 branch v2 b1() b2()
        b1: return v0 b2: v5: i64 = const 1 v6: i64 = sub v0 v5 tail_call l0 (v6) rust(i64) -> i64";
    let room = "concrete links \"3\" signature rust() -> nothing slot s0 nothing 100000 8
        b0: v0: address = slot s0 +0 call.leaves l0 () rust() -> nothing - return -";
    let mut machine = with(&[recursion, endless, tail, room, &FACTORIAL.replace("\"0\"", "\"4\"")]);

    let failure = machine.run(0, &numbers([1])).unwrap_err();
    assert_eq!(failure.stop, Stop::TooDeep);
    assert_eq!(failure.calls, [(0, Value(1)); 64]);

    let before = machine.steps();
    let failure = machine.run(1, &[]).unwrap_err();
    assert_eq!((failure.stop, failure.calls), (Stop::TooLong, vec![(1, Value(1))]));
    assert_eq!(machine.steps() - before, LIMITS.steps);

    assert_eq!(machine.run(2, &numbers([1000])), returns([0]));
    assert_eq!(machine.run(2, &numbers([1_000_000])).unwrap_err().stop, Stop::TooLong);

    // The room of all frames together is limited too, and it comes back.
    for _ in 0..3 {
        assert_eq!(machine.run(3, &[]).unwrap_err().stop, Stop::Memory(Error::TooMuch));
    }
    // Whatever stopped it, the machine is as good as new.
    assert_eq!(machine.run(4, &numbers([5])), returns([120]));
}

/// What a failed check hands on, and from where.
#[test]
fn a_failed_check_says_what_was_wrong() {
    let checks = [
        ("v3: bool = const 0 check.leaves v3 panic(l0 l1 5) -", vec![]),
        ("check.leaves.not v2 panic(l0 l1 5) -", vec![]),
        ("check_index.leaves v1 v0 panic(l0 l1 5) -", vec![200, 100]),
        ("check_index.leaves v0 v0 panic(l0 l1 5) -", vec![100, 100]),
        ("v3: address = const 100 v4: i64 = const 8 check_aligned.leaves v3 v4 panic(l0 l1 5) -", vec![8, 100]),
        ("v3: i8 = const 200 v4: i8 = check_add.leaves v3 v3 panic(l0 l1 5) -", vec![]),
        ("v3: i8 = const 100 v4: i8 = check_add.signed.leaves v3 v3 panic(l0 l1 5) -", vec![]),
        ("v3: i64 = check_sub.leaves v0 v1 panic(l0 l1 5) -", vec![]),
        ("v3: i8 = const 100 v4: i8 = check_mul.signed.leaves v3 v3 panic(l0 l1 5) -", vec![]),
        ("v3: i64 = const 64 v4: i64 = check_shl.leaves v0 v3 panic(l0 l1 5) -", vec![]),
        ("v3: i8 = const 255 v4: i64 = check_shr.leaves v0 v3 panic(l0 l1 5) -", vec![]),
    ];
    for (check, args) in checks {
        for located in [false, true] {
            // Without a place of its own, the function tells the one that it got.
            let text = format!(
                "concrete links \"101\" \"200\" signature rust(i64, i64, bool, address) -> nothing{}
                b0: v0: i64 = param 0 v1: i64 = param 1 v2: bool = param 2 v9: address = param 3 {check} return -",
                if located { " located" } else { "" }
            );
            let text = if located { text.replace("panic(l0 l1 5)", "panic(l0 - 0)") } else { text };
            let mut machine = with(&[&text]);
            let end = machine.run(0, &numbers([100, 200, 1, 0x4242]));
            assert_eq!(end, Ok(End::Unwound(Piece::number(EXCEPTION))), "{check}");
            let place = if located {
                0x4242
            } else {
                let fixed = machine.world.address(0, FIXED, &mut machine.memory).unwrap();
                u128::from(fixed.number) + 5
            };
            let args = args.iter().copied().chain([place]).collect();
            assert_eq!(noted(&machine), [(PANICS, args)], "{check}");
        }
    }
}

/// Three functions deep, each with something to clean up.
#[test]
fn a_panic_cleans_up_on_its_way() {
    let outer = "concrete links \"1\" \"2\" \"3\" signature rust(address) -> bool
        b0: v0: address = param 0 v1: address = link l0 +0 v2: address = link l2 +0 v3: bool = catch v1 v0 v2 return v3";
    let middle = "concrete links \"2\" \"100\" signature rust(address) -> nothing
        b0: v0: address = param 0 v1: i64 = const 1 v2: i32 = call.cleans l0 (v1) rust(i64) -> i32 b1(v1) return -
        b1 cleanup: v4: i64 = param 0 v5: i64 = const 10 v6: i64 = add v4 v5
        call.aborts l1 (v6) rust(i64) -> nothing - resume";
    let inner = "concrete links \"100\" \"101\" signature rust(i64) -> i32
        b0: v0: i64 = param 0 v1: i64 = const 21 v2: i64 = const 22
        call.cleans l0 (v1) rust(i64) -> nothing b1(v2) call.cleans l1 (v0) rust(i64) -> nothing b1(v1) v5: i32 = const 3 return v5
        b1 cleanup: v7: i64 = param 0 call.never l0 (v7) rust(i64) -> nothing - resume";
    let handler = "concrete links \"100\" signature rust(address, address) -> nothing
        b0: v0: address = param 0 v1: address = param 1 call.never l0 (v0 v1) rust(address, address) -> nothing - return -";
    let mut machine = with(&[outer, middle, inner, handler]);
    let steps = [(NOTES, vec![21]), (PANICS, vec![1]), (NOTES, vec![21]), (NOTES, vec![11])];
    assert_eq!(machine.run(0, &numbers([7])), returns([1]));
    let caught = [&steps[..], &[(NOTES, vec![7, EXCEPTION])]].concat();
    assert_eq!(noted(&machine), caught);
    // Without somebody who catches it.
    machine.world.noted.clear();
    assert_eq!(machine.run(1, &numbers([7])), Ok(End::Unwound(Piece::number(EXCEPTION))));
    assert_eq!(noted(&machine), steps);
}

#[test]
fn a_panic_that_must_not_go_on_ends_the_program() {
    let aborts =
        "concrete links \"101\" signature rust() -> nothing b0: call.aborts l0 () rust() -> nothing - return -";
    let last = "concrete links \"100\" signature rust() -> nothing
        b0: v0: i64 = const 5 call.never l0 (v0) rust(i64) -> nothing - abort";
    let returns = "concrete signature rust() -> nothing b0: return -";
    let panics =
        "concrete links \"101\" signature rust() -> nothing b0: call.leaves l0 () rust() -> nothing - return -";
    let mut machine = with(&[aborts, last, returns, panics]);
    for (function, count) in [(None, 1), (Some(1), 2), (Some(2), 1), (Some(3), 2)] {
        machine.world.last = function;
        machine.world.noted.clear();
        assert_eq!(machine.run(0, &[]).unwrap_err().stop, Stop::Aborted, "{function:?}");
        assert_eq!(noted(&machine).len(), count, "{function:?}");
    }
}

/// The callee has a copy of its own, with its own alignment, and only for as long as it runs.
#[test]
fn an_argument_on_the_stack_is_a_copy() {
    let caller = "concrete links \"1\" signature rust(address) -> i64
        b0: v0: address = param 0 v1: i64 = const 5 store v0 v1 a0 +8
        v3: address = call.leaves l0 (v0) rust(address stack 16 32) -> address - v4: i64 = load v0 +8 a0 - return v4";
    let callee = "concrete links \"100\" signature rust(address stack 16 32) -> address
        b0: v0: address = param 0 v1: i64 = load.align32 v0 +8 a0 - return v0";
    let changes = "concrete signature rust(address stack 16 32) -> address
        b0: v0: address = param 0 v1: i64 = load v0 +8 a0 - v2: i64 = add v1 v1 store v0 v2 a0 +8 return v0";
    let mut machine = with(&[caller, callee, changes]);
    let room = machine.world.address(0, ROOM, &mut machine.memory).unwrap();
    // The eighth byte of something with an alignment of 32 has only one of 8.
    let misaligned = Stop::Memory(Error::Misaligned { has: 8, needs: 32 });
    assert_eq!(machine.run(0, &[room.into()]).unwrap_err().stop, misaligned);

    let mut machine = with(&[caller, changes]);
    let room = machine.memory.allocate(16, 16, Kind::Heap).unwrap();
    machine.memory.write_piece(room, 8, &Piece::number(0)).unwrap();
    assert_eq!(machine.run(0, &[room.into()]), returns([5]));
    let Ok(End::Returned(copy)) = machine.run(1, &[room.into()]) else { panic!("it returns the address of its copy") };
    let copy = copy[0].as_address().unwrap();
    assert!(copy.object != room.object && copy.number % 32 == 0);
    assert_eq!(machine.memory.read(copy, 8), Err(Error::Freed(copy.object.unwrap())));
}

/// Each call has slots of its own, which are gone when it returns.
#[test]
fn slots_belong_to_one_call() {
    // Writes `n`, calls itself with `n - 1`, and adds what it reads then.
    let sums = "concrete links \"0\" signature rust(i64) -> i64 slot s0 nothing 8 8
        b0: v0: i64 = param 0 v1: address = slot s0 +0 store v1 v0 a0 +0 v3: i64 = const 0 v4: bool = eq v0 v3
        branch v4 b1() b2() b1: return v3
        b2: v7: i64 = const 1 v8: i64 = sub v0 v7 v9: i64 = call.leaves l0 (v8) rust(i64) -> i64 -
        v10: i64 = load v1 +0 a0 - v11: i64 = add v9 v10 return v11";
    let dangling = "concrete signature rust(i64) -> address slot s0 nothing 8 8
        b0: v0: i64 = param 0 v1: address = slot s0 +0 store v1 v0 a0 +0 return v1";
    let reads = "concrete links \"1\" signature rust(i64) -> i64
        b0: v0: i64 = param 0 v1: address = call.leaves l0 (v0) rust(i64) -> address - v2: i64 = load v1 +0 a0 - return v2";
    let mut machine = with(&[sums, dangling, reads]);
    assert_eq!(machine.run(0, &numbers([10])), returns([55]));
    let failure = machine.run(2, &numbers([1])).unwrap_err();
    assert!(matches!(failure.stop, Stop::Memory(Error::Freed(_))), "{failure}");
    assert_eq!(failure.calls, [(2, Value(2))]);
}

/// Of a function that has parameters for types, nothing can be carried out yet, which is not the program's fault.
#[test]
fn a_generic_body_is_turned_away() {
    let mut machine = with(&["generic types \"1\" signature rust(t0) -> t0 b0: v0: t0 = param 0 return v0"]);
    let stop = machine.run(0, &numbers([1])).unwrap_err().stop;
    assert!(matches!(stop, Stop::Unknown(_)) && !stop.is_undefined(), "{stop}");
}
