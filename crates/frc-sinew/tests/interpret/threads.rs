//! Threads: who has the next turn, who waits for what, and how one ends.

use frc_sinew::interpret::memory::{Error, Numbers, Piece};
use frc_sinew::interpret::{End, Machine, Stop};

use crate::read;
use crate::world::{Few, LIMITS, NOTES, machine};

/// Notes what it gets, goes on for about two turns, and notes the same again.
const LONG: &str = "concrete links \"100\" signature rust(i64) -> nothing
    b0: v0: i64 = param 0 v1: i64 = const 0 v2: i64 = const 1 v3: i64 = const 400
    call.never l0 (v0) rust(i64) -> nothing - jump b1(v3)
    b1: v6: i64 = param 0 v7: bool = eq v6 v1 branch v7 b2() b3()
    b2: call.never l0 (v0) rust(i64) -> nothing - return -
    b3: v11: i64 = sub v6 v2 jump b1(v11)";

/// Waits until `ROOM` holds an address or a number, and notes this.
const RECEIVES: &str = "concrete links \"103\" \"201\" \"100\" signature rust(i64) -> nothing
    b0: v0: i64 = param 0 v1: address = link l1 +0 v2: i64 = call.never l0 (v1) rust(address) -> i64 -
    call.never l2 (v2) rust(i64) -> nothing - return -";

/// Writes the number that it gets to `ROOM`.
const SENDS: &str = "concrete links \"201\" signature rust(i64) -> nothing
    b0: v0: i64 = param 0 v1: address = link l0 +0 atomic_store.release v1 v0 a0 return -";

/// A function that starts function 1 with 7 and then does the rest.
fn starts(links: &str, result: &str, rest: &str) -> String {
    format!(
        "concrete links \"1\" \"102\" {links} signature rust() -> {result}
        b0: v0: address = link l0 +0 v1: i64 = const 7 v2: i64 = call.never l1 (v0 v1) rust(address, i64) -> i64 - {rest}"
    )
}

fn with(bodies: &[&str]) -> Machine<Few> {
    machine(bodies.iter().map(|text| read(text)), Numbers::Visible)
}

fn number(number: u128) -> Vec<Piece> {
    vec![Piece::number(number)]
}

/// The numbers that were noted since the last time.
fn noted(machine: &mut Machine<Few>) -> Vec<u128> {
    let number = |(to, args): (u32, Vec<Piece>)| {
        assert_eq!((to, args.len()), (NOTES, 1));
        args[0].as_number(8).expect("a number")
    };
    std::mem::take(&mut machine.world.noted).into_iter().map(number).collect()
}

const NOTHING: End = End::Returned(Vec::new());

#[test]
fn threads_take_turns() {
    let two = "concrete links \"1\" \"102\" signature rust() -> nothing
        b0: v0: address = link l0 +0 v1: i64 = const 1 v2: i64 = const 2 v3: i64 = const 0
        v4: i64 = call.never l1 (v0 v1) rust(address, i64) -> i64 -
        v5: i64 = call.never l1 (v0 v2) rust(address, i64) -> i64 -
        call.leaves l0 (v3) rust(i64) -> nothing - return -";
    let mut machine = with(&[two, LONG]);
    // The run ends with its own function. The others are not done by then, and go on in the next run.
    assert_eq!(machine.run(0, &[]), Ok(NOTHING));
    assert_eq!(noted(&mut machine), [0, 1, 2, 0]);
    assert_eq!(machine.run(1, &number(5)), Ok(NOTHING));
    assert_eq!(noted(&mut machine), [5, 1, 2, 5]);
    // Now they are over.
    assert_eq!(machine.run(1, &number(6)), Ok(NOTHING));
    assert_eq!(noted(&mut machine), [6, 6]);
}

#[test]
fn a_thread_waits_for_another_one() {
    let waits = starts(
        "\"103\" \"201\"",
        "i64",
        "v3: address = link l3 +0 v4: i64 = call.never l2 (v3) rust(address) -> i64 - return v4",
    );
    let mut machine = with(&[&waits, SENDS]);
    assert_eq!(machine.run(0, &[]), Ok(End::Returned(number(7))));
    // Nobody counts how often it asked.
    assert_eq!(machine.steps(), 6 + 4);
}

/// Without the hint, the loop would go on for a whole turn.
#[test]
fn a_loop_that_waits_ends_its_turn() {
    let spins = starts(
        "\"201\"",
        "i64",
        "v3: address = link l2 +0 v4: i64 = const 0 jump b1()
        b1: v6: i64 = atomic_load.acquire v3 a0 v7: bool = eq v6 v4 branch v7 b2() b3()
        b2: pause jump b1()
        b3: return v6",
    );
    let mut machine = with(&[&spins, SENDS]);
    assert_eq!(machine.run(0, &[]), Ok(End::Returned(number(7))));
    assert!(machine.steps() < 30, "{}", machine.steps());
}

#[test]
fn a_run_ends_when_all_threads_wait() {
    let waits = starts(
        "\"103\" \"201\"",
        "i64",
        "v3: address = link l3 +0 v4: i64 = call.never l1 (v0 v1) rust(address, i64) -> i64 -
        v5: i64 = call.never l2 (v3) rust(address) -> i64 - return v5",
    );
    let mut machine = with(&[&waits, RECEIVES, LONG, SENDS]);
    let failure = machine.run(0, &[]).unwrap_err();
    assert_eq!(failure.stop, Stop::Stuck);
    assert!(!failure.stop.is_undefined());
    assert_eq!(noted(&mut machine), []);
    // The thread that asked last is gone, and so is that of the run. The third one still waits, and this wakes it.
    assert_eq!(machine.run(3, &number(8)), Ok(NOTHING));
    assert_eq!(noted(&mut machine), []);
    assert_eq!(machine.run(2, &number(9)), Ok(NOTHING));
    assert_eq!(noted(&mut machine), [9, 8, 9]);
}

/// What a function has that ends with `exit` stays, since the other threads still run until the program is over.
#[test]
fn rooms_stay_when_a_program_ends_itself() {
    let shows = |end: &str| {
        format!(
            "concrete links \"201\" \"{end}\" signature rust() -> nothing slot s0 nothing 8 8
            b0: v0: address = slot s0 +0 v1: i64 = const 5 store v0 v1 a0 +0 v3: address = link l0 +0 store v3 v0 a0 +0
            call.leaves l1 () rust() -> nothing - return -"
        )
    };
    let looks = "concrete links \"201\" signature rust() -> i64
        b0: v0: address = link l0 +0 v1: address = load v0 +0 a0 - v2: i64 = load v1 +0 a0 - return v2";
    let mut machine = with(&[&shows("105"), looks]);
    assert_eq!(machine.run(0, &[]).unwrap_err().stop, Stop::Exited(3));
    assert_eq!(machine.run(1, &[]), Ok(End::Returned(number(5))));
    let mut machine = with(&[&shows("199"), looks]);
    assert!(matches!(machine.run(0, &[]).unwrap_err().stop, Stop::Unknown(_)));
    assert!(matches!(machine.run(1, &[]).unwrap_err().stop, Stop::Memory(Error::Freed(_))));
}

#[test]
fn time_passes_when_all_threads_wait() {
    let sleeper = "concrete links \"104\" \"100\" signature rust(i64) -> nothing
        b0: v0: i64 = param 0 call.never l0 (v0) rust(i64) -> nothing - call.never l1 (v0) rust(i64) -> nothing - return -";
    let main = starts(
        "",
        "nothing",
        "v3: i64 = const 3 v4: i64 = call.never l1 (v0 v3) rust(address, i64) -> i64 - v5: i64 = const 9
        call.leaves l0 (v5) rust(i64) -> nothing - return -",
    );
    let mut machine = with(&[&main, sleeper]);
    assert_eq!(machine.run(0, &[]), Ok(NOTHING));
    assert_eq!(noted(&mut machine), [3, 7, 9]);
    assert_eq!(machine.world.time, 9);
}

/// The world has the last word, and the room of the thread is gone.
#[test]
fn a_thread_ends() {
    let shows = "concrete links \"201\" signature rust(i64) -> nothing slot s0 nothing 8 8
        b0: v0: i64 = param 0 v1: address = slot s0 +0 store v1 v0 a0 +0 v3: address = link l0 +0 store v3 v1 a0 +0 return -";
    let looks = starts(
        "\"104\" \"201\"",
        "i64",
        "call.never l2 (v1) rust(i64) -> nothing - v4: address = link l3 +0 v5: address = load v4 +0 a0 -
        v6: i64 = load v5 +0 a0 - return v6",
    );
    let notes = "concrete links \"100\" signature rust(i64) -> nothing
        b0: v0: i64 = param 0 v1: i64 = add v0 v0 call.never l0 (v1) rust(i64) -> nothing - return -";
    let mut machine = with(&[&looks, shows, notes]);
    machine.world.ends = vec![(NOTES, 1), (2, 2), (NOTES, 3)];
    let stop = machine.run(0, &[]).unwrap_err().stop;
    assert!(matches!(stop, Stop::Memory(Error::Freed(_))), "{stop}");
    assert_eq!(noted(&mut machine), [3, 4, 1]);
}

/// What goes wrong in one thread ends the run, and says where that was.
#[test]
fn a_thread_fails() {
    let sleeps = starts("\"104\"", "nothing", "call.never l2 (v1) rust(i64) -> nothing - return -");
    let panics = "concrete links \"101\" signature rust(i64) -> nothing
        b0: v0: i64 = param 0 call.leaves l0 () rust() -> nothing - return -";
    let aborts = "concrete signature rust(i64) -> nothing b0: v0: i64 = param 0 abort";
    let no_thread = "concrete links \"201\" \"102\" signature rust() -> nothing
        b0: v0: address = link l0 +0 v1: i64 = const 7 v2: i64 = call.never l1 (v0 v1) rust(address, i64) -> i64 - return -";
    let undefined = Stop::Undefined("a panic that leaves the first function of a thread");
    for (thread, stop, calls) in [(panics, undefined, vec![]), (aborts, Stop::Aborted, vec![1])] {
        let failure = with(&[&sleeps, thread]).run(0, &[]).unwrap_err();
        assert_eq!(failure.stop, stop);
        assert_eq!(failure.calls.iter().map(|(function, _)| *function).collect::<Vec<_>>(), calls);
    }
    let stop = with(&[no_thread, aborts]).run(0, &[]).unwrap_err().stop;
    assert_eq!(stop, Stop::Undefined("a thread that begins with something else than code"));
}

/// The limit is one for all threads together.
#[test]
fn threads_without_an_end_are_stopped() {
    let endless = "concrete signature rust(i64) -> nothing b0: v0: i64 = param 0 jump b1() b1: jump b1()";
    let mut machine = with(&[&starts("", "nothing", "call.leaves l0 (v1) rust(i64) -> nothing - return -"), endless]);
    assert_eq!(machine.run(0, &[]).unwrap_err().stop, Stop::TooLong);
    assert_eq!(machine.steps(), LIMITS.steps);
}
