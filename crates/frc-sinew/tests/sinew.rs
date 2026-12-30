//! Text and verifier, on written bodies and on random ones.

#[path = "support/shrink.rs"]
mod shrink;
mod support;
#[path = "support/world.rs"]
mod world;

use frc_sinew::interpret::memory::{Numbers, Piece};
use frc_sinew::interpret::{End, Stop, World};
use frc_sinew::ops::{Effect, FlagSet, Flags, Op, Word};
use frc_sinew::*;
use support::{Random, seeds};

fn read(text: &str) -> Body {
    parse(text, &mut Numbered).unwrap_or_else(|error| panic!("{error} in\n{text}"))
}

/// The first flaw of a body that is written down.
fn flaw(text: &str) -> (Option<u32>, Fault) {
    match verify(&read(text)) {
        Ok(()) => panic!("nobody noticed what is wrong with\n{text}"),
        Err(flaw) => (flaw.value.map(|value| value.0), flaw.fault),
    }
}

#[track_caller]
fn is_sound(body: &Body) {
    if let Err(flaw) = verify(body) {
        panic!("{flaw} in\n{}", print(body, &Numbered));
    }
}

/// Text and back gives the same body, and the same text again.
#[track_caller]
fn survives_the_text(body: &Body) {
    let text = print(body, &Numbered);
    let again = read(&text);
    assert!(same(body, &again), "another body from\n{text}\n{body:#?}\n{again:#?}");
    assert_eq!(text, print(&again, &Numbered));
}

const EXAMPLE: &str = r#"
concrete
links "10" "11" "12" "13"
signature rust(address, i64, address) -> i32
scope a1 in a0 exclusive
scope a2 in a1
slot s0 nothing 24 8
b0:
  v0: address = param 0
  v1: i64 = param 1
  v2: address = param 2
  variable "21" +8 is v1
  live s0
  variable "22" is s0 {16 0}
  v4: i64 = const 8
  check_index.leaves v1 v4 panic(l0 l1 16) - @7 // eight elements
  v6: address = index.in_bounds v0 v1 4 -4
  v7: i32 = load.align4 v6 +0 a1 0..1000
  v8: address = slot s0 +8
  store.volatile v8 v7 a2 +4
  v10: i32+bool = add_over.signed v7 v7
  v11: bool = part v10 1
  branch.unlikely v11 b1(v7) b2()
b1:
  v13: i32 = param 0
  v14: i32 = call.cleans l2 (v0 v13) c variadic 1(address, i32 sign) -> i32 sign b3(v13)
  jump b4(v14)
b2:
  v16: i32 = part v10 0
  switch v16 [0 b4(v16) 4294967295 b4(v7)] b4(v16)
b4:
  v18: i32 = param 0
  variable "20" is v18
  dead s0
  return v18
b3 cleanup:
  v21: i32 = param 0
  store v2 v21 a0 +0
  call.aborts l3 (v2) rust(address) -> nothing -
  dead s0
  resume
"#;

#[test]
fn a_sound_body_is_accepted_and_survives_the_text() {
    let body = read(EXAMPLE);
    is_sound(&body);
    survives_the_text(&body);

    assert_eq!(body.insts.len(), 26);
    assert_eq!(body.insts[5].at, 7);
    assert_eq!(body.insts[6].words[3] as i32, -4);
    assert_eq!(body.insts[7].flags.aligned(), Some(4));
    let called = body.signature(Signature(body.insts[14].words[2]));
    assert_eq!((called.convention, called.variadic), (Convention::C, Some(1)));
    assert_eq!(called.params, [(Type::ADDRESS, Pass::Plain), (Type::I32, Pass::Sign)]);
    let (to, args) = body.edge(Edge(body.insts[14].words[3]));
    assert_eq!((to, args.collect::<Vec<_>>()), (Block(3), vec![Value(13)]));
    let variables = body.variables.iter().map(|x| (x.of, x.part, x.from, x.home, body.numbers(x.path)));
    let expected: [(_, _, _, _, &[u32]); 3] = [
        (21, 8, Value(2), Home::Value(Value(1)), &[]),
        (22, 0, Value(3), Home::Slot(Slot(0)), &[16, 0]),
        (20, 0, Value(18), Home::Value(Value(18)), &[]),
    ];
    assert!(variables.eq(expected), "{:?}", body.variables);
}

/// A body that nobody can carry out, but in which every operation stands with every flag and every form of its words.
#[test]
fn every_operation_survives_the_text() {
    for &op in Op::ALL {
        let row = op.row();
        assert_eq!(Op::named(row.name), Some(op), "two operations are called {}", row.name);
        let mut flags: Vec<_> = row.flags.names().iter().map(|flag| flag.is).collect();
        flags.push(Flags::NONE);
        if row.flags == FlagSet::Memory {
            flags.extend([Flags::align(1), Flags::align(1 << 20) | Flags::VOLATILE]);
        }
        for flags in flags {
            assert!(row.flags.takes(flags), "{} {flags:?}", row.name);
            for present in [false, true] {
                let mut builder = Builder::new(State::Generic);
                let ty = builder.generic(77);
                let slot = builder.slot(SlotData { ty, size: 0, align: 1 });
                let scope = builder.scope(Scope(0), present);
                let (_, link) = (builder.link(3), builder.link(4));
                let blocks = [builder.block(false), builder.block(true)];
                builder.enter(blocks[0]);
                let value = builder.param(Type::ADDRESS);
                builder.at = u32::from(present) * 9;
                let mut words = [0; 4];
                // Lists are empty or not.
                let some = usize::from(present);
                for (n, what) in row.words.into_iter().enumerate() {
                    words[n] = match what {
                        Word::No | Word::Rest => continue,
                        Word::Maybe | Word::Cold | Word::Range if !present => NONE,
                        Word::Value | Word::Maybe => value.0,
                        Word::List => builder.list(&[value, value][..2 * some]).0,
                        Word::Edge | Word::Cold => builder.edge(blocks[1], &[value][..some]).0,
                        Word::Cases => {
                            let edge = builder.edge(blocks[1], &[value]);
                            builder.cases(&[(0, edge), (u128::MAX, edge)][..2 * some]).0
                        }
                        Word::Slot => slot.0,
                        Word::Link => link.0,
                        Word::Scope => scope.0,
                        Word::Panic => {
                            let place = present.then_some(link);
                            builder.panic(PanicData { function: Link(0), place, offset: 24 }).0
                        }
                        Word::Signature => builder.signature(&signature_with_all_passes(present)).0,
                        Word::Range => builder.range(3, u128::MAX).0,
                        Word::Type => Type::vector(Scalar::F16, 65535).bits(),
                        Word::Numbers => builder.numbers(if present { &[4, 0, u32::MAX] } else { &[] }).0,
                        Word::Number => {
                            if present {
                                u32::MAX
                            } else {
                                0
                            }
                        }
                        Word::Offset => {
                            if present {
                                i32::MIN as u32
                            } else {
                                5
                            }
                        }
                        Word::Long | Word::Bits => {
                            let bits = if present { u128::MAX } else { 1 << 63 | 1 << 40 | 5 };
                            let count = if row.words[n] == Word::Long { 2 } else { 4 };
                            for word in &mut words[n + 1..n + count] {
                                *word = (bits >> 32) as u32;
                            }
                            bits as u32
                        }
                    };
                }
                let ty = if present { Type::tuple(&[Scalar::I8, Scalar::F128, Scalar::Bool]) } else { Type::NOTHING };
                builder.push(op, flags, ty, words);
                if builder.is_open() {
                    builder.push(Op::Unreachable, Flags::NONE, Type::NOTHING, [0; 4]);
                }
                builder.enter(blocks[1]);
                builder.push(Op::Resume, Flags::NONE, Type::NOTHING, [0; 4]);
                survives_the_text(&builder.finish());
            }
        }
    }
}

fn signature_with_all_passes(variadic: bool) -> SignatureData {
    SignatureData {
        convention: if variadic { Convention::C } else { Convention::RustCold },
        variadic: variadic.then_some(3),
        result: (Type::I16, Pass::Zeros),
        params: vec![
            (Type::ADDRESS, Pass::Result),
            (Type::ADDRESS, Pass::Stack { size: 40, align: 16 }),
            (Type::I8, Pass::Sign),
            (Type::I64, Pass::WithNext),
            (Type::generic(0), Pass::Plain),
        ],
    }
}

#[test]
fn every_type_survives_the_text() {
    let mut types = vec![Type::generic(0), Type::NOTHING];
    for one in Scalar::ALL {
        types.extend([Type::scalar(one), Type::vector(one, 1), Type::vector(one, 65535)]);
        for other in Scalar::ALL {
            types.extend([Type::tuple(&[one, other]), Type::tuple(&[other, one, one, other])]);
        }
    }
    let mut seen = std::collections::HashSet::new();
    for ty in types {
        assert!(seen.insert(ty), "{ty} is there twice");
        let mut builder = Builder::new(State::Generic);
        builder.generic(5);
        let block = builder.block(false);
        builder.enter(block);
        builder.push(Op::SizeOf, Flags::NONE, Type::I64, [ty.bits(), 0, 0, 0]);
        builder.push(Op::Unreachable, Flags::NONE, Type::NOTHING, [0; 4]);
        survives_the_text(&builder.finish());
    }
}

#[test]
fn names_survive_the_text() {
    struct Listed(Vec<String>);
    impl Names for Listed {
        fn name(&self, _: Named, number: u32) -> String {
            self.0[number as usize].clone()
        }
        fn number(&mut self, _: Named, name: &str) -> Option<u32> {
            self.0.iter().position(|known| known == name).map(|n| n as u32)
        }
    }
    let odd = ["<Vec<T> as Drop>::drop", "a \"quoted\" \\ one", "zero\0, tab\t, line\nand 'é' \u{7f}\u{202e}", ""];
    let mut names = Listed(odd.map(str::to_owned).to_vec());
    let mut body = read("generic links \"0\" \"1\" \"2\" \"3\" b0: abort");
    body.types = vec![3, 1];
    let text = print(&body, &names);
    assert_eq!(parse(&text, &mut names).as_ref(), Ok(&body), "{text}");
    let error = parse("concrete links \"nobody\" b0: abort", &mut names).expect_err("the name means nothing");
    assert_eq!(error.to_string(), "1:16: there is no \"nobody\"");
}

#[test]
fn a_wrong_text_is_refused_with_its_place() {
    for (text, error) in [
        ("", "1:1: expected `generic` or `concrete`"),
        ("concrete b0:\n  return -\n  return -", "3:3: expected `b` with a number"),
        ("concrete b0:\n  what v0", "2:3: there is no operation `what`"),
        ("concrete b0: v0: i32 = add v1 v2 unreachable", "1:28: there is no `v1`"),
        ("concrete b0: v0: i33 = const 1 unreachable", "1:18: there is no type `i33`"),
        ("concrete b0: v0: i32 = const.signed 1 unreachable", "1:30: the operation has no flag `signed`"),
        ("concrete b0: jump b1()", "1:23: there is no `b1`"),
        ("concrete b0: jump b4000000000()", "1:19: there is no `b4000000000`"),
        ("concrete b0: abort b0: abort", "1:20: `b0` stands here a second time"),
        ("concrete b0: breakpoint b1: abort", "1:25: the block before has no end"),
        ("concrete b0: v0: address = link l0 +0 abort", "1:33: there is no `l0`"),
        ("concrete b0: v0: address = slot s0 +0 abort", "1:33: there is no `s0`"),
        ("concrete b0: v0: i8x0 = undefined abort", "1:18: a vector has from 1 to 65535 lanes"),
        ("concrete b0: v0: t0 = undefined abort", "1:18: there is no `t0`"),
        ("concrete b0: v0: i32 = param 4294967296 abort", "1:30: the number is too large"),
        ("concrete links \"a", "1:16: the text has no end"),
        ("concrete scope a2 in a0", "1:16: expected `a1`"),
        ("concrete b0: v0: bool = const 1 v0: bool = const 1", "1:33: there are two `v0`"),
        ("concrete b0: variable \"1\" is v0 abort", "1:14: there is no operation `variable`"),
        ("concrete b0: breakpoint variable 1 is v0 abort", "1:34: expected a name in quotes"),
        ("concrete b0: breakpoint variable \"1\" v0 abort", "1:38: expected `is`"),
        ("concrete b0: breakpoint variable \"1\" is v0 abort", "1:41: there is no `v0`"),
        ("concrete b0: breakpoint variable \"1\" is s0 {0} abort", "1:41: there is no `s0`"),
    ] {
        let found = parse(text, &mut Numbered).map(|body| print(&body, &Numbered));
        assert_eq!(found.map_err(|found| found.to_string()), Err(error.to_owned()), "{text}");
    }
}

/// One function around some instructions, which has every kind of value to offer.
fn around(insts: &str) -> String {
    format!(
        "concrete links \"1\" \"2\" signature rust(address, i64, i32, bool, f64, i32x4) -> nothing
        scope a1 in a0 slot s0 nothing 8 8
        b0: v0: address = param 0 v1: i64 = param 1 v2: i32 = param 2 v3: bool = param 3 v4: f64 = param 4
        v5: i32x4 = param 5 {insts}"
    )
}

#[test]
fn a_use_before_its_definition_is_found() {
    // In the same block, by itself, and on the wrong side of a branch.
    let (at, fault) = flaw(&around("v6: i32 = add v7 v2 v7: i32 = const 1 return -"));
    assert_eq!((at, fault), (Some(6), Fault::BeforeDefinition(Value(7))));
    assert_eq!(flaw(&around("v6: i32 = add v6 v2 return -")).1, Fault::BeforeDefinition(Value(6)));
    let one_side = "branch v3 b1() b2() b1: v7: i32 = const 1 jump b2() b2: v9: i32 = neg v7 return -";
    assert_eq!(flaw(&around(one_side)), (Some(9), Fault::BeforeDefinition(Value(7))));
    // As an argument for another block, and from the inside of a loop.
    assert_eq!(flaw(&around("jump b1(v8) b1: v7: i32 = param 0 v8: i32 = const 1 return -")).1, {
        Fault::BeforeDefinition(Value(8))
    });
    is_sound(&read(&around(
        "jump b1(v2) b1: v7: i32 = param 0 v8: i32 = neg v7 branch v3 b1(v8) b2() b2: v10: i32 = neg v8 return -",
    )));
}

/// A cleanup only knows what was there before the call that leads to it, although the block of that call comes before.
#[test]
fn a_cleanup_does_not_know_what_comes_after_the_call() {
    let with = |used: &str| {
        around(&format!(
            "v6: i32 = const 1
            call.cleans l0 () rust() -> nothing b1()
            v8: i32 = const 2
            v9: i32 = call.cleans l0 () rust() -> i32 b2()
            return -
            b1 cleanup: v11: i32 = neg {used} jump b3()
            b2 cleanup: v13: i32 = neg {used} jump b3()
            b3 cleanup: v15: i32 = neg {used} resume"
        ))
    };
    is_sound(&read(&with("v6")));
    assert_eq!(flaw(&with("v8")), (Some(11), Fault::BeforeDefinition(Value(8))));
    let only_second = with("v6").replace("v13: i32 = neg v6", "v13: i32 = neg v8");
    is_sound(&read(&only_second));
    // The result of a call that does not return does not exist, not even in its own cleanup.
    let own = only_second.replace("v13: i32 = neg v8", "v13: i32 = neg v9");
    assert_eq!(flaw(&own), (Some(13), Fault::BeforeDefinition(Value(9))));
    let both = with("v6").replace("v15: i32 = neg v6", "v15: i32 = neg v8");
    assert_eq!(flaw(&both), (Some(15), Fault::BeforeDefinition(Value(8))));
}

#[test]
fn a_wrong_type_is_found() {
    for inst in [
        "v6: i64 = add v1 v2",
        "v6: i32 = add v1 v1",
        "v6: f64 = add v4 v4",
        "v6: i32 = float_add v2 v2",
        "v6: address = add v0 v0",
        "v6: i32 = eq v2 v2",
        "v6: bool = float_eq v2 v2",
        "v6: bool = eq v5 v5",
        "v6: i64x4 = eq v5 v5",
        "v6: i32 = select v2 v2 v2",
        "v6: i32+i32 = add_over v2 v2",
        "v6: i32x4 = shl v5 v2",
        "v6: i32 = shr v2 v5",
        "v6: i32 = funnel_left v2 v2 v5",
        "v6: f32 = int_to_float v5",
        "v6: i32 = truncate v2",
        "v6: i32 = extend v1",
        "v6: i64 = bits v2",
        "v6: bool = const 2",
        "v6: i32 = const 4294967296",
        "v6: i32 = load v1 +0 a0 -",
        "v6: i32x4 = load v0 +0 a0 0..1",
        "v6: i32 = lane v5 4",
        "v6: i32x2 = shuffle v5 v5 {0 8}",
        "v6: i32x3 = shuffle v5 v5 {0 7}",
        "v6: f64 = atomic_load.relaxed v0 a0",
        "v6: i32 = call.leaves l0 (v1) rust(i32) -> i32 -",
        "v6: i32 = call.leaves l0 () rust() -> i64 -",
        "v6: i32 = call.leaves l0 (v2 v2) rust(i32) -> i32 -",
        "v6: i32 = call_address.leaves v1 () rust() -> i32 -",
        "v6: i64 = call.leaves l0 (v1) rust(i64 sign) -> i64 -",
        "v6: i64 = call.leaves l0 (v1) rust(i64 with_next) -> i64 -",
        "v6: i32 = store v0 v2 a0 +0",
        "store v2 v2 a0 +0",
        "assume v2",
        "check.leaves v2 panic(l0 l1 0) -",
        "neg v2",
        "v6: i32 = opaque v1",
    ] {
        let (at, fault) = flaw(&around(&format!("{inst} return -")));
        assert!(matches!(fault, Fault::WrongType(_)), "{inst}: {fault:?}");
        assert_eq!(at, Some(6), "{inst}");
    }
    assert_eq!(flaw(&around("return v2")).1, Fault::WrongType("what the signature says"));
    // An instruction without a result, as an operand.
    let mut body = read(&around("store v0 v2 a0 +0 v7: i32 = neg v2 return -"));
    body.insts[7].words[0] = 6;
    assert_eq!(verify(&body).map_err(|flaw| flaw.fault), Err(Fault::WrongType("a value")));
}

#[test]
fn a_missing_cleanup_is_found() {
    let cleanup = "b1 cleanup: resume";
    for (inst, fault) in [
        ("call l0 () rust() -> nothing - return -", Fault::MissingCleanup),
        ("call.cleans l0 () rust() -> nothing - return -", Fault::MissingCleanup),
        ("call.leaves l0 () rust() -> nothing b1() return - b1 cleanup: resume", Fault::MissingCleanup),
        ("check v3 panic(l0 l1 0) - return -", Fault::MissingCleanup),
        // To ordinary code, from a cleanup back, and into one without unwinding.
        ("call.cleans l0 () rust() -> nothing b1() return - b1: return -", Fault::WrongWay),
        ("call.cleans l0 () rust() -> nothing b1() jump b2() b2: return - b1 cleanup: jump b2()", Fault::WrongWay),
        ("jump b1() b1 cleanup: resume", Fault::WrongWay),
        ("resume", Fault::WrongEnd),
        ("call.cleans l0 () rust() -> nothing b1() return - b1 cleanup: return -", Fault::WrongEnd),
    ] {
        assert_eq!(flaw(&around(inst)).1, fault, "{inst}");
    }
    // Whoever unwinds already cannot do it a second time.
    for says in ["leaves", "cleans"] {
        let to = if says == "cleans" { "b1()" } else { "-" };
        let twice = format!(
            "call.cleans l0 () rust() -> nothing b2() return - {cleanup}
            b2 cleanup: call.{says} l0 () rust() -> nothing {to} jump b1()"
        );
        assert_eq!(flaw(&around(&twice)).1, Fault::MissingCleanup, "{says}");
        let aborts = ".aborts l0 () rust() -> nothing - j";
        is_sound(&read(&around(&twice.replace(&format!(".{says} l0 () rust() -> nothing {to} j"), aborts))));
    }
}

#[test]
fn a_lost_side_effect_is_found() {
    // The numbers from 6 on: a constant, the store and the jump, and in the other block the call and the return.
    let whole = read(&around(
        "v6: i32 = const 1 store v0 v6 a0 +0 jump b1() b1: call.leaves l0 () rust() -> nothing - return -",
    ));
    is_sound(&whole);
    let with = |change: fn(&mut Body)| {
        let mut body = whole.clone();
        change(&mut body);
        let flaw = verify(&body).expect_err("something is lost");
        (flaw.value.map(|value| value.0), flaw.fault)
    };
    // The store belongs to a block that does not contain it.
    assert_eq!(with(|body| body.insts[7].block = Block(1)), (Some(7), Fault::Lost));
    // The first block ends before the store, which is in no block then.
    assert_eq!(with(|body| (body.blocks[0].end, body.insts[6].op) = (7, Op::Unreachable)), (Some(7), Fault::Lost));
    // Something that ends the block stands before the store.
    assert_eq!(with(|body| body.insts[6].op = Op::Unreachable), (Some(7), Fault::Lost));
    // Nothing leads to the block with the call.
    assert_eq!(with(|body| (body.insts[8].op, body.insts[8].words) = (Op::Abort, [0; 4])), (None, Fault::Unreached));
    // A block without its end, one that goes on beyond the last instruction, and an empty one.
    assert_eq!(with(|body| body.blocks[1].end -= 1), (None, Fault::NoEnd));
    assert_eq!(with(|body| body.blocks[1].end = 100), (None, Fault::NoEnd));
    assert_eq!(with(|body| (body.blocks[1].first, body.blocks[1].end) = (9, 9)), (None, Fault::NoEnd));
}

#[test]
fn other_flaws_are_found() {
    for (insts, fault) in [
        ("jump b1(v2) b1: return -", Fault::Arguments),
        ("jump b1(v2) b1: v7: i64 = param 0 return -", Fault::Arguments),
        ("jump b0(v0 v1 v2 v3 v4 v5)", Fault::WrongWay),
        ("jump b1(v2) b1: v7: i32 = param 1 return -", Fault::Misplaced),
        ("v6: i32 = param 6 return -", Fault::Arguments),
        ("v6: i32 = const 1 v7: i32 = param 7 return -", Fault::Misplaced),
        ("switch v2 [0 b1() 0 b1()] b1() b1: return -", Fault::Cases),
        ("switch v2 [4294967296 b1()] b1() b1: return -", Fault::Cases),
        ("branch.likely.unlikely v3 b1() b1() b1: return -", Fault::Flags),
        ("v6: i32 = atomic_load v0 a0 return -", Fault::Flags),
        ("v6: i32 = atomic_load.release v0 a0 return -", Fault::Flags),
        ("v6: i32 = atomic_swap.relaxed.volatile v0 v2 a0 return -", Fault::Flags),
        ("fence.relaxed return -", Fault::Flags),
        ("v6: i32+bool = atomic_compare_swap.sequential v0 v2 v2 a0 return -", Fault::Flags),
        ("prefetch v0 3 0 return -", Fault::NoSuch(Word::Number)),
        ("v6: i64 = size_of i32 return -", Fault::Parameters),
    ] {
        assert_eq!(flaw(&around(insts)).1, fault, "{insts}");
    }
    assert_eq!(flaw("concrete b0: abort").1, Fault::Incomplete);
    assert_eq!(flaw("concrete signature rust(i32) -> nothing b0: abort").1, Fault::Arguments);
    assert_eq!(flaw("concrete signature rust() -> nothing b0 cleanup: resume").1, Fault::WrongWay);
    let generic = "types \"1\" signature rust(t0) -> t0 b0: v0: t0 = param 0 return v0";
    assert_eq!(flaw(&format!("concrete {generic}")).1, Fault::Parameters);
    is_sound(&read(&format!("generic {generic}")));
}

/// A generator walks over the instructions once, so it has to meet every value before its uses.
#[test]
fn a_wrong_order_is_found() {
    // The value is known there, since the only way to b1 goes through b2. But b1 stands before.
    let early = "jump b2() b1: v7: i32 = neg v9 return - b2: v9: i32 = const 1 jump b1()";
    assert_eq!(flaw(&around(early)), (Some(7), Fault::Order));
    is_sound(&read(&around("jump b2() b2: v9: i32 = const 1 jump b1() b1: v7: i32 = neg v9 return -")));
    // A loop may go back, since its first block takes the new value as an argument.
    is_sound(&read(&around("jump b1(v2) b1: v7: i32 = param 0 v8: i32 = neg v7 branch v3 b1(v8) b2() b2: return -")));
    // Ordinary code behind a cleanup.
    let cold = "call.cleans l0 () rust() -> nothing b1() jump b2() b1 cleanup: resume b2: return -";
    let found = verify(&read(&around(cold))).expect_err("the cleanup does not come last");
    assert_eq!((found.fault, found.block), (Fault::Order, Some(Block(2))));
}

#[test]
fn a_check_can_only_pass_on_a_place_that_the_function_gets() {
    let check = |signature: &str, param: &str, place: &str| {
        format!(
            "concrete links \"1\" \"2\" signature rust(bool, {signature}
            b0: v0: bool = param 0 v1: {param} = param 1 check.leaves v0 panic(l0 {place} 0) - return -"
        )
    };
    is_sound(&read(&check("address) -> nothing located", "address", "-")));
    is_sound(&read(&check("address) -> nothing located", "address", "l1")));
    is_sound(&read(&check("address) -> nothing", "address", "l1")));
    assert_eq!(flaw(&check("address) -> nothing", "address", "-")), (Some(2), Fault::NotLocated));
    assert_eq!(flaw(&check("i64) -> nothing located", "i64", "l1")), (None, Fault::NotLocated));
}

#[test]
fn a_variable_that_is_nowhere_is_found() {
    for (insts, fault) in [
        ("breakpoint variable \"9\" is v7 v7: i32 = const 1 return -", Some(Fault::BeforeDefinition(Value(7)))),
        ("breakpoint v7: i32 = const 1 variable \"9\" is v7 return -", None),
        ("breakpoint variable \"9\" is s0 {0} return -", None),
        ("breakpoint variable \"9\" is s0 return -", Some(Fault::WrongType("where in the slot the variable is"))),
        ("breakpoint variable \"9\" is v0 {8 8} return -", None),
        (
            "breakpoint variable \"9\" is v1 {8} return -",
            Some(Fault::WrongType("a value, or the address from where the path goes on")),
        ),
    ] {
        assert_eq!(verify(&read(&around(insts))).err().map(|flaw| flaw.fault), fault, "{insts}");
    }
    let whole = read(&around("breakpoint variable \"9\" is v1 breakpoint variable \"9\" is v2 return -"));
    is_sound(&whole);
    let with = |change: fn(&mut Body)| {
        let mut body = whole.clone();
        change(&mut body);
        verify(&body).expect_err("a variable is wrong").fault
    };
    // Behind the end of the block, behind nothing, and not in their order.
    assert_eq!(with(|body| body.variables[1].from = Value(8)), Fault::Order);
    assert_eq!(with(|body| body.variables[1].from = Value(9)), Fault::Order);
    assert_eq!(with(|body| body.variables.swap(0, 1)), Fault::Order);
    // Numbers that lead nowhere.
    assert_eq!(with(|body| body.variables[0].home = Home::Value(Value(9))), Fault::NoSuch(Word::Value));
    assert_eq!(with(|body| body.variables[0].home = Home::Slot(Slot(1))), Fault::NoSuch(Word::Slot));
    assert_eq!(with(|body| body.variables[0].path = List(NONE)), Fault::NoSuch(Word::Numbers));
}

#[test]
fn structs_are_values_as_long_as_types_have_parameters() {
    let text = r#"
        generic types "1" "2" links "drop" "N" signature rust(t0, address) -> t1
        b0:
          v0: t0 = param 0
          v1: address = param 1
          v2: i32 = field v0 0 1
          v3: t0 = set_field v0 v2 0 0
          v4: i64 = size_of t0
          v5: i64 = offset_of t1 1 2
          v6: bool = needs_drop t1
          v7: i64 = known l1
          v8: address = element_address.in_bounds v1 t0 v7
          v9: address = field_address v8 t0 0 1
          set_variant v9 t1 1 a0
          v11: t1 = build (v2 v3) 1 0
          v12: i64 = discriminant v11
          drop.cleans v1 l0 b1(v3)
          return v11
        b1 cleanup:
          v15: t0 = param 0
          resume
    "#;
    struct Any;
    impl Names for Any {
        fn name(&self, _: Named, number: u32) -> String {
            number.to_string()
        }
        fn number(&mut self, _: Named, name: &str) -> Option<u32> {
            Some(name.len() as u32)
        }
    }
    let body = parse(text, &mut Any).unwrap_or_else(|error| panic!("{error}"));
    is_sound(&body);
    survives_the_text(&body);
}

#[test]
fn scopes_say_which_accesses_are_apart() {
    let body = read(
        "concrete scope a1 in a0 exclusive scope a2 in a0 scope a3 in a0 scope a4 in a1 scope a5 in a1 exclusive
        scope a6 in a2 exclusive b0: abort",
    );
    let apart = |a, b| {
        let one = body.apart(Scope(a), Scope(b));
        assert_eq!(one, body.apart(Scope(b), Scope(a)));
        one
    };
    // One of the two is exclusive.
    assert!(apart(1, 2));
    // Neither is.
    assert!(!apart(2, 3));
    // The same, and one inside of the other.
    assert!(!apart(1, 1) && !apart(0, 1) && !apart(1, 5) && !apart(0, 6));
    // What counts is where they part, not what is further below.
    assert!(apart(4, 3) && apart(4, 5) && apart(5, 6));
    assert!(!apart(6, 3));
}

// ---------------------------------------------------------------- random bodies

const TYPES: [Type; 6] = [Type::I8, Type::I32, Type::I64, Type::ADDRESS, Type::BOOL, Type::F64];

/// Writes bodies with branches, loops and unwinding.
struct Writer {
    random: Random,
    builder: Builder,
    /// How many instructions it may still write.
    left: usize,
    /// The cleanups, which come last. With the arguments of the edge and what is known before the call.
    later: Vec<(Block, Vec<Value>, Vec<Value>)>,
}

impl Writer {
    /// A value of this type that is known here, or a new number.
    fn some(&mut self, known: &mut Vec<Value>, ty: Type) -> Value {
        let fitting: Vec<_> = known.iter().copied().filter(|value| self.builder.body().inst(*value).ty == ty).collect();
        if !fitting.is_empty() && self.random.below(8) != 0 {
            return self.random.one(&fitting);
        }
        let bits = self.random.below(256) as u128;
        let value = self.builder.number(ty, if ty == Type::BOOL { bits & 1 } else { bits });
        known.push(value);
        value
    }

    fn values(&mut self, known: &mut Vec<Value>) -> Vec<Value> {
        (0..self.random.below(4))
            .map(|_| {
                let ty = self.random.one(&TYPES);
                self.some(known, ty)
            })
            .collect()
    }

    fn params(&mut self, like: &[Value], known: &mut Vec<Value>) {
        for value in like {
            let ty = self.builder.body().inst(*value).ty;
            known.push(self.builder.param(ty));
        }
    }

    fn call(&mut self, known: &mut Vec<Value>, cleanup: bool) {
        let args = self.values(known);
        let params = args.iter().map(|value| (self.builder.body().inst(*value).ty, Pass::Plain)).collect();
        let ty = self.random.one(&[Type::NOTHING, Type::I32, Type::tuple(&[Scalar::Address, Scalar::I64])]);
        let signature =
            SignatureData { convention: Convention::Rust, variadic: None, result: (ty, Pass::Plain), params };
        let signature = self.builder.signature(&signature);
        let list = self.builder.list(&args);
        let to = self.random.below(5) as u32;
        let link = self.builder.link(to);
        let (says, cold) = match self.random.below(4) {
            0 => (Flags::NEVER, NONE),
            1 => (Flags::ABORTS, NONE),
            2 if !cleanup => (Flags::LEAVES, NONE),
            _ if cleanup => (Flags::ABORTS, NONE),
            _ => {
                let args = self.values(known);
                let block = self.builder.block(true);
                let edge = self.builder.edge(block, &args);
                self.later.push((block, args, known.clone()));
                (Flags::CLEANS, edge.0)
            }
        };
        let value = self.builder.push(Op::Call, says, ty, [link.0, list.0, signature.0, cold]);
        if ty == Type::I32 {
            known.push(value);
        } else if !ty.is_nothing() {
            known.push(self.builder.push(Op::Part, Flags::NONE, Type::ADDRESS, [value.0, 0, 0, 0]));
        }
    }

    fn cleanups(&mut self) {
        for (block, args, mut known) in std::mem::take(&mut self.later) {
            self.builder.enter(block);
            self.params(&args, &mut known);
            self.straight(&mut known, true);
            self.builder.push(Op::Resume, Flags::NONE, Type::NOTHING, [0; 4]);
        }
    }

    /// Instructions without branches.
    fn straight(&mut self, known: &mut Vec<Value>, cleanup: bool) {
        for _ in 0..self.random.below(8) {
            self.left = self.left.saturating_sub(1);
            self.builder.at = self.random.below(3) as u32;
            let ty = self.random.one(&[Type::I8, Type::I32, Type::I64]);
            let value = match self.random.below(9) {
                0 | 1 => {
                    let (a, b) = (self.some(known, ty), self.some(known, ty));
                    let op = self.random.one(&[Op::Add, Op::Sub, Op::Mul, Op::Shr, Op::Min]);
                    self.builder.two(op, self.random.one(&[Flags::NONE, Flags::SIGNED]), ty, a, b)
                }
                2 => {
                    let (a, b) = (self.some(known, ty), self.some(known, ty));
                    self.builder.two(self.random.one(&[Op::Eq, Op::Ne, Op::Lt]), Flags::NONE, Type::BOOL, a, b)
                }
                3 => {
                    let (a, b) = (self.some(known, Type::F64), self.some(known, Type::F64));
                    self.builder.two(Op::FloatMul, Flags::ALGEBRAIC, Type::F64, a, b)
                }
                4 => {
                    let at = self.some(known, Type::ADDRESS);
                    let range = if self.random.below(2) == 0 { NONE } else { self.builder.range(1, 5).0 };
                    self.builder.push(Op::Load, Flags::align(8), ty, [at.0, 16, 0, range])
                }
                5 => {
                    let (at, value) = (self.some(known, Type::ADDRESS), self.some(known, ty));
                    self.builder.push(Op::Store, Flags::NONE, Type::NOTHING, [at.0, value.0, 0, -8i32 as u32]);
                    continue;
                }
                6 => {
                    let (at, n) = (self.some(known, Type::ADDRESS), self.some(known, Type::I64));
                    self.builder.push(Op::Index, Flags::IN_BOUNDS, Type::ADDRESS, [at.0, n.0, 24, 8])
                }
                7 => {
                    let (a, b) = (self.some(known, ty), self.some(known, ty));
                    let whether = self.some(known, Type::BOOL);
                    self.builder.push(Op::Select, Flags::NONE, ty, [whether.0, a.0, b.0, 0])
                }
                _ => {
                    self.call(known, cleanup);
                    continue;
                }
            };
            if self.random.below(4) == 0 {
                let (of, part) = (self.random.below(5) as u32, self.random.below(2) as u32 * 8);
                self.builder.variable(of, part, Home::Value(value), &[]);
            }
            known.push(value);
        }
    }

    /// What comes until control is in one place again.
    fn anything(&mut self, known: &mut Vec<Value>) {
        self.straight(known, false);
        while self.left > 0 {
            self.left = self.left.saturating_sub(4);
            match self.random.below(4) {
                0 => {
                    let args = self.values(known);
                    let whether = self.some(known, Type::BOOL);
                    let [one, other, after] = [false; 3].map(|cleanup| self.builder.block(cleanup));
                    let edges = [self.builder.edge(one, &args), self.builder.edge(other, &[])];
                    let words = [whether.0, edges[0].0, edges[1].0, 0];
                    self.builder.push(Op::Branch, Flags::NONE, Type::NOTHING, words);
                    let result = self.random.one(&TYPES);
                    for (block, args) in [(one, &args[..]), (other, &args[..0])] {
                        self.builder.enter(block);
                        let mut inside = known.clone();
                        self.params(args, &mut inside);
                        self.straight(&mut inside, false);
                        let value = self.some(&mut inside, result);
                        self.builder.jump(after, &[value]);
                    }
                    self.builder.enter(after);
                    known.push(self.builder.param(result));
                }
                1 => {
                    let first = self.some(known, Type::I64);
                    let [head, after] = [false; 2].map(|cleanup| self.builder.block(cleanup));
                    self.builder.jump(head, &[first]);
                    self.builder.enter(head);
                    known.push(self.builder.param(Type::I64));
                    self.straight(known, false);
                    let (whether, next) = (self.some(known, Type::BOOL), self.some(known, Type::I64));
                    let edges = [self.builder.edge(head, &[next]), self.builder.edge(after, &[])];
                    let words = [whether.0, edges[0].0, edges[1].0, 0];
                    self.builder.push(Op::Branch, Flags::LIKELY, Type::NOTHING, words);
                    self.builder.enter(after);
                }
                2 => {
                    let on = self.some(known, Type::I32);
                    let [one, after] = [false; 2].map(|cleanup| self.builder.block(cleanup));
                    let edges = [self.builder.edge(one, &[]), self.builder.edge(after, &[])];
                    let cases = self.builder.cases(&[(3, edges[0]), (0xffff_ffff, edges[1]), (4, edges[0])]);
                    let words = [on.0, cases.0, edges[1].0, 0];
                    self.builder.push(Op::Switch, Flags::NONE, Type::NOTHING, words);
                    self.builder.enter(one);
                    self.straight(&mut known.clone(), false);
                    self.builder.jump(after, &[]);
                    self.builder.enter(after);
                }
                _ => self.straight(known, false),
            }
        }
    }
}

fn random_body(seed: u64) -> Body {
    let builder = Builder::new(State::Concrete);
    let mut writer = Writer { random: Random(seed), builder, left: 40, later: Vec::new() };
    let params = TYPES[..3 + (seed >> 8) as usize % 4].iter().map(|ty| (*ty, Pass::Plain)).collect::<Vec<_>>();
    let first = writer.builder.block(false);
    writer.builder.enter(first);
    let mut known: Vec<_> = params.iter().map(|(ty, _)| writer.builder.param(*ty)).collect();
    let result = (Type::I32, Pass::Plain);
    let signature = SignatureData { convention: Convention::Rust, variadic: None, result, params };
    writer.builder.called_as(&signature, false);
    writer.anything(&mut known);
    let value = writer.some(&mut known, Type::I32);
    writer.builder.give_back(Some(value));
    writer.cleanups();
    writer.builder.finish()
}

#[test]
fn random_bodies_are_sound_and_survive_the_text() {
    let (mut blocks, mut cold) = (0, 0);
    for seed in seeds(1000) {
        let body = random_body(seed);
        if let Err(flaw) = verify(&body) {
            panic!("seed {seed:#x}: {flaw} in\n{}", print(&body, &Numbered));
        }
        survives_the_text(&body);
        blocks += body.blocks.len();
        cold += body.blocks.iter().filter(|block| block.cleanup).count();
    }
    // Otherwise this would say little.
    assert!(blocks > 5000 && cold > 500, "{blocks} blocks, {cold} for unwinding");
}

/// Whatever a sound body does, the interpreter comes to an end with it, and to the same one after its way through text.
#[test]
fn random_bodies_can_be_carried_out() {
    let (mut returned, mut unwound, mut undefined, mut endless) = (0, 0, 0, 0);
    for seed in seeds(3000) {
        let mut body = random_body(seed);
        // Some of the functions that it calls return, and the others panic.
        for link in &mut body.links {
            *link = if link.is_multiple_of(2) { world::NOTES } else { world::PANICS };
        }
        let params = body.signature(body.signature.expect("written above")).params;
        let [end, again] = [read(&print(&body, &Numbered)), body].map(|body| {
            let mut machine = world::machine([body], Numbers::Visible);
            let room = machine.world.address(0, world::ROOM, &mut machine.memory).expect("there is room");
            let room = machine.memory.offset(room, 24, true).expect("this is inside");
            let number = |ty: Type| Piece::number(seed as u128 >> 20 & mask(ty.as_scalar().expect("a scalar")));
            let arg = |ty: Type| if ty == Type::ADDRESS { room.into() } else { number(ty) };
            let args: Vec<_> = params.iter().map(|(ty, _)| arg(*ty)).collect();
            machine.run(0, &args)
        });
        assert_eq!(end, again, "seed {seed:#x}");
        match end {
            Ok(End::Returned(_)) => returned += 1,
            Ok(End::Unwound(_)) => unwound += 1,
            Err(failure) if failure.stop.is_undefined() => undefined += 1,
            Err(failure) if matches!(failure.stop, Stop::TooLong | Stop::Aborted) => endless += 1,
            Err(failure) => panic!("seed {seed:#x}: {failure}"),
        }
    }
    // Otherwise this would say little.
    let counts = [returned, unwound, undefined, endless];
    assert!(counts.iter().all(|count| *count > 50), "returned, unwound, undefined, endless: {counts:?}");
}

/// Damages a body so that it is certainly unsound. Says no if there is nothing to damage in this way.
type Damage = fn(&mut Body, &mut Random) -> bool;

/// One of the instructions that fit.
fn pick(body: &Body, random: &mut Random, fits: impl Fn(&Inst) -> bool) -> Option<usize> {
    let fitting: Vec<_> = (0..body.insts.len()).filter(|n| fits(&body.insts[*n])).collect();
    (!fitting.is_empty()).then(|| random.one(&fitting))
}

const DAMAGES: [(&str, Damage); 9] = [
    ("a use before its definition", |body, random| {
        // The writer puts no block before those that lead to it, so nothing that comes later is known.
        let Some(n) = pick(body, random, |inst| inst.op.row().words[0] == Word::Value) else { return false };
        let later: Vec<_> = (n..body.insts.len()).filter(|later| !body.insts[*later].ty.is_nothing()).collect();
        if later.is_empty() {
            return false;
        }
        body.insts[n].words[0] = random.one(&later) as u32;
        true
    }),
    ("a wrong result", |body, random| {
        let own = |inst: &Inst| matches!(inst.op, Op::Add | Op::Sub | Op::Mul | Op::Min | Op::Select | Op::FloatMul);
        let Some(n) = pick(body, random, own) else { return false };
        body.insts[n].ty = if body.insts[n].ty == Type::I32 { Type::I8 } else { Type::I32 };
        true
    }),
    ("a wrong operand", |body, random| {
        let Some(n) = pick(body, random, |inst| matches!(inst.op, Op::Load | Op::Store | Op::Index)) else {
            return false;
        };
        let ty = body.insts[body.insts[n].words[0] as usize].ty;
        // Any value that is known there: the first argument is an i8.
        body.insts[n].words[0] = 0;
        ty == Type::ADDRESS
    }),
    ("a call that says nothing about unwinding", |body, random| {
        let Some(n) = pick(body, random, |inst| inst.op == Op::Call) else { return false };
        body.insts[n].flags = Flags::NONE;
        true
    }),
    ("a cold edge that is gone", |body, random| {
        let has = |inst: &Inst| inst.op == Op::Call && inst.words[3] != NONE;
        let Some(n) = pick(body, random, has) else { return false };
        body.insts[n].words[3] = NONE;
        true
    }),
    ("a block without its end", |body, random| {
        let n = random.below(body.blocks.len());
        body.blocks[n].end -= 1;
        true
    }),
    ("a side effect behind the end", |body, random| {
        let changes = |inst: &Inst| matches!(inst.op.row().effect, Effect::Writes | Effect::Calls);
        let Some(n) = pick(body, random, changes) else { return false };
        // The instruction before it ends the block.
        if n == 0 || body.insts[n - 1].block != body.insts[n].block {
            return false;
        }
        let before = &mut body.insts[n - 1];
        (before.op, before.flags, before.ty, before.words) = (Op::Unreachable, Flags::NONE, Type::NOTHING, [0; 4]);
        true
    }),
    ("an edge without its last argument", |body, random| {
        // An edge is a block, the number of arguments, and these.
        let count = |inst: &Inst| inst.words[0] as usize + 1;
        let has = |inst: &Inst| inst.op == Op::Jump && body.words[count(inst)] != 0;
        let Some(n) = pick(body, random, has) else { return false };
        let at = count(&body.insts[n]);
        body.words[at] -= 1;
        true
    }),
    ("flags that mean nothing", |body, random| {
        let n = random.below(body.insts.len());
        body.insts[n].flags = body.insts[n].flags | Flags(0x4000);
        true
    }),
];

#[test]
fn random_damage_is_found() {
    for (what, damage) in DAMAGES {
        let mut done = 0;
        for seed in seeds(300) {
            let mut body = random_body(seed);
            if damage(&mut body, &mut Random(seed)) {
                done += 1;
                assert!(verify(&body).is_err(), "seed {seed:#x}: nobody noticed {what} in\n{body:#?}");
            }
        }
        assert!(done >= 100, "{what}: only {done} of 300 bodies could be damaged");
    }
}

/// Whatever is in the numbers, the verifier gives an answer. What it calls sound can be printed and read.
#[test]
fn no_number_makes_the_verifier_panic() {
    let (mut sound, mut flawed) = (0, 0);
    for seed in seeds(3000) {
        let mut body = random_body(seed);
        let mut random = Random(seed);
        for _ in 0..1 + random.below(3) {
            let number = random.one(&[0, 1, 2, 7, 31, 255, 1 << 16, 1 << 31, NONE - 1, NONE]);
            match random.below(6) {
                0 => {
                    let n = random.below(body.words.len());
                    body.words[n] = number;
                }
                1 => {
                    let n = random.below(body.blocks.len());
                    (body.blocks[n].first, body.blocks[n].end) = (number, random.below(50) as u32);
                }
                2 => {
                    let n = random.below(body.insts.len());
                    body.insts[n].block = Block(number);
                }
                3 => {
                    let n = random.below(body.insts.len());
                    body.insts[n].op = random.one(Op::ALL);
                }
                4 => {
                    let n = random.below(body.insts.len());
                    body.insts[n].flags = Flags(number as u16);
                }
                _ => {
                    let n = random.below(body.insts.len());
                    body.insts[n].words[random.below(4)] = number;
                }
            }
        }
        match verify(&body) {
            Ok(()) => {
                sound += 1;
                survives_the_text(&body);
            }
            Err(flaw) => {
                flawed += 1;
                assert!(!flaw.to_string().is_empty());
            }
        }
    }
    assert!(sound > 50 && flawed > 1000, "{sound} sound, {flawed} flawed");
}

/// A damaged text gives a body or an error.
#[test]
fn no_text_makes_the_parser_panic() {
    let (mut read, mut refused) = (0, 0);
    for seed in seeds(3000) {
        let mut random = Random(seed);
        // All seeds are odd.
        let whole = if seed % 4 == 1 { EXAMPLE.to_owned() } else { print(&random_body(seed), &Numbered) };
        let mut text = whole.into_bytes();
        for _ in 0..1 + random.below(3) {
            let at = random.below(text.len());
            match random.below(3) {
                0 => text.truncate(at.max(1)),
                1 => text[at] = random.one(b"0123456789 vbslat()[]{}-+.:=@,\"x\\\n"),
                _ => {
                    text.remove(at);
                }
            }
        }
        let text = String::from_utf8(text).expect("only ASCII");
        match parse(&text, &mut Numbered) {
            Ok(body) => {
                read += 1;
                // It may be unsound, but asking does no harm.
                let _ = verify(&body);
            }
            Err(error) => {
                refused += 1;
                assert!(error.line >= 1 && error.column >= 1);
            }
        }
    }
    assert!(read > 100 && refused > 1000, "{read} read, {refused} refused");
}

/// A function whose blocks, arguments and stores have little to do with why it fails.
const LARGE: &str = r#"
concrete
signature rust(i64, i8, i32 sign, bool) -> i64+i64
slot s0 nothing 32 8
b0:
  v0: i64 = param 0
  v1: i8 = param 1
  v2: i32 = param 2
  v3: bool = param 3
  v4: address = slot s0 +8
  store v4 v0 a0 +0
  v6: i64 = const 5
  branch v3 b1(v0 v6 v1) b2(v2)
b2:
  v8: i32 = param 0
  v9: i64 = extend.signed v8
  jump b1(v9 v0 v1)
b1:
  v11: i64 = param 0
  v12: i64 = param 1
  v13: i8 = param 2
  v14: i64 = add v11 v12
  store v4 v14 a0 +0
  v16: i64 = const 1
  v17: i64 = sub v12 v16
  v18: i64 = const 0
  v19: bool = lt.signed v18 v17
  branch v19 b1(v14 v17 v13) b3(v13)
b3:
  v21: i8 = param 0
  v22: i8 = const 11
  v23: i8 = shl v21 v22
  v24: i64 = extend v23
  v25: i64 = load v4 +0 a0 -
  v26: i64 = mul v24 v25
  v27: i64+i64 = tuple (v25 v26)
  return v27
"#;

#[test]
fn a_function_that_fails_is_shrunk_to_what_matters() {
    // As if a generator shifted 8 bits by the whole distance: the result differs if that is 8 or more.
    let mut tries = 0;
    let mut fails = |body: &Body, args: &[u128]| {
        tries += 1;
        let run = |body: Body| {
            let args: Vec<_> = args.iter().map(|arg| Piece::number(*arg)).collect();
            match world::machine([body], Numbers::Visible).run(0, &args) {
                Ok(End::Returned(pieces)) => pieces.iter().map(|piece| piece.as_number(8).ok()).collect::<Vec<_>>(),
                _ => Vec::new(),
            }
        };
        // Such a shift gives zero.
        let text = print(body, &Numbered);
        let line = text.lines().find(|line| line.contains(": i8 = shl "));
        let Some((name, _)) = line.and_then(|line| line.split_once(" = ")) else { return false };
        let is_far = text.contains(": i8 = const 11");
        let wrong = text.replace(line.unwrap_or_default(), &format!("{name} = const 0"));
        is_far && run(read(&text)) != run(read(&wrong))
    };
    let (body, args) = (read(LARGE), [100, 3, 7, 1]);
    is_sound(&body);
    assert!(fails(&body, &args));
    let (small, args) = shrink::shrink(&body, &args, &mut fails);
    assert!(fails(&small, &args), "the smallest function fails as well");
    // Two numbers, the shift and the return.
    let text = print(&small, &Numbered);
    assert!(small.insts.len() == 4 && small.blocks.len() == 1 && args.is_empty(), "{args:?} for\n{text}");
    assert!(tries < 1000, "{tries} tries");
}

#[test]
fn the_table_is_consistent() {
    let mut names = std::collections::HashSet::new();
    for op in Op::ALL {
        let row = op.row();
        assert!(names.insert(row.name), "{} is there twice", row.name);
        assert_ne!(row.name, "variable", "the text needs this word for something else");
        // The number of a word that goes on in the next ones.
        for (n, word) in row.words.iter().enumerate() {
            let rest =
                |count| row.words.get(n + 1..n + count).is_some_and(|rest| rest.iter().all(|w| *w == Word::Rest));
            match word {
                Word::Long => assert!(rest(2), "{}", row.name),
                Word::Bits => assert!(n == 0 && rest(4), "{}", row.name),
                _ => {}
            }
        }
        // Only what ends a block or unwinds has edges, and what unwinds has flags that say so.
        let has = |what| row.words.contains(&what);
        assert!(!has(Word::Edge) || row.effect == Effect::Ends, "{}", row.name);
        assert_eq!(has(Word::Cold), matches!(row.flags, FlagSet::Call | FlagSet::Check), "{}", row.name);
        if row.effect == Effect::Checks {
            assert!(has(Word::Panic) && has(Word::Cold), "{}", row.name);
        }
    }
}
