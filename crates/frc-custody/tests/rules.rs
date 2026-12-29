//! One small body for each rule. The comparison with rustc on real programs is in `crates/frc-igor/tests/borrows.rs`.

use frc_custody::body::{
    Action, Block, Body, Borrow, Constant, ConstantFacts, Coroutine, Facts, Local, Operand, Part, Place, Plan, Pointer,
    STATIC, Slot, Step, Ty, TypeFacts, Value, Variable, Variance,
};
use frc_custody::{Accepted, Checker, Fault, Tiers};

const NUMBER: Ty = Ty(0);
const SHARED: Ty = Ty(1);
const UNIQUE: Ty = Ty(2);

const RESULT: Place = place(0);
const X: Place = place(1);
const Y: Place = place(2);
const A: Place = place(3);
const B: Place = place(4);
const C: Place = place(5);
const R: Place = place(6);
/// What `R` points to. The only step of all bodies here is a dereference.
const BEHIND_R: Place = Place { local: R.local, first: 0, len: 1 };
const ONE: Value = Value::Use(Operand::Constant(Constant(0), None));

const fn place(n: u32) -> Place {
    Place { local: Local(n), first: 0, len: 0 }
}

fn facts() -> Facts {
    let reference = |pointer| TypeFacts {
        variances: vec![Variance::Covariant],
        deref: Some((pointer, Part { ty: NUMBER, slots: Vec::new() })),
        ..TypeFacts::default()
    };
    Facts {
        types: vec![TypeFacts::default(), reference(Pointer::Shared), reference(Pointer::Unique)],
        constants: vec![ConstantFacts { ty: NUMBER, plan: Plan::default(), is_called: false }],
        ..Facts::default()
    }
}

/// `x` and `y` are numbers, `a`, `b` and `c` are `&i32`, and `r` is `&mut i32`. All but `y` are `mut`. For each block there
/// are its actions and its successors.
fn body(blocks: &[(&[Action], &[u32])]) -> Body {
    let types = [NUMBER, NUMBER, NUMBER, SHARED, SHARED, SHARED, UNIQUE];
    let variable = |(n, ty)| Variable { ty, is_mutable: n != 2, is_thread_local: false };
    let mut body = Body {
        locals: types.into_iter().enumerate().map(variable).collect(),
        steps: vec![Step::Deref],
        ends_locals: true,
        ..Body::default()
    };
    for (actions, successors) in blocks {
        let (point, successor) = (body.actions.len() as u32, body.successors.len() as u32);
        body.actions.extend_from_slice(actions);
        body.successors.extend_from_slice(successors);
        body.blocks.push(Block {
            points: point..body.actions.len() as u32,
            successors: successor..body.successors.len() as u32,
        });
    }
    body
}

fn check(is_flow_sensitive: bool, body: &Body) -> Result<Accepted, Fault> {
    let mut checker = Checker::default();
    checker.is_flow_sensitive = is_flow_sensitive;
    checker.check(&facts(), &[], body)
}

fn tiers(body: &Body) -> Result<Tiers, Fault> {
    check(false, body).map(|accepted| accepted.tiers)
}

fn shared(place: Place) -> Value {
    Value::Ref(Borrow::Shared, place)
}

fn copy(place: Place) -> Value {
    Value::Use(Operand::Copy(place))
}

#[test]
fn a_class_is_enough_if_nothing_of_it_is_alive() {
    let body = body(&[(
        &[
            Action::Assign(X, ONE),
            Action::Assign(A, shared(X)),
            Action::Look(A),
            Action::Assign(X, ONE),
            Action::Assign(RESULT, ONE),
            Action::Return,
        ],
        &[],
    )]);
    assert_eq!(tiers(&body), Ok(Tiers { by_class: 1, ..Tiers::default() }));
}

/// All three references are of one class. When `x` changes, only `b` is alive, and the loan of `x` never gets there.
#[test]
fn directions_tell_what_a_class_cannot() {
    let with_last_use = |last| {
        body(&[(
            &[
                Action::Assign(X, ONE),
                Action::Assign(Y, ONE),
                Action::Assign(B, shared(Y)),
                Action::Assign(C, copy(B)),
                Action::Assign(A, shared(X)),
                Action::Assign(C, copy(A)),
                Action::Assign(X, ONE),
                Action::Look(last),
                Action::Assign(RESULT, ONE),
                Action::Return,
            ],
            &[],
        )])
    };
    assert_eq!(tiers(&with_last_use(B)).map(|tiers| tiers.by_direction), Ok(1));
    assert_eq!(tiers(&with_last_use(C)), Err(Fault::Conflict { loan: 4, at: 6 }));
}

/// The loan of `x` gets into `c` in the second block only, and `x` changes in the third one.
#[test]
fn only_the_flow_tells_which_way_was_taken() {
    let body = body(&[
        (
            &[
                Action::Assign(X, ONE),
                Action::Assign(Y, ONE),
                Action::Assign(C, shared(Y)),
                Action::Assign(A, shared(X)),
                Action::Switch(Operand::Copy(Y)),
            ],
            &[1, 2],
        ),
        (&[Action::Assign(C, copy(A)), Action::Nothing], &[3]),
        (&[Action::Assign(X, ONE), Action::Nothing], &[3]),
        (&[Action::Look(C), Action::Assign(RESULT, ONE), Action::Return], &[]),
    ]);
    assert_eq!(check(false, &body).err(), Some(Fault::Conflict { loan: 3, at: 7 }));
    assert_eq!(check(true, &body).map(|accepted| accepted.tiers.by_flow), Ok(1));
}

/// `x` can be read between the borrow and the first use of the reference, but not changed.
#[test]
fn a_borrow_can_have_two_phases() {
    let with_between = |borrow, between| {
        body(&[(
            &[
                Action::Assign(X, ONE),
                Action::Assign(R, Value::Ref(borrow, X)),
                between,
                Action::Assign(BEHIND_R, ONE),
                Action::Assign(RESULT, ONE),
                Action::Return,
            ],
            &[],
        )])
    };
    let (read, write) = (Action::Consume(Operand::Copy(X)), Action::Assign(X, ONE));
    let conflict = Err(Fault::Conflict { loan: 1, at: 2 });
    assert!(tiers(&with_between(Borrow::TwoPhase, read)).is_ok());
    assert_eq!(tiers(&with_between(Borrow::TwoPhase, write)), conflict);
    assert_eq!(tiers(&with_between(Borrow::Unique, read)), conflict);
}

#[test]
fn a_value_is_there_once() {
    let moved_twice = body(&[(
        &[
            Action::Assign(X, ONE),
            Action::Assign(R, Value::Ref(Borrow::Unique, X)),
            Action::Consume(Operand::Move(R)),
            Action::Consume(Operand::Move(R)),
            Action::Return,
        ],
        &[],
    )]);
    assert_eq!(tiers(&moved_twice), Err(Fault::Moved(3)));
    let never_set = body(&[(&[Action::Consume(Operand::Copy(X)), Action::Return], &[])]);
    assert_eq!(tiers(&never_set), Err(Fault::Moved(0)));
}

#[test]
fn what_is_not_mut_gets_one_value() {
    let set = |place| {
        body(&[(&[Action::Assign(place, ONE); 2], &[1]), (&[Action::Assign(RESULT, ONE), Action::Return], &[])])
    };
    assert!(tiers(&set(X)).is_ok());
    assert_eq!(tiers(&set(Y)), Err(Fault::NotMutable(1)));
}

/// Returns its argument with another region. The caller has to know that the first region outlives the second one.
#[test]
fn regions_of_a_signature_need_a_reason() {
    let mut body = body(&[(&[Action::Assign(place(0), copy(place(1))), Action::Return], &[])]);
    body.locals.truncate(2);
    body.locals.iter_mut().for_each(|local| local.ty = SHARED);
    body.arguments = 1;
    body.signature = vec![(Local(0), vec![Slot::universal(1)]), (Local(1), vec![Slot::universal(0)])];
    body.universals = vec![Vec::new(), Vec::new()];
    assert_eq!(tiers(&body), Err(Fault::Outlives(1, 2)));
    // The function around a closure may know more.
    body.outer = Some(2);
    assert_eq!(check(false, &body).map(|accepted| accepted.needs.outlives), Ok(vec![(1, 2)]));
    body.outer = None;
    body.universals[0].push(Slot::universal(1));
    assert!(tiers(&body).is_ok());
}

/// Like [`body`], for a coroutine that hands out and is given numbers.
fn coroutine(is_movable: bool, blocks: &[(&[Action], &[u32])]) -> Body {
    let number = || Part { ty: NUMBER, slots: Vec::new() };
    let coroutine = Coroutine { yields: number(), resumes_with: number(), is_movable };
    Body { coroutine: Some(coroutine), ..body(blocks) }
}

const STOP: Action = Action::Yield { value: Operand::Constant(Constant(0), None), given: Y };

/// What is borrowed would move together with a coroutine that waits, if that is allowed.
#[test]
fn a_coroutine_that_may_move_borrows_nothing_of_its_own() {
    let with = |is_movable, borrow: Action, later: Action| {
        let mut body = coroutine(
            is_movable,
            &[
                (&[Action::Assign(X, ONE), borrow, STOP], &[1, 2]),
                (&[later, Action::Assign(RESULT, ONE), Action::Return], &[]),
                (&[Action::Dropped], &[]),
            ],
        );
        // So `r` points to something outside.
        body.arguments = 6;
        body.locals[2].is_mutable = true;
        tiers(&body).map(|_| ())
    };
    let conflict = Err(Fault::Conflict { loan: 1, at: 2 });
    let (own, outside) = (Action::Assign(A, shared(X)), Action::Assign(A, shared(BEHIND_R)));
    assert_eq!(with(true, own, Action::Look(A)), conflict);
    assert_eq!(with(false, own, Action::Look(A)), Ok(()));
    assert_eq!(with(true, own, Action::Look(X)), Ok(()), "the reference is not used any more");
    assert_eq!(with(true, outside, Action::Look(A)), Ok(()));
    // It does not matter that the reference was not used yet.
    let two_phase = Action::Assign(R, Value::Ref(Borrow::TwoPhase, X));
    assert_eq!(with(true, two_phase, Action::Assign(BEHIND_R, ONE)), conflict);
    assert_eq!(with(false, two_phase, Action::Assign(BEHIND_R, ONE)), Ok(()));
}

/// The variables of a coroutine end with it, also if it is dropped while it waits.
#[test]
fn a_loan_ends_before_a_waiting_coroutine_does() {
    let mut body = coroutine(
        false,
        &[
            (&[Action::Assign(X, ONE), Action::Assign(A, shared(X)), STOP], &[1, 2]),
            (&[Action::Assign(RESULT, ONE), Action::Return], &[]),
            (&[Action::Dropped], &[]),
        ],
    );
    assert!(tiers(&body).is_ok());
    // Now the caller chooses how long the reference is alive.
    body.universals = vec![Vec::new()];
    body.signature = vec![(A.local, vec![Slot::universal(0)])];
    assert!(matches!(tiers(&body), Err(Fault::Conflict { loan: 1, .. })));
    body.blocks[0].successors = 1..2;
    assert_eq!(tiers(&body), Err(Fault::Conflict { loan: 1, at: 5 }));
    // The same if being dropped is the only end that it has, and if nothing but that touches what is borrowed.
    body.arguments = 1;
    body.actions[0] = Action::Nothing;
    body.actions[4] = Action::Nothing;
    assert_eq!(tiers(&body), Err(Fault::Conflict { loan: 1, at: 5 }));
}

/// A coroutine can be dropped during a drop that waits. No drop does so here, and what would come next is not checked.
#[test]
fn nothing_flows_along_the_way_out_of_a_drop() {
    let with = |has_way_out, later: &[Action]| {
        let drop = Action::Drop { place: Y, is_replaced: false, has_way_out };
        let blocks: [(&[Action], &[u32]); 3] = [
            (&[Action::Assign(X, ONE), Action::Assign(A, shared(X)), drop], &[1, 2]),
            (&[Action::Assign(RESULT, ONE), Action::Return], &[]),
            (&[later, &[Action::Dropped]].concat(), &[]),
        ];
        tiers(&coroutine(false, &blocks)).map(|_| ())
    };
    let conflict = [Action::Assign(X, ONE), Action::Look(A)];
    assert_eq!(with(false, &conflict), Err(Fault::Conflict { loan: 1, at: 5 }));
    assert_eq!(with(true, &conflict), Ok(()));
    let no_value = [Action::Consume(Operand::Copy(C))];
    assert_eq!(with(false, &no_value), Err(Fault::Moved(5)));
    assert_eq!(with(true, &no_value), Ok(()));
}

#[test]
fn a_coroutine_is_given_a_value_for_the_one_it_yields() {
    let with_later = |later| {
        let stop = Action::Yield { value: Operand::Move(R), given: C };
        let mut body = coroutine(
            false,
            &[
                (&[Action::Assign(X, ONE), Action::Assign(R, Value::Ref(Borrow::Unique, X)), stop], &[1, 2]),
                (&[Action::Look(later), Action::Assign(RESULT, ONE), Action::Return], &[]),
                (&[Action::Dropped], &[]),
            ],
        );
        let coroutine = body.coroutine.as_mut().expect("it is one");
        coroutine.yields = Part { ty: UNIQUE, slots: vec![STATIC] };
        coroutine.resumes_with = Part { ty: SHARED, slots: vec![STATIC] };
        // Nothing has to end, so that only the values matter here.
        body.ends_locals = false;
        tiers(&body).map(|_| ())
    };
    assert_eq!(with_later(C), Ok(()));
    assert_eq!(with_later(R), Err(Fault::Moved(3)));
}

/// Hands out what it was given. The caller has to know that the region of the one outlives that of the other.
#[test]
fn a_coroutine_hands_out_no_more_than_its_signature_says() {
    let stop = Action::Yield { value: Operand::Copy(C), given: C };
    let mut body = coroutine(
        true,
        &[(&[stop], &[1, 2]), (&[Action::Assign(RESULT, ONE), Action::Return], &[]), (&[Action::Dropped], &[])],
    );
    let shared = |n| Part { ty: SHARED, slots: vec![Slot::universal(n)] };
    body.arguments = 6;
    body.universals = vec![Vec::new(), Vec::new()];
    body.coroutine = Some(Coroutine { yields: shared(1), resumes_with: shared(0), is_movable: true });
    assert_eq!(tiers(&body), Err(Fault::Outlives(1, 2)));
    body.universals[0].push(Slot::universal(1));
    assert!(tiers(&body).is_ok());
}
