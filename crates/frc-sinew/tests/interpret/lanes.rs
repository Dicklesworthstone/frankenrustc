//! A body whose operations on vectors were taken apart does the same as before.
//!
//! `FRC_ROUNDS` sets how many random functions there are, `FRC_SEED` which one comes first.

use frc_sinew::interpret::End;
use frc_sinew::interpret::memory::{Numbers, Piece};
use frc_sinew::ops::{Effect, Op};
use frc_sinew::*;

use crate::vectors::vectors;
use crate::world::machine;

/// The operations that still do something with the lanes of a vector.
pub fn left(body: &Body) -> Vec<Op> {
    let is_vector = |value: Value| body.inst(value).ty.lanes().is_some();
    let looks = |inst: &&Inst| {
        let passes_on = matches!(inst.op, Op::Param | Op::Undefined | Op::Opaque | Op::Load | Op::Store)
            || matches!(inst.op.row().effect, Effect::Calls | Effect::Ends);
        !passes_on && (inst.ty.lanes().is_some() || body.operands(inst).any(is_vector))
    };
    body.insts.iter().filter(looks).map(|inst| inst.op).collect()
}

fn number(name: &str, otherwise: u64) -> u64 {
    std::env::var(name).map_or(otherwise, |text| text.parse().expect("a number"))
}

#[test]
fn random_functions_do_the_same_lane_by_lane() {
    let first = number("FRC_SEED", 1);
    let mut found = [0_u32; Op::ALL.len()];
    for seed in first..first + number("FRC_ROUNDS", 400) {
        let body = vectors(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        body.insts.iter().for_each(|inst| found[inst.op as usize] += 1);
        let none = by_lane(&body, |_, _| false).expect("it has vectors");
        assert_eq!(left(&none), [], "seed {seed}");
        // A target that has some of the operations.
        let keeps = |op: Op| seed.wrapping_mul(0xd134_2543_de82_ef95) >> (op as u64 % 64) & 1 != 0;
        let some = by_lane(&body, |_, inst| keeps(inst.op)).unwrap_or_else(|| body.clone());
        assert!(left(&some).into_iter().all(keeps), "seed {seed}");

        let mut machine = machine([body, none, some], Numbers::Visible);
        for number in [0, 1, u128::from(seed.wrapping_mul(0xa076_1d64_78bd_642f))] {
            let [expected, others @ ..] = [0, 1, 2].map(|n| machine.run(n, &[Piece::number(number)]));
            assert!(matches!(expected, Ok(End::Returned(_))), "seed {seed} with {number}: {expected:?}");
            for (n, other) in others.iter().enumerate() {
                assert!(
                    matches!((&expected, other), (Ok(End::Returned(one)), Ok(End::Returned(other))) if one == other),
                    "seed {seed} with {number}, body {}: {other:?} instead of {expected:?}",
                    n + 1
                );
            }
        }
    }
    let of_lanes = Op::ALL.iter().filter(|op| (Op::Splat as usize..=Op::Scatter as usize).contains(&(**op as usize)));
    let missing: Vec<&Op> = of_lanes.filter(|op| found[**op as usize] == 0).collect();
    // These fold floats in one order. The examples have them.
    let folds = [Op::ReduceFloatAdd, Op::ReduceFloatMul, Op::ReduceFloatMin, Op::ReduceFloatMax];
    assert!(missing.iter().all(|op| folds.contains(op)), "no function has one of these: {missing:?}");
}
