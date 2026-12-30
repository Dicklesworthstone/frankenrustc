//! The interpreter: its arithmetic against that of the processor, every operation with each way to fail, calls, and
//! threads.
//!
//! `FRC_SAMPLES` says how many samples of each operation are compared where there are too many to compare all.
#![feature(f16, f128, float_minimum_maximum, signed_bigint_helpers, uint_carryless_mul)]

mod calls;
mod examples;
mod lanes;
mod numbers;
#[path = "../support/mod.rs"]
mod support;
mod threads;
#[path = "../support/vectors.rs"]
mod vectors;
#[path = "../support/world.rs"]
mod world;

use frc_sinew::{Body, Numbered, parse};

fn read(text: &str) -> Body {
    parse(text, &mut Numbered).unwrap_or_else(|error| panic!("{error} in\n{text}")) // ubs:ignore - a test fails here
}
