//! Names in signatures and bodies. What each of them means is written down in `tests/resolve.rs`.
#![allow(unused, non_upper_case_globals)]

const LIMIT: u8 = 9;
static COUNT: u8 = 3;
fn count() -> u8 {
    COUNT
}

pub enum Shape {
    Round(u8),
    Flat { side: u8 },
    Nothing,
}
use Shape::{Nothing, Round};

fn shadows(count: u8) -> u8 {
    let count = count + self::count();
    let other = {
        let count = |count: u8| count;
        fn other() -> u8 {
            self::count()
        }
        count(other())
    };
    count + other
}

fn patterns(shape: &Shape, number: u8) -> u8 {
    match (shape, number) {
        (Round(LIMIT), _) => LIMIT,
        (Nothing, limit @ LIMIT) => limit,
        (Round(side) | Shape::Flat { side }, 0) => *side,
        (_, count) if count > 5 => count,
        _ => number,
    }
}

struct Pair<A, const N: usize = 2> {
    first: A,
    rest: [A; N],
}

trait Known: Sized {
    type Kind: Default;
    const SIZE: usize;
    fn make() -> Self::Kind {
        <Self as Known>::Kind::default()
    }
}

impl<A: Clone, const N: usize> Known for Pair<A, N>
where
    A: Default,
{
    type Kind = u8;
    const SIZE: usize = N;
    fn make() -> u8 {
        const N: u8 = LIMIT;
        fn inner<A>(first: A) -> A {
            first
        }
        inner::<Self::Kind>(N) + u8::MAX
    }
}

impl<A: Copy> Pair<A, LIMIT_OF_PAIRS> {
    fn swap(self) -> Self {
        let Self { first, rest } = self;
        Self { first: rest[0], rest: [first; LIMIT_OF_PAIRS] }
    }
}
const LIMIT_OF_PAIRS: usize = 1;

fn jumps(mut n: u8) -> u8 {
    'a: loop {
        'b: while let Some(next) = n.checked_sub(1) {
            n = next;
            'a: for n in 0..n {
                if n == 3 {
                    continue 'a;
                } else if n == 4 {
                    break 'b;
                }
            }
            continue 'a;
        }
        break 'a;
    }
    n
}

fn macros() -> u8 {
    let x = 1;
    macro_rules! before {
        ($name:ident) => {{
            let y = x;
            $name + y
        }};
    }
    let x = 2;
    let y = 3;
    before!(y) + x
}

mod outer {
    pub fn far() {}
    pub mod inner {
        fn near() {
            use super::far as close;
            close();
            super::super::outer::far();
            let Some(far) = Some(1) else { return };
            if let 1 = far
                && let far = 2
            {
                let _: [u8; {
                    const far: usize = 2;
                    far
                }] = [far; 2];
            }
        }
    }
}
