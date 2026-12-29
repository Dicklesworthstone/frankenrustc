//! Borrowed values that live as long as the program, next to very similar ones that do not. The comment says which rule of
//! rustc decides.

#![allow(unused, static_mut_refs, unconditional_panic, arithmetic_overflow)]

use std::cell::Cell;
use std::ops::Range;

pub struct Pair {
    pub one: u32,
    pub two: &'static [u32],
}

pub struct Loud(pub u32);

impl Drop for Loud {
    fn drop(&mut self) {}
}

pub union Bits {
    pub whole: u32,
    pub cell: std::mem::ManuallyDrop<Cell<u32>>,
}

pub static NUMBERS: [u32; 3] = [1, 2, 3];
pub static OTHER: &u32 = &NUMBERS[1];
pub static BEHIND: &[u32] = &NUMBERS;
const EMPTY: Cell<u32> = Cell::new(0);
const NONE: Option<Cell<u32>> = None;
const SOME: Option<Cell<u32>> = Some(Cell::new(1));
const QUIET: Option<Loud> = None;

const fn double(n: u32) -> u32 {
    n * 2
}

// Simple values, and values in values.

pub fn plain() -> &'static u32 {
    &7
}

pub fn array() -> &'static [u32] {
    &[1, 2, 3]
}

pub fn nested() -> &'static Pair {
    &Pair { one: 1, two: &[4, 5] }
}

pub fn deep() -> &'static &'static &'static [&'static str; 2] {
    &&&["a", "b"]
}

pub fn repeated() -> &'static [[u8; 4]; 2] {
    &[[0; 4]; 2]
}

pub fn several() -> (&'static u32, &'static str, &'static (u32, char), &'static [u8; 2]) {
    (&1, "text", &(2, 'x'), b"ab")
}

pub fn generic<T>() -> &'static Option<Vec<T>> {
    // A type that may need a drop, but the value does not.
    &None
}

pub fn part() -> &'static u32 {
    &(1, 2).1
}

pub fn used_twice() -> (&'static u32, u32) {
    let x = &5;
    (x, *x + *&6)
}

pub fn written() -> &'static Option<&'static str> {
    &None::<&'static str>
}

pub fn function() -> &'static fn(u32) -> u32 {
    &(double as fn(u32) -> u32)
}

pub fn closure() -> &'static dyn Fn(u32) -> u32 {
    &|n| n + 1
}

// Mutable borrows: only of nothing.

pub fn nothing() -> &'static mut [String] {
    &mut []
}

pub fn something(n: usize) -> u32 {
    let all: &mut [u32] = &mut [1, 2];
    all[n] = 3;
    all[0]
}

// Values that can change behind a shared reference, or do something when they go away.

pub fn cells() -> u32 {
    let one = &Cell::new(1);
    let two = &EMPTY;
    let three: &'static Option<Cell<u32>> = &NONE;
    let four = &SOME;
    let five: &'static Option<Cell<u32>> = &None;
    one.set(2);
    one.get() + two.get() + three.is_some() as u32 + four.is_some() as u32 + five.is_some() as u32
}

pub fn drops() -> u32 {
    let one = &Loud(1);
    let two: &'static Option<Loud> = &None;
    let three: &'static Option<Loud> = &QUIET;
    let four = &Some(Loud(2));
    one.0 + two.is_some() as u32 + three.is_some() as u32 + four.is_some() as u32
}

pub fn unions() -> u32 {
    let bits = &Bits { whole: 1 };
    unsafe { bits.whole }
}

// Operators that may fail.

pub fn operators() -> [&'static i32; 6] {
    [&(1 + 2), &(3 * 4), &-5, &(7 / 2), &(-8 % 3), &(1 << 3)]
}

pub fn wrong_operators(n: i32) -> i32 {
    let by_zero = &(1 / 0);
    let too_big = &(i32::MIN / -1);
    let unknown = &(1 / n);
    let fine: &'static i32 = &(5 / -1);
    let overflows = &(i32::MAX + 1);
    by_zero + too_big + unknown + fine + overflows
}

pub fn compared() -> (&'static bool, bool) {
    let function = double as fn(u32) -> u32;
    (&(1 < 2), *&(function as *const () == std::ptr::null()))
}

pub fn exposed() -> usize {
    *&(double as fn(u32) -> u32 as usize)
}

// Indices.

pub fn indexed(n: usize) -> u32 {
    let inside: &'static u32 = &[1, 2, 3][1];
    let outside = &[1, 2, 3][5];
    let unknown = &[1, 2, 3][n];
    inside + outside + unknown
}

// Calls: a few functions of the library promise that they do not fail. Of others only constants can be made.

pub fn called() -> (&'static usize, &'static Range<u32>, u32) {
    (&std::mem::size_of::<u64>(), &(1..5), *&double(2))
}

pub const FROM_CALL: &u32 = &double(4);
pub const FROM_NEW: &Range<u32> = &Range { start: double(1), end: 9 };
pub static FROM_STATIC: &[u32] = &[double(5), double(6)];
pub const ONLY_SOMETIMES: u32 = {
    let mut n = 0;
    while n < 3 {
        n += *&double(n + 1);
    }
    if n > 100 { *&double(8) } else { *&double(9) }
};
pub const INLINE: u32 = const { *&double(10) };

pub fn in_inline() -> &'static u32 {
    const { &(double(3) + 1) }
}

// Statics: only other statics can read them.

pub static FROM_OTHER: &[u32; 3] = &[NUMBERS[0], NUMBERS[1], 9];

pub fn address() -> (&'static u32, &'static &'static [u32]) {
    (&NUMBERS[0], &BEHIND)
}

pub static mut CHANGES: u32 = 1;

pub fn changes() -> u32 {
    unsafe { *&(CHANGES + 1) }
}

thread_local! {
    static LOCAL: u32 = const { 3 };
}

pub fn local() -> u32 {
    LOCAL.with(|local| *local + *&4)
}

// Where the borrow is.

pub fn in_branches(n: u32) -> &'static [u32] {
    match n {
        0 => &[],
        1 => &[1],
        2 if *&double(n) > 3 => &[2, 2],
        _ => {
            let mut last: &[u32] = &[9];
            for _ in 0..n {
                last = &[8, 8, 8];
            }
            last
        }
    }
}

pub fn from_arguments(n: u32) -> u32 {
    let x = 3;
    let sum = &(n + 1);
    let own = &x;
    let both = &[x, 4];
    *sum + *own + both[0]
}

pub fn formatted(n: u32) -> String {
    format!("{n} of {} and {:?}", 10, [1, 2])
}

pub fn raw() -> *const u32 {
    &raw const *&12
}

pub trait HasNumber {
    const NUMBER: u32;
    const CELL: Option<Cell<u32>> = None;
}

pub fn from_trait<T: HasNumber>() -> u32 {
    let number: &'static u32 = &T::NUMBER;
    // What the constant of a trait has in it is not known, so its type decides.
    let cell = &T::CELL;
    *number + cell.is_some() as u32
}

// What the value of a constant has in it. The types of all of these allow a cell, or something to drop.

type MayCell = Option<Cell<u32>>;
type MayDrop = Option<Loud>;

const fn no_cell() -> MayCell {
    None
}

/// Only the type of what a function returns is known.
pub const CELL_FROM_CALL: MayCell = no_cell();
pub const CELL_IN_A_BRANCH: MayCell = if double(1) > 3 { SOME } else { None };
pub const NO_CELL_IN_BRANCHES: MayCell = if double(1) > 3 { NONE } else { None };

/// A variable that had a cell in it once keeps it.
pub const CELL_BEFORE: MayCell = {
    let mut value = SOME;
    value = None;
    value
};

/// The second round sees what the first has left.
pub const CELL_IN_A_LOOP: MayCell = {
    let (mut n, mut last, mut result) = (0, None, None);
    while n < 3 {
        result = last;
        last = SOME;
        n += 1;
    }
    result
};

/// In each round it is a new variable.
pub const NO_CELL_AFTER_A_LOOP: MayCell = {
    let (mut n, mut result) = (0, None);
    while n < 3 {
        let inner: MayCell;
        if n == 2 {
            inner = None;
            result = inner;
        } else {
            let other = SOME;
        }
        n += 1;
    }
    result
};

/// Behind `&mut`, a variable can get any value. So it can behind `&`, if its type has a cell in it.
pub const CELL_BEHIND_UNIQUE: MayCell = {
    let mut value = None;
    let behind = &mut value;
    value
};
pub const CELL_BEHIND_SHARED: MayCell = {
    let value = None;
    let behind = &value;
    value
};

pub const CELL_IN_ANOTHER_FIELD: MayCell = {
    let both = (SOME, None);
    both.1
};
pub const NO_CELL_IN_RESULT: (MayCell, bool) = {
    let other = SOME;
    (None, other.is_some())
};
pub const CELL_IN_UNION: Bits = {
    let mut bits = Bits { whole: double(1) };
    bits.whole = 3;
    bits
};
pub const NO_CELL_REPEATED: [MayCell; 2] = [const { if double(1) > 3 { None } else { NONE } }; 2];

pub const DROP_IN_A_BRANCH: MayDrop = if double(1) > 3 { Some(Loud(1)) } else { None };
pub const NO_DROP_IN_BRANCHES: MayDrop = if double(1) > 3 { QUIET } else { None };

/// A variable has nothing to drop after its value has moved away.
pub const NO_DROP_AFTER_MOVE: MayDrop = {
    let mut value = Some(Loud(1));
    std::mem::forget(value);
    value = None;
    value
};

pub struct Holder<T>(T);

impl<T> Holder<T> {
    pub const NOTHING: Option<T> = if double(1) > 3 { None } else { None };
    /// Nobody computes it, and without a result its type decides.
    pub const NO_RESULT: Option<Cell<T>> = loop {};
}

pub fn quiet_constants<T: 'static>() -> (&'static Option<T>, [&'static MayCell; 3], [&'static MayDrop; 2]) {
    (
        &Holder::<T>::NOTHING,
        [&NO_CELL_IN_BRANCHES, &NO_CELL_AFTER_A_LOOP, &NO_CELL_IN_RESULT.0],
        [&NO_DROP_IN_BRANCHES, &NO_DROP_AFTER_MOVE],
    )
}

pub fn other_constants<T>() -> bool {
    let cells = [&CELL_FROM_CALL, &CELL_IN_A_BRANCH, &CELL_BEFORE, &CELL_IN_A_LOOP, &CELL_BEHIND_UNIQUE];
    let more = [&CELL_BEHIND_SHARED, &CELL_IN_ANOTHER_FIELD];
    let drops = &DROP_IN_A_BRANCH;
    let never = || Holder::<T>::NO_RESULT.is_some();
    cells[0].is_some() || more[0].is_some() || drops.is_some() || never()
}

// Constants without a name. rustc computes the value of a variant early, and that of a constant in a type even earlier. So
// it has consumed the bodies by the time we compare them.

const fn early(n: u32) -> u32 {
    n + 1
}

#[repr(u32)]
pub enum Valued {
    One = 1,
    Computed = *&early(2),
}

pub struct Numbered<const N: u32>;

impl HasNumber for Numbered<{ early(3) }> {
    const NUMBER: u32 = double(3);
}

impl HasNumber for Numbered<{ const { early(4) } }> {
    const NUMBER: u32 = double(4);
}

/// Each of these is a `const { … }`. rustc makes a sum for a field in a field, and its parts are no expressions.
pub fn offsets() -> [usize; 3] {
    type Nested = (u8, (u16, Pair));
    [std::mem::offset_of!(Pair, two), std::mem::offset_of!(Nested, 1.1), std::mem::offset_of!(Nested, 1.1.two)]
}
