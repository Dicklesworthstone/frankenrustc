//! To find out whether the last two `impl`s overlap, one has to know `<Just<_> as Filter>::Match`. The first one has it, if
//! its clause holds, and that is about the same type again.

pub trait Filter {
    type Match;
}

impl<T: Fn(Self::Match)> Filter for T {
    type Match = u8;
}

pub trait Rule {}

pub struct Just<F: Filter>(pub F);

impl<T: Filter> Rule for T {}

impl<T: Filter> Rule for Just<T> {}
