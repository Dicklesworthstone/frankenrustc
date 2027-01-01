//! Lifetimes that are written and left out, in types of this crate and of others.

#![allow(dead_code, mismatched_lifetime_syntaxes, unused_lifetimes)]

use std::borrow::Cow;
use std::fmt::{Debug, Formatter};
use std::slice::Iter;
use std::str::Chars;

struct Words<'t, 's: 't> {
    text: &'t &'s str,
    /// The type of another crate does not say here how many lifetimes it has.
    chars: Option<fn(&str) -> Chars>,
}

impl<'t, 's> Words<'t, 's> {
    fn text(&self, _: &str) -> &str {
        self.text
    }

    fn letters(&self) -> Chars {
        self.text.chars()
    }

    fn of<'a>(text: &'a &'s str) -> Words<'a, 's>
    where
        's: 'a,
    {
        Words { text, chars: None }
    }
}

impl Debug for Words<'_, '_> {
    fn fmt(&self, f: &mut Formatter) -> std::fmt::Result {
        let text: &str = self.text;
        f.write_str(text)
    }
}

trait Lend {
    type Lent<'a>
    where
        Self: 'a;

    fn lend(&mut self) -> Self::Lent<'_>;
}

impl<T> Lend for Vec<T> {
    type Lent<'a>
        = Iter<'a, T>
    where
        T: 'a;

    fn lend(&mut self) -> Iter<T> {
        self.iter()
    }
}

macro_rules! first {
    ($name:ident, $life:lifetime) => {
        fn $name<'a, $life>(one: &'a str, _: &$life str) -> &'a str {
            one
        }
    };
}
first!(first, 'b);

fn shorter<F>(text: Cow<str>, of: F) -> usize
where
    F: for<'a> Fn(&'a str, &str) -> &'a str,
{
    const EMPTY: &str = "";
    of(&text, EMPTY).len()
}

async fn later(text: &str, _: &dyn Debug) -> &'static str {
    let _ = |one: &u8| *one;
    let _ = text;
    "later"
}
