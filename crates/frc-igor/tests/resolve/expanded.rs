//! What only the expansion of a whole crate shows: procedural macros, macros of the compiler, and names that come late.
#![allow(dead_code, unused)]

#[macro_use]
extern crate makers;

use far::*;
use makers::keep;

pub mod far {
    pub struct Same;
    pub struct Other;
}

// The derive makes another `Same`, which counts more than the one behind the star.
#[derive(Same)]
pub struct Source;

pub const HERE: u8 = Same::HERE;
pub fn other(_: Other, _: Same) {}

#[derive(One, Clone, Debug, PartialEq, Default)]
#[keep]
#[helper(anything at all)]
pub struct Helped {
    #[helper]
    pub field: u8,
}

macro_rules! named {
    ($name:ident, $($arguments:tt)*) => {
        #[keep]
        pub fn $name() -> String {
            #[derive(One, Clone)]
            struct Inside;
            assert!(HERE == 1, "{} {}", concat!("a", 1), stringify!($name));
            format!($($arguments)*)
        }
    };
}
named!(first, "{0} {x} {}", { mod in_format {} 1 }, x = line!());
named!(second, "{}", { macro_rules! three { () => { 3 } } three!() });

cfg_select! {
    yes => { pub mod selected { pub use super::far::Other as Picked; } }
    _ => { compile_error!("`yes` is set"); }
}

#[test]
fn only_in_a_test_build() {
    mod in_test {}
    assert_eq!(first(), "1 39 1");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "no")]
    fn fails() {
        panic!("no {}", second());
    }

    #[test]
    fn may_fail() -> Result<(), std::fmt::Error> {
        Ok(())
    }
}
