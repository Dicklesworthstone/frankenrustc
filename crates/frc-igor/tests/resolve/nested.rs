//! What every name here means is written down by hand in `tests/resolve.rs`.
#![feature(decl_macro)]
#![no_std]

macro_rules! thing {
    () => {
        pub struct Outside;
    };
}

mod quiet {
    macro_rules! thing {
        () => {
            pub struct Inside;
        };
    }
    thing!();
}

thing!();

mod shapes {
    pub struct Round {}
    fn area() {}
    pub mod deep {
        pub use super::Round as Ring;
        pub use super::*;
    }
}

use shapes::Round as Direct;
use shapes::deep::*;

macro_rules! outer {
    ($module:ident, $inner:ident) => {
        mod $module {
            macro_rules! $inner {
                ($name:ident) => {
                    pub enum $name {
                        One,
                    }
                    pub fn made() {}
                };
            }
            $inner!(Kind);
        }
        pub use $module::made;
    };
}
outer!(first, build);

macro clean($name:ident) {
    pub static HIDDEN: u8 = 1;
    pub static $name: u8 = 2;
}
clean!(HIDDEN);

create!();
mod tools {
    macro_rules! make {
        () => {
            pub trait Late {}
        };
    }
    pub(crate) use make;
}
use tools::make as create;
