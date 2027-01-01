//! Methods and other values of traits, which can only be used where the trait is in scope.

#![allow(dead_code, unused_imports)]

mod shapes {
    pub trait Area {
        const SIDES: u32;
        fn area(&self) -> u32;
        fn twice(&self) -> u32 {
            // `Area` stands in the module around it.
            self.area() * 2
        }
    }

    pub trait Name {
        /// A type does not count, but the value of the same name in the trait below.
        type Area;
        fn name(&self) -> String;
    }

    pub trait Other {
        fn area(&self, _: u8) {}
    }

    impl Area for u8 {
        const SIDES: u32 = 1;
        fn area(&self) -> u32 {
            u32::from(*self)
        }
    }

    impl Other for u8 {}
}

mod without_a_name {
    use crate::shapes::Area as _;

    pub fn all(one: u8) -> u32 {
        one.area() + u8::SIDES
    }
}

mod by_globs {
    mod inner {
        pub use crate::shapes::{Area as Renamed, Name as Hidden};
    }
    use inner::*;
    trait Hidden {}

    pub fn all(one: u8) -> u32 {
        // `Hidden` is the one of this module.
        one.area().max(<u8>::SIDES)
    }
}

mod in_a_block {
    pub fn all(one: u8) -> u32 {
        let less = {
            use crate::shapes::Other;
            one.area(2);
            {
                trait Later {
                    fn later(&self) -> u32;
                }
                impl Later for u8 {
                    fn later(&self) -> u32 {
                        1
                    }
                }
                one.area(3);
                one.later()
            }
        };
        // An import counts in all of its block, also before it. So it stands in one of its own.
        {
            let more = one.area();
            use crate::shapes::Area;
            less + more + <u8 as Area>::area(&one).count_ones()
        }
    }
}

mod by_an_impl {
    struct Square(u32);

    impl crate::shapes::Area for Square {
        const SIDES: u32 = 4;
        fn area(&self) -> u32 {
            // The trait of the `impl` is in scope, although nothing here imports it.
            fn inner(one: &Square) -> u32 {
                one.twice()
            }
            if Self::SIDES > 4 { inner(self) } else { self.0 * self.0 }
        }
    }

    impl Square {
        fn side(&self) -> u32 {
            self.0
        }
        fn sides(&self) -> u32 {
            self.side()
        }
    }
}

macro_rules! call {
    ($on:expr, $name:ident) => {
        $on.$name()
    };
}

mod of_the_library {
    use std::fmt::Write;
    use std::io::prelude::*;

    pub fn all(mut text: String, mut from: &[u8]) -> usize {
        // The glob has another `Write`, which this one hides.
        write!(text, "a").unwrap();
        text.write_str("b").unwrap();
        from.read_to_string(&mut text).unwrap();
        let sum = text.bytes().map(usize::from).sum::<usize>();
        call!(text.clone(), len) + sum
    }
}
