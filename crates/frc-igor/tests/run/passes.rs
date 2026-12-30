//! Calls the functions of `passing` with one value of each type, and lets that call the same functions here.
#![feature(portable_simd)]
#![allow(improper_ctypes_definitions)]

use passing::here;

mod mine {
    use passing::functions;

    passing::all!(functions);
}

macro_rules! compare {
    ($($name:ident: $ty:ty = $value:expr;)*) => {
        $({
            let value = here::$name::value;
            println!("{}: {:?} {:?}", stringify!($name), here::$name::back(value()), here::$name::c_back(value()));
            println!("{}", here::$name::among(-1, value(), 0.5, value(), 0x8001, value(), 1 << 63, -0.25));
            println!("{}", here::$name::c_among(-1, value(), 0.5, value(), 0x8001, value(), 1 << 63, -0.25));
            let v = value;
            println!("{}", here::$name::many(v(), v(), v(), v(), v(), v(), v(), v(), v(), 0.75, v(), 0x82));
            println!("{}", here::$name::c_many(v(), v(), v(), v(), v(), v(), v(), v(), v(), 0.75, v(), 0x82));
            println!("{}", here::$name::ask(mine::$name::back, mine::$name::c_back));
            println!("{}", mine::$name::ask(here::$name::back, here::$name::c_back));
        })*
    };
}

fn main() {
    println!("misplaced: {:?}", passing::misplaced());
    passing::all!(compare);
}
