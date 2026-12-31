//! A program that was made with a macro and a build script. Neither of them belongs to it any more when it runs.

use macros::Described;

#[derive(Described)]
struct Plain;

#[derive(Described)]
#[expect(dead_code)]
enum Several {
    First(u8),
    Second { of: Plain },
}

fn main() {
    println!("{}\n{}\nfor {}", Plain::described(), Several::described(), env!("BUILT_FOR"));
}
