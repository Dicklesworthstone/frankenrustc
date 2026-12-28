//! Needs a function that nobody has.

unsafe extern "C" {
    safe fn nowhere();
}

#[inline(never)]
fn caller() {
    nowhere();
}

fn main() {
    caller();
}
