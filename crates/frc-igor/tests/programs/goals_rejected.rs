//! rustc says no to all four goals. A table that says yes to one of them has to be noticed.
use std::cell::Cell;

fn send<T: Send>(_: T) {}

fn copy<T: Copy>(_: &T) {}

pub fn all(cell: &Cell<u8>, unique: &mut u8, text: &String) {
    send(cell);
    send(std::rc::Rc::new(1u8));
    copy(&unique);
    copy(text);
}
