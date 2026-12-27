//! Edition 2021, where the temporaries of a block's last expression live longer than its variables.
#![no_std]
// rustc marks these temporaries only for this lint.
#![warn(tail_expr_drop_order)]

pub struct Loud<'a>(pub &'a mut u32);
impl Drop for Loud<'_> {
    fn drop(&mut self) {
        *self.0 = self.0.wrapping_add(1);
    }
}

fn peek(loud: &Loud<'_>) -> u32 {
    *loud.0
}

pub fn last_expression(count: &mut u32) -> u32 {
    let _before = 1;
    peek(&Loud(count))
}

pub fn deep(loud: &&Loud<'_>) -> u32 {
    *(**loud).0
}

/// A lint that is only a warning, for the comparison of messages.
pub fn unused(value: Option<u32>) {
    let forgotten = value;
}
