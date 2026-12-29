//! A program of edition 2021. What the last expression of a block or an `if let` makes lives longer there, and `rustc` notes
//! in the bodies where the next edition changes that.

#![warn(if_let_rescope, tail_expr_drop_order)]

use std::cell::RefCell;

pub struct Loud(pub u32);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("{}", self.0);
    }
}

impl Loud {
    pub fn get(&self) -> u32 {
        self.0
    }

    pub fn half(&self) -> Option<u32> {
        (self.0 % 2 == 0).then_some(self.0 / 2)
    }
}

pub fn last_expression(cell: &RefCell<Vec<Loud>>) -> u32 {
    let first = Loud(1);
    let second = Loud(2);
    first.get() + second.get() + Loud(3).get() + cell.borrow().len() as u32
}

pub fn in_a_block() -> u32 {
    let outer = {
        let inner = Loud(1);
        inner.get() + Loud(2).get()
    };
    outer + 1
}

pub fn if_let() -> u32 {
    if let Some(half) = Loud(4).half() { half } else { Loud(5).get() }
}

pub async fn number(loud: &Loud) -> u32 {
    loud.0
}

/// The note is on the way of unwinding too.
pub async fn waits_in_the_last_expression(n: u32) -> u32 {
    let first = Loud(n);
    number(&first).await + number(&Loud(2)).await + Loud(3).get()
}

pub async fn waits_twice(n: u32) -> u32 {
    let sum = {
        let _kept = Loud(n);
        match number(&Loud(1)).await {
            0 => number(&Loud(2)).await,
            other => other + Loud(3).get(),
        }
    };
    let _last = Loud(sum);
    if let Some(half) = Loud(sum).half() { number(&Loud(half)).await } else { sum }
}
