//! Threads, thread-local variables with destructors, and panics that are caught. The exit code is 42.

use std::cell::RefCell;
use std::collections::HashMap;

struct Loud(&'static str);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

thread_local! {
    static LOCAL: RefCell<Vec<Loud>> = const { RefCell::new(Vec::new()) };
}

fn main() {
    let words: HashMap<&str, usize> = ["linker", "loader"].iter().map(|word| (*word, word.len())).collect();
    println!("hello {}", words["linker"]);
    let thread = std::thread::spawn(|| {
        LOCAL.with(|local| local.borrow_mut().push(Loud("a thread's local")));
        LOCAL.with(|local| local.borrow().len())
    });
    assert_eq!(thread.join().unwrap(), 1);
    let caught = std::panic::catch_unwind(|| {
        let _loud = Loud("while unwinding");
        panic!("on purpose");
    });
    assert!(caught.is_err());
    std::process::exit(words.len() as i32 + 40);
}
