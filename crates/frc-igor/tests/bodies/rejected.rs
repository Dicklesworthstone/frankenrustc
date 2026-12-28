//! Type checking accepts all of these, so they have bodies. The borrow checker rejects them.
#![allow(dead_code, unused)]

pub fn no_value(flag: bool) -> u32 {
    let n: u32;
    if flag {
        n = 1;
    }
    n
}

pub fn moved(text: String) -> String {
    let other = text;
    text + &other
}

pub fn moved_in_a_loop(texts: &mut Vec<String>, text: String) {
    while texts.len() < 3 {
        texts.push(text);
    }
}

pub fn assigned_twice(flag: bool) -> u32 {
    let n = 1;
    if flag {
        n = 2;
    }
    n
}

pub fn borrowed_twice(text: &mut String) -> usize {
    let one = &mut *text;
    let two = &mut *text;
    one.push('a');
    two.len()
}

pub fn shared_and_unique(all: &mut Vec<u32>) {
    let first = &all[0];
    all.push(1);
    all.push(*first);
}

pub fn moved_while_borrowed(text: String) -> usize {
    let part = &text[..];
    drop(text);
    part.len()
}

pub fn too_short() -> usize {
    let long;
    {
        let text = String::from("a");
        long = &text;
    }
    long.len()
}

pub fn moved_in_a_guard(value: Option<String>) -> usize {
    match value {
        Some(text)
            if {
                drop(text);
                false
            } =>
        {
            1
        }
        Some(text) => text.len(),
        None => 0,
    }
}
