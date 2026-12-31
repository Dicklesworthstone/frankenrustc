//! A search tree in an array: generic code, recursion and closures.
#![no_std]
#![no_main]

mod support;

use core::fmt::Debug;
use core::ops::ControlFlow;

use support::say;

struct Tree<K, V, const N: usize> {
    nodes: [Option<Node<K, V>>; N],
    count: usize,
}

struct Node<K, V> {
    key: K,
    value: V,
    sides: [Option<usize>; 2],
}

impl<K: Ord, V, const N: usize> Tree<K, V, N> {
    fn new() -> Self {
        Tree { nodes: [const { None }; N], count: 0 }
    }

    fn insert(&mut self, key: K, value: V) -> Result<Option<V>, (K, V)> {
        let mut at = (self.count > 0).then_some(0);
        let mut from = None;
        while let Some(index) = at {
            let node = self.nodes[index].as_mut().unwrap();
            let side = match key.cmp(&node.key) {
                core::cmp::Ordering::Less => 0,
                core::cmp::Ordering::Greater => 1,
                core::cmp::Ordering::Equal => return Ok(Some(core::mem::replace(&mut node.value, value))),
            };
            from = Some((index, side));
            at = node.sides[side];
        }
        let Some(place) = self.nodes.get_mut(self.count) else { return Err((key, value)) };
        *place = Some(Node { key, value, sides: [None; 2] });
        if let Some((index, side)) = from {
            self.nodes[index].as_mut().unwrap().sides[side] = Some(self.count);
        }
        self.count += 1;
        Ok(None)
    }

    /// Goes through the tree in order until `f` breaks. Returns how deep it was at most.
    fn each<B>(&self, f: &mut impl FnMut(&K, &V) -> ControlFlow<B>) -> ControlFlow<B, usize> {
        self.below((self.count > 0).then_some(0), f)
    }

    fn below<B>(&self, at: Option<usize>, f: &mut impl FnMut(&K, &V) -> ControlFlow<B>) -> ControlFlow<B, usize> {
        let Some(node) = at.and_then(|at| self.nodes[at].as_ref()) else { return ControlFlow::Continue(0) };
        let left = self.below(node.sides[0], f)?;
        f(&node.key, &node.value)?;
        let right = self.below(node.sides[1], f)?;
        ControlFlow::Continue(1 + left.max(right))
    }
}

fn show<K: Ord + Debug, V: Debug, const N: usize>(tree: &Tree<K, V, N>) {
    let depth = tree.each(&mut |key, value| {
        say!("  {key:?} = {value:?}");
        ControlFlow::<()>::Continue(())
    });
    say!("{} of {N}, {depth:?}", tree.count);
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let mut words = Tree::<&str, usize, 8>::new();
    for (n, word) in "the quick brown fox jumps over the lazy dog and runs".split(' ').enumerate() {
        match words.insert(word, n) {
            Ok(None) => {}
            Ok(Some(old)) => say!("{word} was {old}"),
            Err((word, n)) => say!("no place for {word} {n}"),
        }
    }
    show(&words);
    let mut numbers = Tree::<(i16, bool), [u8; 3], 40>::new();
    let mut n = 7i16;
    for round in 0..40u8 {
        n = n.wrapping_mul(1021).wrapping_add(331);
        let _ = numbers.insert((n, round % 2 == 0), [round, round / 2, round / 3]);
    }
    show(&numbers);
    let mut sum = 0i64;
    let found = numbers.each(&mut |key, value| {
        sum += i64::from(key.0);
        if key.0 > 0 { ControlFlow::Break(*value) } else { ControlFlow::Continue(()) }
    });
    say!("{found:?} {sum}");
    i32::from(numbers.count == 40)
}
