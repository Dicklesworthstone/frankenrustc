//! Trait goals for the table in `src/table.rs`. It once answered the first three wrongly, all found in real libraries.
use std::cell::Cell;
use std::collections::HashMap;
use std::fmt::Debug;

/// The clause is about a compound type, and nothing is known about its parts.
pub struct Both<A, B>(Option<(A, B)>);

impl<A, B> Clone for Both<A, B>
where
    (A, B): Clone,
{
    fn clone(&self) -> Self {
        Both(self.0.clone())
    }
}

/// The header of an implementation has an associated type inside of a function pointer.
pub trait Strict {
    type Object: ?Sized;
}

impl Strict for dyn Debug {
    type Object = dyn Debug + Send;
}

pub struct Entry<F>(pub F);

pub trait Node {}

impl Node for Entry<fn(&<dyn Debug as Strict>::Object)> {}

pub fn node(entry: &Entry<fn(&(dyn Debug + Send))>) -> &dyn Node {
    entry
}

/// The bound of an associated type is about an associated type of its own.
pub trait Target {
    type Component: TryFrom<u8, Error: Into<String>>;
}

pub fn component<T: Target>(byte: u8) -> Result<T::Component, String> {
    T::Component::try_from(byte).map_err(Into::into)
}

fn send<T: Send + ?Sized>(_: &T) {}

fn copy<T: Copy>(_: T) {}

fn cloned<T: Debug + Clone>(it: &T) -> T {
    it.clone()
}

pub trait Mine {}

impl Mine for u8 {}

impl<T: Clone> Mine for Vec<T> {}

impl<A: Mine, B: Mine> Mine for (A, B) {}

fn mine<T: Mine>(_: T) {}

pub struct Tree {
    pub name: String,
    pub children: Vec<Tree>,
}

pub fn all(cell: &Cell<u8>, tree: &Tree, map: &HashMap<String, Vec<u32>>) -> usize {
    send("text");
    send(tree);
    send(&|| tree.name.len());
    copy(&cell);
    mine((vec![cloned(&"a")], 3u8));
    let doubled: Vec<usize> = map.values().flat_map(|all| all.iter().map(|one| *one as usize * 2)).collect();
    doubled.iter().sum::<usize>() + tree.children.len()
}

pub fn first<I: IntoIterator>(all: I) -> Option<I::Item> {
    all.into_iter().next()
}
