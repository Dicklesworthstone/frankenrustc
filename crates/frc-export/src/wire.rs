//! Records as streams of little-endian 32-bit words.
//!
//! Every type of the format is declared once with [`wire!`]. The declaration yields the Rust type, its encoder, its
//! bounds-checked decoder and the walk over the identifiers it contains, so writer, reader and validator cannot
//! disagree about the layout.
//!
//! | Value | Words |
//! |---|---|
//! | `u32` or an identifier | one |
//! | `u64`, `u128` | two and four, the lowest bits first |
//! | `bool` | 0 or 1 |
//! | `Option` | 0, or 1 and then the value |
//! | `Vec` | the number of entries, and then the entries |
//! | a struct | its fields, in the order of the declaration |
//! | an enum | the number in front of the variant in the declaration, and then the fields of this variant |
//!
//! Nothing stands between two values. A record has to use up all of its words. An identifier is the number of a record in
//! its table, or of an entry in a list of the same body, and [`Space`] says in which.

use std::any::Any;
use std::fmt;

/// Why a file was refused. Offsets count words from the start of the record's section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The file is shorter than its own tables say.
    End { at: usize },
    /// A tag that this version does not define.
    Tag { what: &'static str, tag: u32, at: usize },
    /// A record did not use up exactly its own words.
    Length { what: &'static str, index: u32, expected: usize, used: usize },
    /// A number that is too large for the list it counts in.
    Range { what: &'static str, id: u32, limit: u32 },
    /// A record that refers to something the file does not hold.
    Dangling { record: &'static str, index: u32, to: Space, id: u32, limit: u32 },
    /// A type or constant that contains itself, or whose parts have parts and so on for more than [`DEEPEST`] steps.
    Deep { record: &'static str, index: u32 },
    /// A place in the source or a scope that leads outwards to one that is not before it.
    Order { record: &'static str, index: u32, to: u32 },
    /// Text that is not UTF-8.
    Text { id: u32 },
    /// The header is not one of ours, or of another version.
    Header(&'static str),
    /// Another version of the format.
    Version { found: u16, expected: u16 },
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fault::End { at } => write!(f, "the data ends early, at word {at}"),
            Fault::Tag { what, tag, at } => write!(f, "unknown tag {tag} for {what} at word {at}"),
            Fault::Length { what, index, expected, used } => {
                write!(f, "{what} {index} has {expected} words, but its contents take {used}")
            }
            Fault::Range { what, id, limit } => write!(f, "{what} {id} is out of range, there are {limit}"),
            Fault::Dangling { record, index, to, id, limit } => {
                write!(f, "{record} {index} refers to {to:?} {id}, but there are {limit}")
            }
            Fault::Deep { record, index } => {
                write!(f, "{record} {index} contains itself, or has parts of parts more than {DEEPEST} steps deep")
            }
            Fault::Order { record, index, to } => {
                write!(f, "{record} {index} leads outwards to {to}, which comes later")
            }
            Fault::Text { id } => write!(f, "string {id} is not UTF-8"),
            Fault::Header(why) => write!(f, "not an export file: {why}"),
            Fault::Version { found, expected } => {
                write!(f, "export format {found}, but this program reads format {expected}")
            }
        }
    }
}

impl std::error::Error for Fault {}

/// How many steps it takes at most from a type or constant to the last of its parts. Whoever follows one may call itself
/// for each step. The types of `rustc` end at its recursion limit, which is 128 unless a crate asks for more.
pub const DEEPEST: u32 = 1_000;

/// How deep lists can be inside of lists in one record. The format itself needs no more than five.
const MOST_LISTS: u32 = 16;

/// Reads words out of a byte slice.
pub struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
    /// The lists that the next word is in.
    lists: u32,
}

impl<'a> Cursor<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Cursor { bytes, at: 0, lists: 0 }
    }

    /// Words read so far.
    pub fn at(&self) -> usize {
        self.at
    }

    /// Words left.
    pub fn left(&self) -> usize {
        self.bytes.len() / 4 - self.at
    }

    pub fn word(&mut self) -> Result<u32, Fault> {
        let word = word_at(self.bytes, self.at).ok_or(Fault::End { at: self.at })?;
        self.at += 1;
        Ok(word)
    }
}

pub(crate) fn word_at(bytes: &[u8], index: usize) -> Option<u32> {
    let start = index.checked_mul(4)?;
    let four = bytes.get(start..start.checked_add(4)?)?;
    Some(u32::from_le_bytes([four[0], four[1], four[2], four[3]]))
}

/// The table or body-local list an identifier points into.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Space {
    Str,
    File,
    Span,
    Def,
    Ty,
    Const,
    Alloc,
    Abi,
    Body,
    Inst,
    Local,
    Block,
    Scope,
    TySlot,
    ConstSlot,
    LinkSlot,
}

/// A value with a place in the format.
pub trait Wire: Sized {
    fn put(&self, out: &mut Vec<u32>);
    fn get(from: &mut Cursor<'_>) -> Result<Self, Fault>;
    /// Reports every identifier inside this value.
    fn walk(&self, _visit: &mut dyn FnMut(Space, u32)) {}
    /// Shows every struct and enum inside this value, itself first.
    fn visit(&self, _see: &mut dyn FnMut(&dyn Part)) {}
}

/// A struct or enum of the format, as [`Wire::visit`] shows it. To get the value itself, go through `&dyn Any`.
pub trait Part: Any {
    /// The name of the type, and that of the variant, which is empty for a struct.
    fn name(&self) -> (&'static str, &'static str);
}

impl Wire for u32 {
    fn put(&self, out: &mut Vec<u32>) {
        out.push(*self);
    }
    fn get(from: &mut Cursor<'_>) -> Result<Self, Fault> {
        from.word()
    }
}

impl Wire for u64 {
    fn put(&self, out: &mut Vec<u32>) {
        out.extend([*self as u32, (*self >> 32) as u32]);
    }
    fn get(from: &mut Cursor<'_>) -> Result<Self, Fault> {
        Ok(u64::from(from.word()?) | u64::from(from.word()?) << 32)
    }
}

impl Wire for u128 {
    fn put(&self, out: &mut Vec<u32>) {
        (*self as u64).put(out);
        ((*self >> 64) as u64).put(out);
    }
    fn get(from: &mut Cursor<'_>) -> Result<Self, Fault> {
        Ok(u128::from(u64::get(from)?) | u128::from(u64::get(from)?) << 64)
    }
}

impl Wire for bool {
    fn put(&self, out: &mut Vec<u32>) {
        out.push(u32::from(*self));
    }
    fn get(from: &mut Cursor<'_>) -> Result<Self, Fault> {
        let at = from.at();
        match from.word()? {
            0 => Ok(false),
            1 => Ok(true),
            tag => Err(Fault::Tag { what: "bool", tag, at }),
        }
    }
}

impl<T: Wire> Wire for Option<T> {
    fn put(&self, out: &mut Vec<u32>) {
        self.is_some().put(out);
        if let Some(value) = self {
            value.put(out);
        }
    }
    fn get(from: &mut Cursor<'_>) -> Result<Self, Fault> {
        if bool::get(from)? { T::get(from).map(Some) } else { Ok(None) }
    }
    fn walk(&self, visit: &mut dyn FnMut(Space, u32)) {
        if let Some(value) = self {
            value.walk(visit);
        }
    }
    fn visit(&self, see: &mut dyn FnMut(&dyn Part)) {
        if let Some(value) = self {
            value.visit(see);
        }
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn put(&self, out: &mut Vec<u32>) {
        out.push(u32::try_from(self.len()).expect("a list with more than 2^32 entries"));
        for value in self {
            value.put(out);
        }
    }
    fn get(from: &mut Cursor<'_>) -> Result<Self, Fault> {
        let at = from.at();
        let len = from.word()? as usize;
        // Every entry takes at least one word, so a longer list cannot be honest. This also bounds the allocation.
        if len > from.left() {
            return Err(Fault::End { at });
        }
        // Whatever contains itself does so through a list, and reading it calls this again.
        if from.lists == MOST_LISTS {
            return Err(Fault::Range { what: "depth of lists", id: from.lists, limit: MOST_LISTS });
        }
        from.lists += 1;
        let mut list = Vec::with_capacity(len);
        for _ in 0..len {
            list.push(T::get(from)?);
        }
        from.lists -= 1;
        Ok(list)
    }
    fn walk(&self, visit: &mut dyn FnMut(Space, u32)) {
        for value in self {
            value.walk(visit);
        }
    }
    fn visit(&self, see: &mut dyn FnMut(&dyn Part)) {
        for value in self {
            value.visit(see);
        }
    }
}

/// Declares records of the format: structs, and enums whose variants carry their tag.
#[macro_export]
macro_rules! wire {
    () => {};
    ($(#[$m:meta])* enum $name:ident {
        $( $(#[$vm:meta])* $tag:literal $var:ident $({ $( $(#[$fm:meta])* $f:ident : $t:ty ),* $(,)? })? ),* $(,)?
    } $($rest:tt)*) => {
        $(#[$m])*
        #[derive(Clone, Debug, PartialEq, Eq, Hash)]
        pub enum $name { $( $(#[$vm])* $var $({ $( $(#[$fm])* $f: $t ),* })? ),* }
        impl $crate::Wire for $name {
            fn put(&self, out: &mut Vec<u32>) {
                match self { $( Self::$var $({ $($f),* })? => { out.push($tag); $( $( $f.put(out); )* )? } )* }
            }
            fn get(from: &mut $crate::Cursor<'_>) -> Result<Self, $crate::Fault> {
                let at = from.at();
                match from.word()? {
                    $( $tag => Ok(Self::$var $({ $( $f: $crate::Wire::get(from)? ),* })?), )*
                    tag => Err($crate::Fault::Tag { what: stringify!($name), tag, at }),
                }
            }
            fn walk(&self, _visit: &mut dyn FnMut($crate::Space, u32)) {
                match self { $( Self::$var $({ $($f),* })? => { $( $( $f.walk(_visit); )* )? } )* }
            }
            fn visit(&self, see: &mut dyn FnMut(&dyn $crate::Part)) {
                see(self);
                match self { $( Self::$var $({ $($f),* })? => { $( $( $f.visit(see); )* )? } )* }
            }
        }
        impl $crate::Part for $name {
            fn name(&self) -> (&'static str, &'static str) {
                (stringify!($name), match self { $( Self::$var { .. } => stringify!($var) ),* })
            }
        }
        impl $name {
            /// The names of all variants, for tests that ask whether each one occurs.
            pub const VARIANTS: &[&str] = &[$( stringify!($var) ),*];
        }
        $crate::wire! { $($rest)* }
    };
    ($(#[$m:meta])* struct $name:ident { $( $(#[$fm:meta])* $f:ident : $t:ty ),* $(,)? } $($rest:tt)*) => {
        $(#[$m])*
        #[derive(Clone, Debug, PartialEq, Eq, Hash)]
        pub struct $name { $( $(#[$fm])* pub $f: $t ),* }
        impl $crate::Wire for $name {
            fn put(&self, out: &mut Vec<u32>) { $( self.$f.put(out); )* }
            fn get(from: &mut $crate::Cursor<'_>) -> Result<Self, $crate::Fault> {
                Ok(Self { $( $f: $crate::Wire::get(from)? ),* })
            }
            fn walk(&self, _visit: &mut dyn FnMut($crate::Space, u32)) { $( self.$f.walk(_visit); )* }
            fn visit(&self, see: &mut dyn FnMut(&dyn $crate::Part)) {
                see(self);
                $( self.$f.visit(see); )*
            }
        }
        impl $crate::Part for $name {
            fn name(&self) -> (&'static str, &'static str) { (stringify!($name), "") }
        }
        $crate::wire! { $($rest)* }
    };
}

/// Declares identifier types: one word each.
macro_rules! ids {
    ($( $(#[$m:meta])* $name:ident in $space:ident ),* $(,)?) => { $(
        $(#[$m])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);
        impl Wire for $name {
            fn put(&self, out: &mut Vec<u32>) {
                out.push(self.0);
            }
            fn get(from: &mut Cursor<'_>) -> Result<Self, Fault> {
                from.word().map($name)
            }
            fn walk(&self, visit: &mut dyn FnMut(Space, u32)) {
                visit(Space::$space, self.0);
            }
        }
        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    )* };
}

ids! {
    /// A string of the export.
    StrId in Str,
    /// A source file.
    FileId in File,
    /// A source range.
    SpanId in Span,
    /// An item of this or another crate.
    DefId in Def,
    /// A type.
    TyId in Ty,
    /// A constant: a value, a parameter, or an expression not evaluated yet.
    ConstId in Const,
    /// Constant memory, or a function, vtable or static that constant memory points to.
    AllocId in Alloc,
    /// A calling convention with the way each argument travels.
    AbiId in Abi,
    /// A function body.
    BodyId in Body,
    /// A body with concrete types: what a call goes to.
    InstId in Inst,
    /// A local of a body. 0 is the return place, then the arguments.
    Local in Local,
    /// A basic block of a body.
    Block in Block,
    /// A source scope of a body.
    Scope in Scope,
    /// A type mentioned by a body. Each instance supplies its own list.
    TySlot in TySlot,
    /// A constant mentioned by a body. Each instance supplies its own list.
    ConstSlot in ConstSlot,
    /// A place where a body refers to other code. Each instance says what it refers to.
    LinkSlot in LinkSlot,
}
