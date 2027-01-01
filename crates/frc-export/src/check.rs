//! What an export has to keep to, beyond its form.
//!
//! [`file`](crate::file) describes the container and [`record`](crate::record) the contents. [`Export::check`] shows that
//! a file has this form and that each reference leads somewhere. Such a file can still make a generator read behind the
//! end of a value, or hand on a number that nobody has written. So whoever makes code from a file goes through
//! [`Tables::checked`], which asks for every [`Rule`]. A file that breaks one is refused, and the [`Flaw`] says where.
//!
//! No rule asks for more than `rustc` itself does, with one exception: types may not be more than [`DEEPEST`] parts deep,
//! which takes a program that raises the limit of `rustc` itself. Nor does any rule show that a program means what its
//! source says. That a method call leads to the right one of two functions of the same type is something that only `rustc`
//! can say.
//!
//! The rules for bodies and layouts follow the checks that `rustc` has for its own, at 6f5af70d5 (MIT or Apache-2.0):
//! - `compiler/rustc_mir_transform/src/validate.rs`
//! - `compiler/rustc_ty_utils/src/layout/invariant.rs`

mod bodies;
mod values;

use std::collections::{HashMap, HashSet};
use std::fmt;

use crate::*;

macro_rules! rules {
    ($( $(#[$doc:meta])* $name:ident ),* $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub enum Rule { $( $(#[$doc])* $name ),* }

        impl Rule {
            pub const ALL: &[Rule] = &[$( Rule::$name ),*];
        }
    };
}

rules! {
    /// The file has the form that [`file`](crate::file) and [`record`](crate::record) describe. Every reference leads
    /// somewhere, and nothing contains itself.
    Form,
    /// There is at most one layout for a type, one record for a struct, enum, union or static, one place for a span that
    /// reports one, and one function of this crate for a symbol.
    Single,
    /// A value holds its parts. They have layouts of their own, lie inside of it and not on top of each other, and are
    /// aligned. None of them contains a value of the same type again. Only the last one can be without a size, and then the
    /// value has none either. What travels in registers has a size, and it is as large as the value. The layout of a built-in
    /// type is that of its kind, and that of a struct, enum or union has the fields that the type was declared with.
    Layout,
    /// A constant is a number as large as its type, or leads to memory that holds as much as the type needs.
    Constant,
    /// The pointers in constant memory lie in it, one behind the other, and so do the bytes without a value. A list of
    /// functions says of its type what the layout says.
    Memory,
    /// The memory of a static is as large and as aligned as its type.
    Static,
    /// Each argument and result travels in a way that fits its layout, and alignments are powers of two.
    Convention,
    /// A function that this crate has the code of has a symbol, a convention, and a body in its final form, which belongs to
    /// the same item. Its arguments and its result are those of the convention. Its types have layouts, mention no
    /// parameter, and are what the body says once the parameters are replaced. An intrinsic has a signature instead of all
    /// this.
    Instance,
    /// Every function of this crate is in a codegen unit, and every static in a unit has its memory here.
    Unit,
    /// Nothing leads to the first block. Only unwinding leads from an ordinary block to a cleanup, and nothing leads back.
    /// Cleanups do not return, and nothing else resumes unwinding.
    Edge,
    /// A final body has none of the constructs that only borrow checking needs.
    Construct,
    /// Each link slot is for one construct of the body, of the kind that it says, and leads to something of that kind.
    Link,
    /// A block that is marked as one that never runs is one that only a switch on a constant leads to, and only for another
    /// value, or a block like it.
    Dead,
    /// On every way to a use, the local has got a value and its storage has not ended. Dropping asks for one such way.
    Defined,
    /// Each step to a place exists in the layout of what it starts from, and has the type that it says.
    Place,
    /// What is stored in a place has the type of the place.
    Type,
    /// Operations and conversions get what they are made for: numbers, pointers or functions.
    Operation,
    /// A call hands over what the convention of the function or the signature of the intrinsic asks for, and its result has
    /// the right type. A call that has to say where it is has a place to report.
    Call,
    /// A switch is on a number, has one target for each value and one more, and its values differ and fit the type.
    Switch,
    /// Assembly mentions only operands and labels that it has.
    Assembly,
}

/// The reason why a file is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flaw {
    pub rule: Rule,
    pub at: At,
    pub why: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum At {
    File,
    /// A record, by its table and number.
    Record(&'static str, u32),
    /// A statement of a body, or its end if there are only so many, and the instance that it is wrong for, if it is right
    /// for others.
    Code {
        body: BodyId,
        inst: Option<InstId>,
        block: Block,
        statement: u32,
    },
}

impl fmt::Display for Flaw {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.at {
            At::File => {}
            At::Record(table, index) => write!(f, "{table} {index}: ")?,
            At::Code { body, inst, block, statement } => {
                write!(f, "Body {}", body.0)?;
                if let Some(inst) = inst {
                    write!(f, " for Instance {}", inst.0)?;
                }
                write!(f, ", block {}, statement {statement}: ", block.0)?;
            }
        }
        write!(f, "{} (rule {:?})", self.why, self.rule)
    }
}

impl std::error::Error for Flaw {}

impl From<Fault> for Flaw {
    fn from(fault: Fault) -> Flaw {
        Flaw { rule: Rule::Form, at: At::File, why: fault.to_string() }
    }
}

/// A rule and how it is broken. Whoever knows the place makes a [`Flaw`] of it.
pub(crate) type Broken = (Rule, String);
pub(crate) type Checked<T = ()> = Result<T, Broken>;

/// Breaks a rule unless a condition holds.
macro_rules! need {
    ($rule:ident, $cond:expr, $($why:tt)+) => {
        if !$cond {
            return Err(($crate::check::Rule::$rule, format!($($why)+)));
        }
    };
}
pub(crate) use need;

/// How much there was to check, so that nobody takes an empty file for a good one.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Found {
    pub instances: usize,
    /// The places in them that were followed through the layouts.
    pub places: usize,
}

/// What a pointer carries beside the address.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Beside {
    Nothing,
    Length,
    Functions,
}

/// Asks for every [`Rule`] but that of the form, which tables have that exist.
///
/// [`Checker::new`] asks for everything that is not about one body. Then the bodies do not depend on each other, and threads
/// can share them. Whoever does that reports the flaw of the first body that has one, as [`Checker::all`] does.
pub struct Checker<'t, 'a> {
    pub(crate) t: &'t Tables<'a>,
    pub(crate) statics: HashMap<DefId, Static>,
    /// The spans that have a record of the place they report.
    pub(crate) callers: HashSet<SpanId>,
    /// The constants that are values of their type.
    pub(crate) values: Vec<bool>,
    /// The type of conditions, if the crate has any.
    pub(crate) bool_: Option<TyId>,
    /// By type: where its values end.
    ends: Vec<End>,
    /// By body: the instances that are made from it.
    made: Vec<Vec<InstId>>,
}

/// Where the last byte is that a field has. Behind it there is only padding.
#[derive(Clone, Copy)]
enum End {
    Unknown,
    /// Somebody waits for its parts.
    Asked,
    At(u64),
}

/// Notes where a rule is broken.
fn at<T>(table: &'static str, index: u32, result: Checked<T>) -> Result<T, Flaw> {
    result.map_err(|(rule, why)| Flaw { rule, at: At::Record(table, index), why })
}

fn once(is_first: bool, what: &str, which: impl fmt::Debug) -> Checked {
    need!(Single, is_first, "{what} {which:?}");
    Ok(())
}

/// Whether two ranges, given by where they begin and how long they are, have a byte in common.
fn overlap(one: (u64, u64), other: (u64, u64)) -> bool {
    one.0 < other.0 + other.1 && other.0 < one.0 + one.1
}

impl<'t, 'a> Checker<'t, 'a> {
    /// Checks everything but the bodies.
    pub fn new(t: &'t Tables<'a>) -> Result<Self, Flaw> {
        let mut checker = Checker {
            t,
            statics: HashMap::new(),
            callers: HashSet::new(),
            values: Vec::new(),
            bool_: t.types.iter().position(|ty| *ty == Type::Bool).map(|at| TyId(at as u32)),
            ends: vec![End::Unknown; t.types.len()],
            made: vec![Vec::new(); t.export.table::<Body>().len() as usize],
        };
        checker.single()?;
        checker.tables()?;
        checker.units()?;
        checker.instances()?;
        Ok(checker)
    }

    pub fn bodies(&self) -> impl Iterator<Item = BodyId> + use<> {
        (0..self.made.len() as u32).map(BodyId)
    }

    /// The instances that are made from a body. The time for the body grows with their number.
    pub fn made(&self, id: BodyId) -> &[InstId] {
        &self.made[id.index()]
    }

    /// Checks a body for every instance that is made from it.
    pub fn body(&self, id: BodyId) -> Result<Found, Flaw> {
        let (body, made) = (self.t.export.table::<Body>().get(id.0)?, self.made(id));
        let mut found = Found { instances: made.len(), places: 0 };
        // Earlier forms are for people who compare them, and nobody makes code from them.
        if body.phase != Phase::Runtime {
            let Some(inst) = made.first() else { return Ok(found) };
            let why = format!("its body {} is in the form {:?}", id.0, body.phase);
            return Err(Flaw { rule: Rule::Instance, at: At::Record("Instance", inst.0), why });
        }
        let whole = bodies::Whole::new(self, &body, id)?;
        for inst in made {
            let instance = &self.t.instances[inst.index()];
            if let Some(filled) = &instance.filled {
                found.places += whole.instance(*inst, instance, filled)?;
            }
        }
        Ok(found)
    }

    /// Checks the bodies one after the other.
    pub fn all(&self) -> Result<Found, Flaw> {
        self.bodies().try_fold(Found::default(), |mut all, id| {
            let found = self.body(id)?;
            all.instances += found.instances;
            all.places += found.places;
            Ok(all)
        })
    }

    fn single(&mut self) -> Result<(), Flaw> {
        let x = &self.t.export;
        let mut seen = vec![false; self.t.types.len()];
        for (n, layout) in (0..).zip(x.table::<Layout>().iter()) {
            let ty = layout?.ty;
            at("Layout", n, once(!std::mem::replace(&mut seen[ty.index()], true), "a second layout of", ty))?;
        }
        let mut seen = HashSet::new();
        for (n, adt) in (0..).zip(x.table::<Adt>().iter()) {
            let def = adt?.def;
            at("Adt", n, once(seen.insert(def), "a second record of", def))?;
        }
        for (n, one) in (0..).zip(x.table::<Static>().iter()) {
            let one = one?;
            let def = one.def;
            at("Static", n, once(self.statics.insert(def, one).is_none(), "a second record of", def))?;
        }
        for (n, caller) in (0..).zip(x.table::<Caller>().iter()) {
            let span = caller?.span;
            at("Caller", n, once(self.callers.insert(span), "a second place for", span))?;
        }
        let mut seen = HashSet::new();
        for (n, instance) in (0..).zip(&self.t.instances) {
            if let Some(symbol) = instance.symbol.filter(|_| instance.here) {
                let symbol = self.t.str(symbol);
                at("Instance", n, once(seen.insert(symbol), "a second function with the symbol", symbol))?;
            }
        }
        Ok(())
    }

    fn tables(&mut self) -> Result<(), Flaw> {
        let t = self.t;
        let meta = &t.meta;
        let target = || {
            if meta.verdict == Verdict::Rejected {
                // Such a file says why the crate is wrong, and nothing else.
                let is_empty = t.instances.is_empty() && t.export.table::<Unit>().is_empty();
                need!(Instance, is_empty, "code of a crate that `rustc` rejects");
                return Ok(());
            }
            need!(Layout, matches!(meta.pointer_bytes, 4 | 8), "pointers of {} bytes", meta.pointer_bytes);
            if let Some(location) = meta.location {
                self.fields_of_a_location(location)?;
            }
            need!(Call, self.callers.is_empty() || meta.location.is_some(), "places to report, but no type for them");
            if let Some(Entry { main, start, .. }) = &meta.entry {
                for inst in [Some(main), start.as_ref()].into_iter().flatten() {
                    let one = &t.instances[inst.index()];
                    need!(Instance, one.symbol.is_some() && one.abi.is_some(), "the program begins with {inst:?}");
                }
            }
            Ok(())
        };
        at("Meta", 0, target())?;
        for (n, layout) in (0..).zip(t.export.table::<Layout>().iter()) {
            at("Layout", n, self.layout_of(&layout?))?;
        }
        self.parts_of_parts()?;
        for (n, alloc) in (0..).zip(&t.allocs) {
            at("Alloc", n, self.memory(alloc))?;
        }
        for (n, one) in (0..).zip(&t.consts) {
            let is_value = at("Const", n, self.constant(one))?;
            self.values.push(is_value);
        }
        for (n, one) in (0..).zip(t.export.table::<Static>().iter()) {
            at("Static", n, self.static_(&one?))?;
        }
        for (n, abi) in (0..).zip(&t.abis) {
            at("Abi", n, self.convention(abi))?;
        }
        Ok(())
    }

    /// Who reports a place writes the first three fields of this type: a pointer with a length, and two numbers.
    fn fields_of_a_location(&self, ty: TyId) -> Checked {
        let fields = match &self.layout(ty).map_err(|why| (Rule::Layout, why))?.shape {
            Shape::Struct { fields } => fields.as_slice(),
            _ => &[],
        };
        let size = |n: usize| self.t.layout(fields.get(n)?.ty).map(|layout| layout.size);
        let pointer = u64::from(self.t.meta.pointer_bytes);
        let fits = [size(0), size(1), size(2)] == [Some(2 * pointer), Some(4), Some(4)];
        need!(Layout, fits, "{} is no place in the source", self.name(ty));
        Ok(())
    }

    /// The layout of a type that somebody needs.
    pub(crate) fn layout(&self, ty: TyId) -> Result<&'t Layout, String> {
        self.t.layout(ty).ok_or_else(|| format!("{} has no layout", self.name(ty)))
    }

    pub(crate) fn ty(&self, ty: TyId) -> &'t Type {
        &self.t.types[ty.index()]
    }

    /// For messages. Without the name, if that has too many parts for anybody to read.
    pub(crate) fn name(&self, ty: TyId) -> String {
        // A part counts as often as the name has it. A type that has each of its parts twice can be small and still have a
        // name that fills the whole memory.
        let mut left = vec![(Space::Ty, ty.0)];
        let mut count = 0;
        while let Some((space, id)) = left.pop() {
            count += 1;
            if count > MOST_PARTS {
                return format!("{ty:?}");
            }
            let mut note = |space, id| match space {
                Space::Ty | Space::Const => left.push((space, id)),
                _ => {}
            };
            match space {
                Space::Ty => self.t.types[id as usize].walk(&mut note),
                _ => self.t.consts[id as usize].walk(&mut note),
            }
        }
        let name = text::ty(&self.t.export, ty).unwrap_or_default();
        format!("{ty:?} `{name}`")
    }

    /// What a pointer to this type carries, as far as the layouts say it.
    pub(crate) fn beside(&self, mut ty: TyId) -> Option<Beside> {
        // A layout has its fields in it, so this ends, but nobody has checked that yet.
        for _ in 0..DEEPEST {
            match self.ty(ty) {
                Type::Str | Type::Slice { .. } => return Some(Beside::Length),
                Type::Dyn { .. } => return Some(Beside::Functions),
                Type::Foreign { .. } => return Some(Beside::Nothing),
                _ => {}
            }
            let layout = self.t.layout(ty)?;
            if layout.sized {
                return Some(Beside::Nothing);
            }
            let Shape::Struct { fields } = &layout.shape else { return None };
            ty = fields.last()?.ty;
        }
        None
    }

    /// What a pointer with this layout carries.
    pub(crate) fn halves(&self, pointer: &Layout) -> Option<Beside> {
        match pointer.repr {
            AbiRepr::Scalar { .. } => Some(Beside::Nothing),
            AbiRepr::Pair { b: Scalar { kind: ScalarKind::Int { .. }, .. }, .. } => Some(Beside::Length),
            AbiRepr::Pair { b: Scalar { kind: ScalarKind::Pointer { .. }, .. }, .. } => Some(Beside::Functions),
            _ => None,
        }
    }

    /// Whether only the address of the first argument travels, which is a pointer to an object. So it is for calls that
    /// find the function in the other half.
    pub(crate) fn is_for_objects(&self, abi: &Abi) -> bool {
        let Some(Pass { ty, mode: PassMode::Direct { .. } }) = abi.args.first() else { return false };
        matches!(self.t.layout(*ty), Some(Layout { repr: AbiRepr::Pair { .. }, .. }))
    }

    /// The bytes of a part that travels in one register.
    pub(crate) fn bytes(&self, kind: ScalarKind) -> u64 {
        match kind {
            ScalarKind::Bool => 1,
            ScalarKind::Int { bytes, .. } | ScalarKind::Float { bytes } => bytes.into(),
            ScalarKind::Pointer { .. } => self.t.meta.pointer_bytes.into(),
        }
    }

    /// Returns its size.
    fn scalar(&self, of: Scalar) -> Checked<u64> {
        let bytes = self.bytes(of.kind);
        let exists = match of.kind {
            ScalarKind::Int { bytes, .. } => matches!(bytes, 1 | 2 | 4 | 8 | 16),
            ScalarKind::Float { bytes } => matches!(bytes, 2 | 4 | 8 | 16),
            ScalarKind::Bool | ScalarKind::Pointer { .. } => true,
        };
        need!(Layout, exists, "{:?} does not exist", of.kind);
        if let Some(Range { start, end }) = of.valid {
            need!(Layout, start.max(end) <= largest(bytes), "{start} to {end} do not fit into {bytes} bytes");
        }
        Ok(bytes)
    }

    fn layout_of(&self, l: &Layout) -> Checked {
        let (size, align) = (l.size, l.align);
        need!(Layout, is_alignment(align), "an alignment of {align}");
        need!(Layout, size < 1 << 61 && size.is_multiple_of(align), "{size} bytes with an alignment of {align}");
        let can_be_open = matches!(l.repr, AbiRepr::Memory) && !self.is_pointer(l.ty);
        need!(Layout, l.sized || can_be_open, "{} is no memory and has no size", self.name(l.ty));
        match l.repr {
            AbiRepr::Memory | AbiRepr::ScalableVector { .. } => {}
            AbiRepr::Scalar { value } => {
                let bytes = self.scalar(value)?;
                let fits = size == bytes && (self.t.meta.pointer_bytes != 8 || align == bytes);
                need!(Layout, fits, "a part of {bytes} bytes stands for {size}, aligned to {align}");
            }
            AbiRepr::Pair { a, b, b_offset } => {
                let (one, other) = (self.scalar(a)?, self.scalar(b)?);
                let end = b_offset.checked_add(other);
                let fits =
                    b_offset >= one && b_offset.is_multiple_of(other.min(align)) && end.is_some_and(|end| end <= size);
                need!(Layout, fits, "parts of {one} and {other} bytes, the other at {b_offset}, in {size} bytes");
            }
            AbiRepr::Vector { of, lanes } => {
                let all = self.scalar(of)?.checked_mul(lanes).and_then(|all| all.checked_next_multiple_of(align));
                need!(Layout, lanes > 0 && all == Some(size), "{lanes} lanes of {of:?} in {size} bytes");
            }
        }
        let pack = self.t.pack(l.ty);
        match &l.shape {
            Shape::Primitive => {}
            // The two halves of a pointer. As in `rustc`, the first has the type of the whole one.
            Shape::Struct { fields } if matches!(self.ty(l.ty), Type::Ref { .. } | Type::RawPtr { .. }) => {
                let pointer = u64::from(self.t.meta.pointer_bytes);
                let fits = size == 2 * pointer
                    && fields.iter().map(|field| field.offset).eq([0, pointer])
                    && self.t.layout(fields[1].ty).is_none_or(|other| other.size == pointer);
                need!(Layout, fits, "{fields:?} are no halves of a pointer");
            }
            Shape::Struct { fields } => {
                self.fields(fields, size, pack)?;
                // What lies behind a pointer to one of these, nobody knows at compile time.
                let is_open = matches!(self.ty(l.ty), Type::Dyn { .. } | Type::Foreign { .. });
                let last = fields.last().and_then(|last| self.t.layout(last.ty)).is_none_or(|last| last.sized);
                need!(
                    Layout,
                    is_open || l.sized == last,
                    "only one of {} and its last field has a size",
                    self.name(l.ty)
                );
            }
            Shape::Union { fields } => {
                for field in fields {
                    self.fields(&[Placed { offset: 0, ty: *field }], size, pack)?;
                }
            }
            Shape::Array { stride, count, of } => {
                let of = self.layout(*of).map_err(|why| (Rule::Layout, why))?;
                let all = stride.checked_mul(*count);
                let fits =
                    of.sized && of.size == *stride && all.is_some_and(|all| all == size) && (l.sized || size == 0);
                need!(Layout, fits, "{count} elements of {} bytes, {stride} apart, in {size} bytes", of.size);
            }
        }
        match &l.variants {
            Variants::None => need!(Layout, l.uninhabited, "no variant, but there can be values"),
            Variants::One { .. } => {}
            Variants::Many { tag, tag_offset, encoding, all } => {
                let bytes = self.scalar(*tag)?;
                let tag = (*tag_offset, bytes);
                need!(Layout, tag_offset.checked_add(bytes).is_some_and(|end| end <= size), "a tag at {tag_offset}");
                let count = all.len() as u32;
                let holder = match *encoding {
                    TagEncoding::Direct => None,
                    TagEncoding::Niche { untagged, first, last, start } => {
                        let fits = untagged < count && first <= last && last < count && start <= largest(bytes);
                        need!(Layout, fits, "{encoding:?} for {count} variants");
                        Some(untagged)
                    }
                };
                for (n, variant) in (0..).zip(all) {
                    need!(Layout, variant.size <= size, "variant {n} has {} bytes of {size}", variant.size);
                    self.fields(&variant.fields, variant.size, pack)?;
                    if holder == Some(n) || variant.uninhabited {
                        continue;
                    }
                    for field in &variant.fields {
                        let taken = (field.offset, self.t.layout(field.ty).map_or(0, |of| of.size));
                        need!(
                            Layout,
                            taken.1 == 0 || !overlap(taken, tag),
                            "a field of variant {n} is where the tag is"
                        );
                    }
                    if let TagEncoding::Niche { first, last, .. } = encoding {
                        need!(Layout, (*first..=*last).contains(&n), "no value of the tag stands for variant {n}");
                    }
                }
            }
        }
        if let Some(Niche { offset, kind, valid }) = l.niche {
            let bytes = self.scalar(Scalar { kind, valid: Some(valid) })?;
            need!(Layout, offset.checked_add(bytes).is_some_and(|end| end <= size), "a niche at {offset}");
        }
        self.as_declared(l)
    }

    /// Whether fields lie in so many bytes.
    fn fields(&self, fields: &[Placed], size: u64, pack: Option<u64>) -> Checked {
        let mut taken = Vec::with_capacity(fields.len());
        for (n, field) in fields.iter().enumerate() {
            let of = self.layout(field.ty).map_err(|why| (Rule::Layout, why))?;
            let end = field.offset.checked_add(of.size);
            need!(Layout, end.is_some_and(|end| end <= size), "field {n} ends behind {size} bytes");
            let align = pack.map_or(of.align, |pack| pack.min(of.align));
            need!(
                Layout,
                align != 0 && field.offset.is_multiple_of(align),
                "field {n} at {} is not aligned",
                field.offset
            );
            need!(Layout, of.sized || n + 1 == fields.len(), "field {n} has no size and is not the last one");
            if of.size > 0 {
                taken.push((field.offset, of.size));
            }
        }
        taken.sort_unstable();
        let apart = taken.windows(2).all(|two| !overlap(two[0], two[1]));
        need!(Layout, apart, "two fields have a byte in common");
        Ok(())
    }

    /// Whether the layout is one that the type can have.
    fn as_declared(&self, l: &Layout) -> Checked {
        let pointer = u64::from(self.t.meta.pointer_bytes);
        let one = |kind: ScalarKind, valid: Option<(u128, u128)>| {
            let AbiRepr::Scalar { value } = l.repr else { return false };
            value.kind == kind && valid.is_none_or(|(start, end)| value.valid == Some(Range { start, end }))
        };
        let int = |bytes: u32, signed| one(ScalarKind::Int { bytes, signed }, Some((0, largest(bytes.into()))));
        let array = |of: Option<TyId>, count: u64| match l.shape {
            Shape::Array { of: found, count: n, .. } => n == count && of.is_none_or(|of| self.same(of, found)),
            _ => false,
        };
        let fields = match &l.shape {
            Shape::Struct { fields } => fields.as_slice(),
            _ => &[],
        };
        let fits = match self.ty(l.ty) {
            Type::Bool => one(ScalarKind::Bool, Some((0, 1))),
            Type::Char => one(ScalarKind::Int { bytes: 4, signed: false }, Some((0, 0x10_ffff))),
            Type::Int { bytes } => int(*bytes, true),
            Type::Uint { bytes } => int(*bytes, false),
            Type::Isize => int(pointer as u32, true),
            Type::Usize => int(pointer as u32, false),
            Type::Float { bytes } => one(ScalarKind::Float { bytes: *bytes }, None),
            Type::Never => l.uninhabited && l.size == 0,
            Type::Str => !l.sized && array(None, 0),
            Type::Slice { of } => !l.sized && array(Some(*of), 0),
            Type::Dyn { .. } | Type::Foreign { .. } => !l.sized && l.size == 0,
            Type::Array { of, len } => match self.t.consts[len.index()].value {
                ConstValue::Bits { bits, .. } => l.sized && u64::try_from(bits).is_ok_and(|len| array(Some(*of), len)),
                _ => false,
            },
            Type::Tuple { of } => {
                of.len() == fields.len() && of.iter().zip(fields).all(|(of, field)| self.same(*of, field.ty))
            }
            Type::RawPtr { to, .. } | Type::Ref { to, .. } => {
                let space = ScalarKind::Pointer { space: 0 };
                match (self.beside(*to), l.repr) {
                    (None, AbiRepr::Scalar { value }) => value.kind == space,
                    (None, AbiRepr::Pair { a, .. }) => a.kind == space,
                    (Some(Beside::Nothing), _) => one(space, None),
                    (Some(beside), AbiRepr::Pair { a, b, b_offset }) => {
                        let other = match beside {
                            Beside::Functions => space,
                            _ => ScalarKind::Int { bytes: pointer as u32, signed: false },
                        };
                        a.kind == space && b.kind == other && b_offset == pointer
                    }
                    _ => false,
                }
            }
            Type::FnPtr { .. } => one(ScalarKind::Pointer { space: 0 }, None),
            Type::FnDef { .. } => l.sized && l.size == 0,
            Type::Adt { def, args } => return self.as_declared_by(l, *def, args),
            Type::Closure { .. } | Type::Coroutine { .. } | Type::CoroutineClosure { .. } => true,
            Type::Pattern { of, .. } => self.t.layout(*of).is_none_or(|of| (of.size, of.align) == (l.size, l.align)),
            Type::Binder { .. } | Type::View { .. } => true,
            Type::CoroutineWitness { .. }
            | Type::Param { .. }
            | Type::Alias { .. }
            | Type::Bound { .. }
            | Type::Other { .. } => false,
        };
        need!(Layout, fits, "{} has the layout of something else", self.name(l.ty));
        Ok(())
    }

    /// Whether a layout has the variants and fields that a struct, enum or union was declared with.
    fn as_declared_by(&self, l: &Layout, def: DefId, args: &[Arg]) -> Checked {
        let Some(adt) = self.t.adt(def) else {
            return Err((Rule::Layout, format!("nobody says what {} consists of", self.name(l.ty))));
        };
        let fits = |fields: &[TyId], variant: u32| {
            let Some(variant) = adt.variants.get(variant as usize) else { return false };
            let mut both = variant.fields.iter().zip(fields);
            variant.fields.len() == fields.len() && both.all(|(field, ty)| self.fits(field.ty, *ty, args))
        };
        let placed =
            |fields: &[Placed], variant| fits(&fields.iter().map(|field| field.ty).collect::<Vec<_>>(), variant);
        let is_enum = adt.kind == AdtKind::Enum;
        let good = match (&l.variants, &l.shape) {
            (Variants::None, _) => true,
            (Variants::One { index }, _) if !is_enum && *index != 0 => false,
            (Variants::One { .. }, Shape::Union { fields }) => adt.kind == AdtKind::Union && fits(fields, 0),
            (Variants::One { index }, Shape::Struct { fields }) => adt.kind != AdtKind::Union && placed(fields, *index),
            (Variants::One { .. }, Shape::Array { .. } | Shape::Primitive) => adt.repr.simd,
            (Variants::Many { all, .. }, _) => {
                is_enum && all.len() == adt.variants.len() && (0..).zip(all).all(|(n, one)| placed(&one.fields, n))
            }
        };
        need!(Layout, good, "{} was declared in another way", self.name(l.ty));
        Ok(())
    }

    /// Whether two types are the same, whatever their lifetimes are. Almost always they have the same number.
    pub(crate) fn same(&self, one: TyId, other: TyId) -> bool {
        one == other || self.fits(one, other, &[])
    }

    /// Whether the code of a body is that of an instance, whatever the lifetimes in the types are that a shim is for.
    pub(crate) fn same_code(&self, one: &Code, other: &Code) -> bool {
        let types = |code: &Code| match *code {
            Code::DropGlue { ty, .. } => (ty, None),
            Code::FutureDropPollShim { ty, proxy, .. } => (Some(ty), Some(proxy)),
            Code::FnPtrShim { ty, .. }
            | Code::FnAddrShim { ty, .. }
            | Code::FnPtrFromPtrShim { ty, .. }
            | Code::FnStaticInstanceShim { ty, .. }
            | Code::FnStaticAsPtrShim { ty, .. }
            | Code::AsyncDropGlueCtorShim { ty, .. }
            | Code::AsyncDropGlue { ty, .. } => (Some(ty), None),
            _ => (None, None),
        };
        if let (Code::Item { def }, Code::AsyncDropGlueCtorShim { def: other, .. }) = (one, other) {
            return def == other;
        }
        if let (Code::CloneShim { def, ty }, Code::CloneShim { def: other, ty: of }) = (one, other) {
            // `rustc` names the body after its argument, which is a reference to what it clones.
            return def == other && (self.same(*ty, *of) || self.t.pointee(*ty).is_some_and(|ty| self.same(ty, *of)));
        }
        let same = |one: Option<TyId>, other: Option<TyId>| match (one, other) {
            (Some(one), Some(other)) => self.same(one, other),
            (one, other) => one == other,
        };
        let (a, b) = (types(one), types(other));
        let shims = a.0.is_some() && std::mem::discriminant(one) == std::mem::discriminant(other);
        one == other || shims && one.def() == other.def() && same(a.0, b.0) && same(a.1, b.1)
    }

    /// Whether a type is another one once `args` replace its parameters. What only `rustc` can work out, such as an
    /// associated type, fits everything.
    pub(crate) fn fits(&self, open: TyId, ty: TyId, args: &[Arg]) -> bool {
        self.all_fit(Pair::Types(open, ty, args))
    }

    /// Whether a constant is another one once `args` replace its parameters.
    pub(crate) fn const_fits(&self, open: ConstId, of: ConstId, args: &[Arg]) -> bool {
        self.all_fit(Pair::Consts(open, of, args))
    }

    /// Compares a pair and everything that it consists of. Types can be deep, so what is left is in a list and not on the
    /// stack.
    fn all_fit(&self, first: Pair) -> bool {
        let (mut left, mut next) = (Vec::new(), Some(first));
        // Most types are small. The steps end this for those that contain the same parts over and over.
        for _ in 0..STEPS {
            let Some(pair) = next else { return true };
            let fits = match pair {
                Pair::Types(open, ty, args) => open == ty || self.type_fits(open, ty, args, &mut left),
                Pair::Consts(open, of, args) => open == of || self.const_fits_up_to(open, of, args, &mut left),
            };
            if !fits {
                return false;
            }
            next = left.pop();
        }
        false
    }

    /// Whether two types have the same form. Notes which of their parts have to fit too.
    fn type_fits<'x>(&self, open: TyId, ty: TyId, args: &'x [Arg], left: &mut Vec<Pair<'x>>) -> bool {
        let mut all = |one: &[TyId], other: &[TyId]| {
            left.extend(one.iter().zip(other).map(|(one, other)| Pair::Types(*one, *other, args)));
            one.len() == other.len()
        };
        match (self.ty(open), self.ty(ty)) {
            (Type::Param { index, .. }, _) => match args.get(*index as usize) {
                Some(Arg::Type { ty: arg }) => {
                    left.push(Pair::Types(*arg, ty, &[]));
                    true
                }
                _ => false,
            },
            (Type::Alias { .. } | Type::Bound { .. } | Type::Other { .. }, _) => true,
            (Type::Adt { def, args: of }, Type::Adt { def: other, args: found })
            | (Type::FnDef { def, args: of }, Type::FnDef { def: other, args: found })
            | (Type::Closure { def, args: of }, Type::Closure { def: other, args: found })
            | (Type::Coroutine { def, args: of }, Type::Coroutine { def: other, args: found })
            | (Type::CoroutineClosure { def, args: of }, Type::CoroutineClosure { def: other, args: found })
            | (Type::CoroutineWitness { def, args: of }, Type::CoroutineWitness { def: other, args: found }) => {
                def == other && args_fit(of, found, args, left)
            }
            (Type::Array { of, len }, Type::Array { of: found, len: n }) => {
                left.push(Pair::Types(*of, *found, args));
                left.push(Pair::Consts(*len, *n, args));
                true
            }
            (Type::Slice { of }, Type::Slice { of: found })
            | (Type::Binder { of }, Type::Binder { of: found })
            | (Type::View { of, .. }, Type::View { of: found, .. }) => all(&[*of], &[*found]),
            (Type::Pattern { of, pattern }, Type::Pattern { of: found, pattern: other }) => {
                std::mem::discriminant(pattern) == std::mem::discriminant(other) && all(&[*of], &[*found])
            }
            (Type::Tuple { of }, Type::Tuple { of: found }) => all(of, found),
            (Type::RawPtr { to, mutable }, Type::RawPtr { to: found, mutable: other })
            | (Type::Ref { to, mutable, .. }, Type::Ref { to: found, mutable: other, .. }) => {
                mutable == other && all(&[*to], &[*found])
            }
            (Type::FnPtr { sig }, Type::FnPtr { sig: other }) => {
                let equal = (sig.abi, sig.unsafe_, sig.variadic) == (other.abi, other.unsafe_, other.variadic); // ubs:ignore - a signature of a function
                equal && all(&sig.inputs, &other.inputs) && all(&[sig.output], &[other.output])
            }
            (Type::Dyn { predicates, .. }, Type::Dyn { predicates: found, .. }) => {
                predicates.len() == found.len()
                    && predicates.iter().zip(found).all(|(one, other)| match (one, other) {
                        (Predicate::Trait { def, args: of }, Predicate::Trait { def: other, args: found })
                        | (
                            Predicate::Projection { def, args: of, .. },
                            Predicate::Projection { def: other, args: found, .. },
                        ) => def == other && args_fit(of, found, args, left),
                        (Predicate::Auto { def }, Predicate::Auto { def: other }) => def == other,
                        _ => false,
                    })
            }
            (one, other) => one == other,
        }
    }

    /// The same for two constants.
    fn const_fits_up_to<'x>(&self, open: ConstId, of: ConstId, args: &'x [Arg], left: &mut Vec<Pair<'x>>) -> bool {
        let (one, other) = (&self.t.consts[open.index()], &self.t.consts[of.index()]);
        match (&one.value, &other.value) {
            (ConstValue::Param { index, .. }, _) => match args.get(*index as usize) {
                Some(Arg::Const { value }) => {
                    left.push(Pair::Consts(*value, of, &[]));
                    true
                }
                _ => false,
            },
            (ConstValue::Unevaluated { .. } | ConstValue::Other { .. }, _) => true,
            // In patterns and arguments, strings are lists of their bytes, and structs lists of their fields. A reference
            // can be a list with what it leads to, or is left out.
            (ConstValue::Tree { of: parts }, ConstValue::Slice { len, .. }) => {
                let has_all = |parts: &[ConstId]| parts.len() as u64 == *len;
                let value = |part: &ConstId| &self.t.consts[part.index()].value;
                let behind = |one| matches!(value(one), ConstValue::Tree { of } if has_all(of));
                has_all(parts) || matches!(parts.as_slice(), [one] if behind(one))
            }
            (ConstValue::Tree { of: parts }, ConstValue::Tree { of: other }) => {
                left.extend(parts.iter().zip(other).map(|(one, other)| Pair::Consts(*one, *other, args)));
                parts.len() == other.len()
            }
            (ConstValue::Tree { .. }, _) => true,
            (ConstValue::Bits { .. }, ConstValue::Pointer { .. }) => {
                other.ty.is_some_and(|ty| matches!(self.ty(ty), Type::Ref { .. }))
            }
            (known, other) => known == other,
        }
    }

    /// Where the elements of a slice begin, which may be the last field of a struct, and how large one is. Without a layout
    /// that is nothing, because then nobody looks at an element either.
    fn elements(&self, mut ty: TyId) -> Option<(u64, u64)> {
        let mut from = 0u64;
        for _ in 0..DEEPEST {
            match self.ty(ty) {
                Type::Str => return Some((from, 1)),
                Type::Slice { of } => return Some((from, self.t.layout(*of).map_or(0, |layout| layout.size))),
                _ => {}
            }
            let Some(layout) = self.t.layout(ty) else { return Some((0, 0)) };
            let Shape::Struct { fields } = &layout.shape else { return None };
            let last = fields.last().filter(|_| !layout.sized)?;
            (from, ty) = (from.checked_add(last.offset)?, last.ty);
        }
        None
    }

    /// The memory behind a number, if it is memory.
    fn data(&self, alloc: AllocId) -> Option<(Bytes, u64, &'t [Pointer])> {
        match &self.t.allocs[alloc.index()] {
            Alloc::Memory { data, align, pointers, .. } => Some((*data, *align, pointers)),
            _ => None,
        }
    }

    fn memory(&self, alloc: &Alloc) -> Checked {
        let pointer = u64::from(self.t.meta.pointer_bytes);
        match alloc {
            Alloc::Memory { data, align, pointers, holes, .. } => {
                need!(Memory, is_alignment(*align), "an alignment of {align}");
                let mut end = 0;
                for one in pointers {
                    let next = one.at.checked_add(pointer).filter(|next| one.at >= end && *next <= data.len);
                    need!(Memory, next.is_some(), "a pointer at {} of {} bytes", one.at, data.len);
                    end = next.unwrap_or(end);
                }
                let mut end = 0;
                for hole in holes {
                    let fits = end <= hole.start && hole.start < hole.end && hole.end <= data.len;
                    need!(Memory, fits, "no value from {} to {} of {} bytes", hole.start, hole.end, data.len);
                    end = hole.end;
                }
                Ok(())
            }
            Alloc::Vtable { ty, memory, .. } => self.functions_of(*ty, *memory),
            Alloc::Function { inst } => {
                let has_code = self.t.instances[inst.index()].symbol.is_some();
                need!(Memory, has_code, "the address of {inst:?}, which has no symbol");
                Ok(())
            }
            Alloc::Static { def } => {
                need!(Memory, self.statics.contains_key(def), "the address of {def:?}, which is no static");
                Ok(())
            }
            Alloc::TypeId { .. } => Ok(()),
        }
    }

    /// A list of functions begins with the one that drops, the size and the alignment.
    pub(crate) fn functions_of(&self, ty: TyId, memory: AllocId) -> Checked {
        let pointer = u64::from(self.t.meta.pointer_bytes);
        let Some((data, align, pointers)) = self.data(memory) else {
            return Err((Rule::Memory, format!("the functions of {} are not in memory", self.name(ty))));
        };
        let bytes = self.t.export.bytes(data).unwrap_or(&[]);
        let word = |n: u64| {
            let (from, to) = ((n * pointer) as usize, ((n + 1) * pointer) as usize);
            bytes.get(from..to).map(|word| word.iter().rev().fold(0, |all, byte| all << 8 | u64::from(*byte)))
        };
        let fits = data.len.is_multiple_of(pointer) && align >= pointer;
        need!(Memory, fits, "{} bytes, aligned to {align}, are no list of functions", data.len);
        // Without a value of the type in this crate, nobody needs its layout, and there is nothing to compare.
        let says = (word(1), word(2));
        let same = self.t.layout(ty).is_none_or(|layout| says == (Some(layout.size), Some(layout.align)));
        need!(Memory, same, "the list for {} says {says:?} for size and alignment", self.name(ty));
        for one in pointers {
            need!(Memory, one.at.is_multiple_of(pointer), "a function at {} in a list", one.at);
            let is_number = one.at == pointer || one.at == 2 * pointer;
            need!(Memory, !is_number, "a pointer instead of the size or the alignment");
        }
        Ok(())
    }

    /// Returns whether this is a value. The type system has constants that are none.
    fn constant(&self, of: &Const) -> Checked<bool> {
        let (Some(ty), value) = (of.ty, &of.value) else { return Ok(false) };
        // Only what code uses needs a layout, and code asks for it.
        let Some(layout) = self.t.layout(ty) else { return Ok(false) };
        let size = layout.size;
        let name = || self.name(ty);
        match value {
            // Arguments of types leave references out, and write what is behind them.
            ConstValue::Bits { bytes, .. } if u64::from(*bytes) != size && matches!(self.ty(ty), Type::Ref { .. }) => {
                return Ok(false);
            }
            ConstValue::Bits { bytes, bits } => {
                // It can be one that the type does not allow. Where an optimization of `rustc` looks into a constant
                // enum for the field of another variant, it finds such numbers, in code that never runs.
                let is_one = matches!(layout.repr, AbiRepr::Scalar { .. });
                need!(Constant, is_one, "a number for {}", name());
                need!(Constant, u64::from(*bytes) == size, "{bytes} bytes for {}", name());
                need!(Constant, *bits <= largest(size), "{bits:#x} does not fit into {bytes} bytes");
            }
            ConstValue::Pointer { to, .. } => {
                let is_one = matches!(layout.repr, AbiRepr::Scalar { .. }) && size == self.t.meta.pointer_bytes.into();
                need!(Constant, is_one, "the address of {to:?} for {}", name());
            }
            ConstValue::ZeroSized => need!(Constant, size == 0, "nothing for {}", name()),
            ConstValue::Slice { to, len } => {
                let Some((from, element)) = self.t.pointee(ty).and_then(|to| self.elements(to)) else {
                    return Err((Rule::Constant, format!("a slice for {}", name())));
                };
                let all = element.checked_mul(*len).and_then(|all| all.checked_add(from));
                let has = self.data(*to).map(|(data, ..)| data.len);
                need!(Constant, all.zip(has).is_some_and(|(all, has)| all <= has), "{len} elements for {}", name());
            }
            ConstValue::Memory { at, offset } => {
                let end = offset.checked_add(size);
                let fits = self.data(*at).is_some_and(|(data, align, _)| {
                    end.is_some_and(|end| end <= data.len)
                        && align >= layout.align
                        && offset.is_multiple_of(layout.align)
                });
                need!(Constant, layout.sized && fits, "{at:?} from {offset} on for {}", name());
            }
            ConstValue::Param { .. }
            | ConstValue::Unevaluated { .. }
            | ConstValue::Tree { .. }
            | ConstValue::Failed
            | ConstValue::Other { .. } => return Ok(false),
        }
        Ok(true)
    }

    fn static_(&self, of: &Static) -> Checked {
        need!(Static, !self.t.str(of.symbol).is_empty(), "no symbol");
        let Some(memory) = of.memory else { return Ok(()) };
        let Some((data, align, _)) = self.data(memory) else {
            return Err((Rule::Static, format!("{memory:?} is not memory")));
        };
        if let Some(ty) = of.ty {
            let layout = self.layout(ty).map_err(|why| (Rule::Static, why))?;
            let fits = layout.sized && data.len == layout.size && align >= layout.align;
            need!(Static, fits, "{} bytes, aligned to {align}, for {}", data.len, self.name(ty));
        }
        Ok(())
    }

    fn convention(&self, abi: &Abi) -> Checked {
        let count = abi.args.len() as u32;
        // Without a list of others behind them, the number leaves out what closures get and the place of the call.
        need!(Convention, abi.fixed <= count, "{} of {count} arguments are fixed", abi.fixed);
        for pass in abi.args.iter().chain([&abi.ret]) {
            let layout = self.layout(pass.ty).map_err(|why| (Rule::Convention, why))?;
            let fits = match &pass.mode {
                PassMode::Ignore => layout.size == 0 || layout.uninhabited,
                PassMode::Direct { .. } => match layout.repr {
                    AbiRepr::Memory => false,
                    AbiRepr::Scalar { .. } | AbiRepr::Vector { .. } | AbiRepr::ScalableVector { .. } => true,
                    AbiRepr::Pair { .. } => {
                        let is_first = abi.args.first().is_some_and(|first| std::ptr::eq(pass, first));
                        is_first && self.halves(layout) == Some(Beside::Functions)
                    }
                },
                PassMode::Pair { .. } => matches!(layout.repr, AbiRepr::Pair { .. }),
                PassMode::Cast { prefix, rest, total, .. } => {
                    let first = prefix.iter().map(|one| one.bytes).try_fold(0u64, u64::checked_add);
                    let all = first.and_then(|first| first.checked_add(*total));
                    let exists = prefix.iter().chain([rest]).all(|one| one.bytes > 0);
                    // The registers can be larger than the value, and leave out padding at its end.
                    let most = layout.size.checked_next_multiple_of(16);
                    let fits = all.zip(most).is_some_and(|(all, most)| (1..=most).contains(&all));
                    let has_all = || all.is_some_and(|all| all >= self.end_of(pass.ty));
                    layout.sized && exists && fits && has_all()
                }
                PassMode::Indirect { on_stack, .. } => {
                    layout.sized && on_stack.is_none_or(|bytes| bytes == layout.size)
                }
                PassMode::IndirectUnsized { .. } => !layout.sized,
            };
            need!(Convention, fits, "{} does not travel as {:?}", self.name(pass.ty), pass.mode);
            let aligns = match &pass.mode {
                PassMode::Direct { a } | PassMode::Indirect { a, .. } => [a.pointee_align, None],
                PassMode::Pair { a, b } | PassMode::IndirectUnsized { a, meta: b } => {
                    [a.pointee_align, b.pointee_align]
                }
                PassMode::Ignore | PassMode::Cast { .. } => [None, None],
            };
            for align in aligns.into_iter().flatten() {
                need!(Convention, is_alignment(align), "an alignment of {align}");
            }
        }
        Ok(())
    }

    /// Finds out where the values of each type end, and that none contains itself. Otherwise whoever looks for the last field
    /// of a last field would never be done. Structs can go into each other as often as somebody declares them, so what
    /// waits here is in a list and not on the stack.
    fn parts_of_parts(&mut self) -> Result<(), Flaw> {
        let t = self.t;
        let mut open = Vec::new();
        for first in (0..t.types.len() as u32).map(TyId) {
            open.push(first);
            while let Some(&ty) = open.last() {
                let (Some(layout), End::Unknown | End::Asked) = (t.layout(ty), self.ends[ty.index()]) else {
                    open.pop();
                    continue;
                };
                if let End::Asked = self.ends[ty.index()] {
                    self.ends[ty.index()] = End::At(self.end(layout));
                    open.pop();
                    continue;
                }
                self.ends[ty.index()] = End::Asked;
                let mut itself = None;
                self.parts(layout, |part| match self.ends[part.index()] {
                    End::Unknown => open.push(part),
                    End::Asked => itself = Some(part),
                    End::At(_) => {}
                });
                if let Some(ty) = itself {
                    let n = t.export.table::<Layout>().iter().position(|one| one.is_ok_and(|one| one.ty == ty));
                    let why = format!("a value of {} contains itself", self.name(ty));
                    return at("Layout", n.unwrap_or(0) as u32, Err((Rule::Layout, why)));
                }
            }
        }
        Ok(())
    }

    /// The types of everything that lies in a value. The layouts of pointers say how they travel, and not what is in them.
    fn parts(&self, layout: &Layout, mut see: impl FnMut(TyId)) {
        if !self.is_pointer(layout.ty) {
            match &layout.shape {
                Shape::Primitive => {}
                Shape::Struct { fields } => fields.iter().for_each(|field| see(field.ty)),
                Shape::Union { fields } => fields.iter().for_each(|ty| see(*ty)),
                Shape::Array { of, .. } => see(*of),
            }
        }
        if let Variants::Many { all, .. } = &layout.variants {
            all.iter().flat_map(|one| &one.fields).for_each(|field| see(field.ty));
        }
    }

    /// A pointer, or one that cannot have every value.
    fn is_pointer(&self, ty: TyId) -> bool {
        matches!(self.ty(ty), Type::Ref { .. } | Type::RawPtr { .. } | Type::Pattern { .. })
    }

    /// Where the values of a type end, once that is known for its parts.
    fn end(&self, layout: &Layout) -> u64 {
        let last = |fields: &[Placed]| {
            fields.iter().map(|field| field.offset.saturating_add(self.end_of(field.ty))).max().unwrap_or(0)
        };
        match (&layout.variants, &layout.shape) {
            (Variants::Many { tag, tag_offset, all, .. }, shape) => {
                let outside = if let Shape::Struct { fields } = shape { last(fields) } else { 0 };
                let inside = all.iter().map(|one| last(&one.fields)).max().unwrap_or(0);
                outside.max(inside).max(tag_offset.saturating_add(self.bytes(tag.kind)))
            }
            _ if self.is_pointer(layout.ty) => layout.size,
            (_, Shape::Primitive) => layout.size,
            (_, Shape::Struct { fields }) => last(fields),
            (_, Shape::Union { fields }) => fields.iter().map(|ty| self.end_of(*ty)).max().unwrap_or(0),
            (_, Shape::Array { stride, count, of }) => match count.checked_sub(1) {
                Some(before) => stride.saturating_mul(before).saturating_add(self.end_of(*of)),
                None => 0,
            },
        }
    }

    /// Nothing for a type without a layout.
    fn end_of(&self, ty: TyId) -> u64 {
        match self.ends[ty.index()] {
            End::At(end) => end,
            End::Unknown | End::Asked => 0,
        }
    }

    fn units(&self) -> Result<(), Flaw> {
        // The last unit that has an instance. Functions that are always inlined are in several.
        let mut units = vec![None; self.t.instances.len()];
        for (n, unit) in (0..).zip(self.t.export.table::<Unit>().iter()) {
            for item in &unit?.items {
                let fits = || {
                    match item.item {
                        Item::Fn { inst } => {
                            need!(Unit, self.t.instances[inst.index()].here, "{inst:?} is not of this crate");
                        }
                        Item::Static { def } => {
                            let here = self.statics.get(&def).is_some_and(|one| one.memory.is_some());
                            need!(Unit, here, "{def:?} has no memory in this crate");
                        }
                        Item::Asm { .. } => {}
                    }
                    Ok(())
                };
                at("Unit", n, fits())?;
                if let Item::Fn { inst } = item.item {
                    let last = units[inst.index()].replace(n);
                    let once = || {
                        need!(Unit, last != Some(n), "{inst:?} is there twice");
                        Ok(())
                    };
                    at("Unit", n, once())?;
                }
            }
        }
        for (n, (instance, unit)) in (0..).zip(self.t.instances.iter().zip(units)) {
            let has_one = || {
                need!(Unit, unit.is_some() || !instance.here, "no codegen unit has this function");
                Ok(())
            };
            at("Instance", n, has_one())?;
        }
        Ok(())
    }

    /// Notes which body each instance is made from.
    fn instances(&mut self) -> Result<(), Flaw> {
        for (n, instance) in (0..).zip(&self.t.instances) {
            at("Instance", n, self.instance(instance))?;
            if let Some(filled) = &instance.filled {
                self.made[filled.body.index()].push(InstId(n));
            }
        }
        Ok(())
    }

    /// What is asked of an instance apart from its body.
    fn instance(&self, one: &Instance) -> Checked {
        need!(Instance, one.here == one.filled.is_some(), "what it is made of and whether it is here do not agree");
        let is_built_in = matches!(one.code, Code::Intrinsic { .. } | Code::LlvmIntrinsic { .. });
        let is_virtual = matches!(one.code, Code::Virtual { .. });
        need!(Instance, !one.here || !(is_built_in || is_virtual), "the compiler has the code of it");
        let says_types = one.sig.is_some();
        need!(Instance, is_built_in == says_types, "intrinsics say what they take, and nothing else does"); // ubs:ignore - no secret
        need!(Instance, !one.here || one.symbol.is_some() && one.abi.is_some(), "no symbol, or no convention");
        need!(Instance, is_built_in || is_virtual || one.symbol.is_some(), "no symbol");
        if let Some(behind) = one.behind {
            let behind = &self.t.instances[behind.index()];
            need!(Instance, is_built_in && behind.symbol.is_some() && behind.abi.is_some(), "no function is behind it");
        }
        if let Some(align) = one.attributes.align {
            need!(Instance, is_alignment(align), "an alignment of {align}");
        }
        Ok(())
    }
}

/// How many parts of two types or constants are compared before they count as different.
const STEPS: u32 = 1_000_000;

/// How many parts a type may have for a message to name it.
const MOST_PARTS: u32 = 200;

/// Two types or constants that have to fit, and what stands for the parameters in the first one.
#[derive(Clone, Copy)]
enum Pair<'x> {
    Types(TyId, TyId, &'x [Arg]),
    Consts(ConstId, ConstId, &'x [Arg]),
}

/// Whether two lists of arguments have the same form. Notes what in them has to fit too.
fn args_fit<'x>(open: &[Arg], of: &[Arg], args: &'x [Arg], left: &mut Vec<Pair<'x>>) -> bool {
    open.len() == of.len()
        && open.iter().zip(of).all(|(open, of)| {
            left.extend(match (open, of) {
                (Arg::Type { ty: open }, Arg::Type { ty }) => Some(Pair::Types(*open, *ty, args)),
                (Arg::Const { value: open }, Arg::Const { value }) => Some(Pair::Consts(*open, *value, args)),
                _ => None,
            });
            std::mem::discriminant(open) == std::mem::discriminant(of)
        })
}

/// Whether `rustc` has an alignment like this. Its largest one is 2^29, as in LLVM.
fn is_alignment(bytes: u64) -> bool {
    bytes.is_power_of_two() && bytes <= 1 << 29
}

/// The largest number of so many bytes.
pub(crate) fn largest(bytes: u64) -> u128 {
    match bytes {
        0..16 => (1 << (8 * bytes)) - 1,
        _ => u128::MAX,
    }
}
