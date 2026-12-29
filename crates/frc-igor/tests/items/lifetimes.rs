//! Each comment names what rustc rejects because of a lifetime. Everything in here holds if lifetimes do not count, and what
//! has no comment holds with them.

pub struct Square;
pub struct Forever<T: 'static>(pub T);
pub struct Marked<'a>(pub &'a u8);

// E0477: the field asks for `&'a u8: 'static`.
pub struct Field<'a>(pub Forever<&'a u8>);

// Nobody can call it for another lifetime than `'static`, so it may assume that.
pub fn input<'a>(it: Forever<&'a u8>) -> &'a u8 {
    it.0
}

// Whoever writes `Both<'a, T>` has to know that `T: 'a`, and that follows from the field.
pub struct Both<'a, T>(pub &'a T);

// E0477: a clause is not assumed.
pub fn clause<'a>()
where
    Forever<&'a u8>: Sized,
{
}

// E0392: nothing uses the lifetime.
pub struct Unused<'a>(pub u8);

// E0392: the type mentions itself only.
pub struct Itself<'a>(pub Option<Box<Itself<'a>>>);

// The clause says what `T` is.
pub struct Told<I: Iterator<Item = T>, T>(pub I);

pub trait Lasting: 'static {}
impl Lasting for Forever<&'static u8> {}
// E0478: the trait is only for what lives forever.
impl<'a> Lasting for Marked<'a> {}

pub trait Output {
    type Out: 'static;
}
impl Output for Square {
    type Out = &'static str;
}
// E0477: so has its type.
impl<'a> Output for Marked<'a> {
    type Out = &'a u8;
}

pub trait Item {
    type Item;
}
impl<'a> Item for Marked<'a> {
    type Item = &'a u8;
}
// E0207: which lifetime is it?
impl<'a> Item for Square {
    type Item = &'a u8;
}

// E0478: `dyn Named<'a>` lives as long as `'a`, and `'b` may be longer.
pub trait Named<'a>: 'a {}
pub struct Object<'a, 'b>(pub Box<dyn Named<'a> + 'b>);
pub struct Fitting<'a, 'b: 'a>(pub Box<dyn Named<'a> + 'b>);

// No code: `where Self: 'a` is missing.
pub trait Lend {
    type Lent<'a>;
    fn lend<'a>(&'a mut self) -> Self::Lent<'a>;
}
pub trait Lends {
    type Lent<'a>
    where
        Self: 'a;
    fn lend<'a>(&'a mut self) -> Self::Lent<'a>;
}
impl<T> Lends for Vec<T> {
    type Lent<'a>
        = &'a [T]
    where
        T: 'a;
    fn lend<'a>(&'a mut self) -> &'a [T] {
        self
    }
}
// E0477: `Self: 'a` is missing here.
impl<'b> Lends for Marked<'b> {
    type Lent<'a> = u8;
    fn lend<'a>(&'a mut self) -> u8 {
        0
    }
}

pub trait Members<'a> {
    const NAME: Option<&'static str>;
    fn pick<'b>(&self, of: &'b [u8]) -> &'b u8;
    fn either<'b, 'c>(&self, one: &'b u8, other: &'c u8) -> &'b u8;
    fn each(&self, act: fn(&u8));
    fn any<T>(&self, of: T);
}
// The same with other names, and what is returned may live longer.
impl<'x> Members<'x> for Square {
    const NAME: Option<&'static str> = None;
    fn pick<'y>(&self, _: &'y [u8]) -> &'static u8 {
        &0
    }
    fn either<'z>(&self, one: &'z u8, _: &u8) -> &'z u8 {
        one
    }
    fn each(&self, _: for<'y> fn(&'y u8)) {}
    fn any<T>(&self, _: T) {}
}
impl<'a> Members<'a> for Marked<'a> {
    // E0478: it promised `'static`.
    const NAME: Option<&'a str> = None;
    // E0195: it promised to take any slice.
    fn pick<'b>(&self, _: &'static [u8]) -> &'b u8 {
        &0
    }
    // E0803: the second one may be shorter than the result.
    fn either<'b>(&self, one: &'b u8, _: &'b u8) -> &'b u8 {
        one
    }
    // Every function for all lifetimes is one for `'static`.
    fn each(&self, _: fn(&'static u8)) {}
    // E0310: the trait asks for nothing.
    fn any<T: 'static>(&self, _: T) {}
}

impl<'a> Marked<'a> {
    pub fn itself(self: &Marked<'a>) {}
    // E0478: this is not `Self`.
    pub fn other(self: Marked<'static>) {}
}

// E0204: a field that is `Copy` for one lifetime only.
#[derive(Clone)]
pub struct OnlyStatic<'a>(pub &'a u8);
impl Copy for OnlyStatic<'static> {}
#[derive(Clone)]
pub struct AroundStatic<'a>(pub OnlyStatic<'a>);
impl<'a> Copy for AroundStatic<'a> {}
// Here it is that one.
#[derive(Clone)]
pub struct NextToStatic<'a>(pub OnlyStatic<'static>, pub &'a u8);
impl<'a> Copy for NextToStatic<'a> {}

// Types without any lifetime of their own can still need something for each one.
pub trait Reads {}
impl Reads for &'static str {}
impl<'a> Reads for &'a [u8] {}
pub trait ReadsAll
where
    for<'x> &'x Self: Reads,
{
}
impl ReadsAll for [u8] {}
// E0277: only `&'static str` reads.
impl ReadsAll for str {}

pub struct Reader<T: ?Sized>(pub Box<T>)
where
    for<'x> &'x T: Reads;
pub fn reads_bytes(_: Reader<[u8]>) {}
// E0277: the same for a type.
pub fn reads_text(_: Reader<str>) {}

// Nothing that one sees at the type tells that there is a `for<'x>` behind it.
pub trait Through {}
impl<T: ?Sized> Through for T where for<'x> &'x T: Reads {}
pub struct Behind<T: Through + ?Sized>(pub Box<T>);
pub fn behind_bytes(_: Behind<[u8]>) {}
// E0277.
pub fn behind_text(_: Behind<str>) {}
// E0277.
pub static BEHIND: Option<Behind<str>> = None;

pub trait Owns {
    type Owned: Through + ?Sized;
}
impl Owns for u8 {
    type Owned = [u8];
}
impl Owns for u16 {
    // E0277.
    type Owned = str;
}
