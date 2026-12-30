//! Types that contain a value of their own type and so have no size, and some that only look like it. rustc stops at the
//! first one, so Cortex has to judge them before it.
#![allow(dead_code)]

mod wrong {
    pub struct Direct {
        a: u8,
        b: Direct,
    }

    pub struct First {
        a: (u8, Option<Second>),
    }

    pub struct Second {
        a: [First; 2],
    }

    /// The length does not matter.
    pub struct Empty {
        a: [Empty; 0],
    }

    pub struct Through {
        a: super::right::Second<u8, Through>,
    }

    pub enum List {
        End,
        More(u8, List),
    }

    pub union Either {
        a: u8,
        b: std::mem::ManuallyDrop<Either>,
    }

    /// Whether the parameter is used does not matter either.
    pub struct Growing<T> {
        a: Option<Growing<(T, T)>>,
    }

    /// It has a size, if the type inside of it has one.
    pub struct Around {
        a: Direct,
    }

    /// An entry of another crate has the key as its second parameter, behind a lifetime, and holds it as it is.
    pub struct Late<'a> {
        a: std::collections::hash_map::Entry<'a, Late<'a>, u8>,
    }
}

mod right {
    use std::marker::PhantomData;

    pub struct Behind<'a> {
        a: Box<Behind<'a>>,
        b: Vec<Behind<'a>>,
        c: *const Behind<'a>,
        d: Option<&'a Behind<'a>>,
        e: fn(Behind<'a>) -> Behind<'a>,
        f: PhantomData<Behind<'a>>,
    }

    pub struct Second<A, B> {
        a: PhantomData<A>,
        b: B,
    }

    pub struct Nowhere {
        a: Second<Nowhere, u8>,
        b: Second<Box<Nowhere>, Second<u8, u16>>,
    }

    /// The value of an entry is behind a reference.
    pub struct Late<'a> {
        a: std::collections::hash_map::Entry<'a, u8, Late<'a>>,
    }

    pub struct Growing<T> {
        a: T,
        b: Option<Box<Growing<(T, T)>>>,
    }

    pub trait Has {
        type Own;
    }

    impl Has for u8 {
        type Own = Named;
    }

    /// rustc looks at such a type only when it needs to know the size.
    pub struct Named {
        a: <u8 as Has>::Own,
    }
}
