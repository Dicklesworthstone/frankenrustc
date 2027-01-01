//! What lifetimes mean in signatures and bodies (plan §9.11).
//!
//! The walk over the bodies says here where a part of the crate starts in which lifetimes are bound, or in which those that
//! are left out stand for something else. A lifetime that is left out in the input of a function becomes a parameter of its
//! own, and in the output it is the one that `self` or the only input has.
//!
//! The rules are those of `rustc_resolve/src/late.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::{Fault, Ident, Name, What};

/// What a lifetime stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Lifetime {
    Static,
    /// A parameter, with the number of its node.
    Param(u32),
    /// A parameter that nobody wrote, with its number in [`Lifetimes::hidden`].
    Hidden(u32),
    /// The types in a body say it later.
    Inferred,
    /// There is an error already.
    Error,
}

/// A part of the crate, and what lifetimes mean in it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Around {
    /// Parameters are bound here, even if there are none.
    Params {
        /// The node that they belong to.
        owner: u32,
        /// Whether that is a bound. What is left out in `Fn(&u8)` is a parameter of it.
        is_bound: bool,
    },
    /// What is left out is a new parameter of this node. `in_paths` says whether a path may leave out its lifetimes.
    New {
        owner: u32,
        in_paths: bool,
    },
    /// What is left out is always the same.
    Same {
        lifetime: Lifetime,
        in_paths: bool,
    },
    /// Nothing can be left out.
    Refused,
    /// The output of a function whose inputs do not say what is left out.
    Unclear,
    /// The type of a constant parameter. It sees no lifetimes.
    ParamType,
    /// A constant that sees no lifetimes.
    Constant,
    Item,
    /// `impl a`. Its lifetimes do not count for the output of a function.
    ImplType,
}

/// The lifetimes that an input has: none, one, or more than one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Few {
    Nothing,
    One(Lifetime),
    Many,
}

impl Few {
    pub fn add(&mut self, lifetime: Lifetime) {
        *self = match *self {
            Few::Nothing => Few::One(lifetime),
            Few::One(known) if known == lifetime => return,
            _ => Few::Many,
        };
    }
}

/// See the head of this module.
#[derive(Default)]
pub struct Lifetimes {
    /// With the number of parameters before it.
    around: Vec<(Around, u32)>,
    params: Vec<(Ident, Lifetime)>,
    /// Those in the input of a function that is open, and whether the next one counts.
    counted: Vec<Lifetime>,
    counts: bool,
    /// The node that each parameter belongs to that nobody wrote.
    pub hidden: Vec<u32>,
    pub faults: Vec<Fault>,
}

impl Lifetimes {
    /// The result is for [`Lifetimes::close`].
    pub fn open(&mut self, around: Around) -> bool {
        self.around.push((around, self.params.len() as u32));
        if matches!(around, Around::Params { .. }) { self.counts } else { std::mem::take(&mut self.counts) }
    }

    pub fn close(&mut self, counts: bool) {
        let (_, start) = self.around.pop().expect("only what was opened is closed");
        for (_, param) in self.params.drain(start as usize..) {
            self.counted.retain(|&one| one != param);
        }
        self.counts = counts;
    }

    fn fault(&mut self, number: u16, name: Name) -> Lifetime {
        self.faults.push(Fault { what: What::Error(number), name });
        Lifetime::Error
    }

    /// Each part from the inside to the outside, with its parameters.
    fn outwards(&self) -> impl Iterator<Item = (Around, &[(Ident, Lifetime)])> {
        let mut end = self.params.len();
        self.around.iter().rev().map(move |&(around, start)| {
            let params = &self.params[start as usize..end];
            end = start as usize;
            (around, params)
        })
    }

    /// Binds a parameter in the part that was opened last. `text` is its name without hygiene.
    pub fn param(&mut self, name: Ident, text: &str, node: u32) -> Lifetime {
        let mut is_outside = false;
        for (at, (around, params)) in self.outwards().enumerate() {
            is_outside |= at > 0 && params.iter().any(|&(known, _)| known == name);
            if around == Around::Item {
                break;
            }
        }
        let is_twice = || self.outwards().next().is_some_and(|(_, all)| all.iter().any(|&(known, _)| known == name));
        if is_outside {
            return self.fault(496, name.name);
        }
        if is_twice() {
            return self.fault(403, name.name);
        }
        match text {
            "_" => return self.fault(637, name.name),
            "static" => return self.fault(262, name.name),
            _ => {}
        }
        self.params.push((name, Lifetime::Param(node)));
        Lifetime::Param(node)
    }

    /// Notes that a lifetime was used.
    pub fn used(&mut self, lifetime: Lifetime) -> Lifetime {
        if self.counts && !matches!(lifetime, Lifetime::Inferred | Lifetime::Error) {
            self.counted.push(lifetime);
        }
        lifetime
    }

    /// What `'a` means.
    pub fn named(&mut self, name: Ident) -> Lifetime {
        let mut parts = self.outwards();
        let wrong = loop {
            let Some((around, params)) = parts.next() else { break 261 };
            if let Some(&(_, lifetime)) = params.iter().find(|&&(known, _)| known == name) {
                drop(parts);
                return self.used(lifetime);
            }
            match around {
                Around::Item if parts.any(|(_, params)| params.iter().any(|&(known, _)| known == name)) => break 401,
                Around::Item => break 261,
                Around::ParamType => break 770,
                Around::Constant => break 0,
                _ => {}
            }
        };
        drop(parts);
        self.fault(wrong, name.name)
    }

    fn new_param(&mut self, owner: u32) -> Lifetime {
        self.hidden.push(owner);
        Lifetime::Hidden(self.hidden.len() as u32 - 1)
    }

    /// The part that says what stands for a lifetime that is left out.
    fn filler(&self) -> Option<Around> {
        let says_nothing = |around: &Around| {
            matches!(around, Around::Params { .. } | Around::ParamType | Around::ImplType | Around::Constant)
        };
        self.around.iter().rev().map(|&(around, _)| around).find(|around| !says_nothing(around))
    }

    /// What `'_` means, and `&` without a lifetime.
    pub fn left_out(&mut self, name: Name) -> Lifetime {
        match self.filler() {
            Some(Around::New { owner, .. }) => {
                let lifetime = self.new_param(owner);
                self.used(lifetime)
            }
            Some(Around::Same { lifetime, .. }) => self.used(lifetime),
            Some(Around::Refused) => self.fault(637, name),
            _ => self.fault(106, name),
        }
    }

    /// The same for the lifetimes that a path leaves out. There are so many of them.
    pub fn left_out_in_path(&mut self, name: Name, count: u32, mut found: impl FnMut(Lifetime)) {
        let around = self.filler();
        let wrong = match around {
            Some(Around::New { in_paths: false, .. } | Around::Same { in_paths: false, .. }) => Some(726),
            Some(Around::New { .. } | Around::Same { .. }) => None,
            _ => Some(106),
        };
        if let Some(wrong) = wrong {
            self.fault(wrong, name);
        }
        for _ in 0..count {
            let lifetime = match around {
                _ if wrong.is_some() => Lifetime::Error,
                Some(Around::New { owner, .. }) => self.new_param(owner),
                Some(Around::Same { lifetime, .. }) => lifetime,
                _ => unreachable!("anything else is wrong"),
            };
            found(self.used(lifetime));
        }
    }

    /// The bound that the parameters of `Fn(&u8)` belong to. There is none if it does not stand in one.
    pub fn bound(&self) -> Option<u32> {
        self.around.iter().rev().find_map(|&(around, _)| match around {
            Around::Params { owner, is_bound } => Some(is_bound.then_some(owner)),
            Around::Item => Some(None),
            _ => None,
        })?
    }

    /// Starts an input of a function, whose lifetimes count for the output.
    pub fn start_input(&mut self) -> (bool, usize) {
        (std::mem::replace(&mut self.counts, true), self.counted.len())
    }

    pub fn end_input(&mut self, (counts, start): (bool, usize)) -> Few {
        self.counts = counts;
        let mut few = Few::Nothing;
        self.counted.drain(start..).for_each(|lifetime| few.add(lifetime));
        few
    }
}
