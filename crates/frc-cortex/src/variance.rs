//! How a type depends on its parameters: whether `Type<'long>` can stand for `Type<'short>`, or the other way round (plan
//! §11, and spike K10 in §26.3).
//!
//! The rules follow `rustc_hir_analysis/src/variance/constraints.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::collections::HashMap;

use frc_base::{Flags, Term};

use crate::facts::Fast;
use crate::types::{Def, Kind, Types};

/// The ways in which a parameter is used, as a set of the two that there are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Use(u8);

impl Use {
    /// Nothing depends on the parameter.
    pub const NONE: Use = Use(0);
    /// A subtype as the argument makes a subtype, as for `&T`.
    pub const SAME: Use = Use(1);
    /// A subtype as the argument makes a supertype, as for the inputs of a function.
    pub const REVERSED: Use = Use(2);
    /// Only equal arguments make types that fit, as for `&mut T`.
    pub const EQUAL: Use = Use(3);

    /// How something is used that is used so inside of something that is used like this.
    pub fn inside(self, inner: Use) -> Use {
        if self == Use::EQUAL {
            // Even what nothing depends on has to be the same there.
            return self;
        }
        let same = if self.is_same() { inner.0 } else { 0 };
        let reversed = if self.is_reversed() { (inner.0 & 1) << 1 | inner.0 >> 1 } else { 0 };
        Use(same | reversed)
    }

    fn and(self, other: Use) -> Use {
        Use(self.0 | other.0)
    }

    pub fn is_same(self) -> bool {
        self.0 & 1 != 0
    }

    pub fn is_reversed(self) -> bool {
        self.0 & 2 != 0
    }

    /// How the argument of a reference or pointer is used.
    pub fn behind(self, is_mutable: bool) -> Use {
        self.inside(if is_mutable { Use::EQUAL } else { Use::SAME })
    }
}

/// Adds how a term with lifetimes uses each parameter. `of` tells it about a type with a definition.
fn add<'k>(types: &Types<'_>, term: Term, how: Use, of: &impl Fn(Def) -> &'k [Use], found: &mut [Use]) {
    let view = types.view(term);
    if !view.flags().has_any(Flags::PARAM) {
        return;
    }
    let last = view.len().saturating_sub(1);
    match Kind::of(&view) {
        Kind::Param | Kind::Life => {
            let one = &mut found[view.data() as usize];
            *one = one.and(how);
        }
        Kind::Adt => {
            for (arg, &inner) in view.args().zip(of(Def(view.data()))) {
                add(types, arg, how.inside(inner), of, found);
            }
        }
        Kind::Ref | Kind::Ptr => {
            for (n, arg) in view.args().enumerate() {
                add(types, arg, if n == 0 { how.behind(view.data() == 1) } else { how }, of, found);
            }
        }
        Kind::FnPtr => {
            for (n, arg) in view.args().enumerate() {
                add(types, arg, if n == last { how } else { how.inside(Use::REVERSED) }, of, found);
            }
        }
        // Traits do not say how they use their parameters.
        Kind::Alias | Kind::Rigid | Kind::Opaque => {
            view.args().for_each(|arg| add(types, arg, Use::EQUAL, of, found));
        }
        Kind::Dyn => {
            for (n, arg) in view.args().enumerate() {
                add(types, arg, if n == last { how } else { Use::EQUAL }, of, found);
            }
        }
        _ => view.args().for_each(|arg| add(types, arg, how, of, found)),
    }
}

/// How the types of a crate use their parameters. Each comes with its fields and with the number of its parameters. They may
/// depend on each other, so this begins with nothing and goes on until nothing is added. `abroad` tells about other crates.
pub(crate) fn find<'k>(
    types: &Types<'_>,
    all: &[(Def, &[Term], usize)],
    abroad: impl Fn(Def) -> &'k [Use],
) -> HashMap<Def, Vec<Use>, Fast> {
    let mut known: HashMap<_, _, Fast> = all.iter().map(|&(def, _, count)| (def, vec![Use::NONE; count])).collect();
    loop {
        let mut is_done = true;
        for &(def, fields, _) in all {
            let mut uses = known[&def].clone();
            let of = |def: Def| known.get(&def).map_or_else(|| abroad(def), Vec::as_slice);
            fields.iter().for_each(|&field| add(types, field, Use::SAME, &of, &mut uses));
            if uses != known[&def] {
                known.insert(def, uses);
                is_done = false;
            }
        }
        if is_done {
            return known;
        }
    }
}
