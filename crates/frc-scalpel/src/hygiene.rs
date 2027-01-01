//! Which macro wrote a name (plan §9.4). Two names that read the same are different if different macros wrote them.
//!
//! After `rustc_span/src/hygiene.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::collections::HashMap;
use std::fmt;

use crate::lex::Edition;

/// The macros that wrote a token, one inside of the other. The root is what a person wrote.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Context(pub u32);

impl Context {
    pub const ROOT: Context = Context(0);
    /// There can be so many. A crate with more of them goes to rustc.
    pub const COUNT: u32 = 1 << 27;
}

impl fmt::Debug for Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// One call of a macro. The first one stands for the crate itself.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Expansion(pub u32);

impl Expansion {
    pub const ROOT: Expansion = Expansion(0);
}

/// Which names that a macro writes can be seen from outside.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Transparency {
    /// All of them. No macro that is written in Rust has this.
    Transparent,
    /// `macro_rules!`: variables, labels and `$crate` belong to the macro, all else to the place of the call.
    SemiOpaque,
    /// `macro`: none.
    Opaque,
}

#[derive(Clone)]
struct ContextData {
    parent: Context,
    expansion: Expansion,
    transparency: Transparency,
    /// This context without the calls that are not [`Transparency::Opaque`].
    opaque: Context,
    /// This context without those that are [`Transparency::Transparent`].
    opaque_and_semiopaque: Context,
}

#[derive(Clone, Copy, Debug)]
pub struct ExpansionData {
    /// Who wrote the call.
    pub call: Context,
    /// The edition of the macro.
    pub edition: Edition,
}

/// All contexts and expansions of a crate.
#[derive(Clone)]
pub struct Hygiene {
    contexts: Vec<ContextData>,
    expansions: Vec<ExpansionData>,
    /// For each expansion the first context that ends with it, or the root if there is none. Most calls need no other.
    firsts: Vec<Context>,
    /// All other contexts.
    known: HashMap<(Context, Expansion, Transparency), Context>,
}

impl Hygiene {
    pub fn new(edition: Edition) -> Hygiene {
        let root = ContextData {
            parent: Context::ROOT,
            expansion: Expansion(0),
            transparency: Transparency::Opaque,
            opaque: Context::ROOT,
            opaque_and_semiopaque: Context::ROOT,
        };
        let expansions = vec![ExpansionData { call: Context::ROOT, edition }];
        Hygiene { contexts: vec![root], expansions, firsts: vec![Context::ROOT], known: HashMap::new() }
    }

    pub fn add_expansion(&mut self, data: ExpansionData) -> Expansion {
        self.expansions.push(data);
        self.firsts.push(Context::ROOT);
        Expansion(self.expansions.len() as u32 - 1)
    }

    /// Corrects what was said of an expansion before anything was written by it.
    pub fn set_expansion(&mut self, expansion: Expansion, data: ExpansionData) {
        self.expansions[expansion.0 as usize] = data;
    }

    /// How many contexts and expansions there are.
    pub fn counts(&self) -> [usize; 2] {
        [self.contexts.len(), self.expansions.len()]
    }

    fn data(&self, context: Context) -> &ContextData {
        &self.contexts[context.0 as usize]
    }

    /// The last call that is part of a context, and what remains without it.
    pub fn without_last(&self, context: Context) -> Option<(Context, Expansion, Transparency)> {
        let data = self.data(context);
        (context != Context::ROOT).then_some((data.parent, data.expansion, data.transparency))
    }

    /// Who wrote a call.
    pub fn call_of(&self, expansion: Expansion) -> Context {
        self.expansions[expansion.0 as usize].call
    }

    /// The edition of what is written in a context.
    pub fn edition(&self, context: Context) -> Edition {
        self.expansions[self.data(context).expansion.0 as usize].edition
    }

    /// What decides whether two names that `macro_rules!` see are the same one.
    pub fn of_macro_rules(&self, context: Context) -> Context {
        self.data(context).opaque_and_semiopaque
    }

    /// What decides that for all names that only `macro` hides.
    pub fn of_macros(&self, context: Context) -> Context {
        self.data(context).opaque
    }

    /// Whether more contexts fit. One call adds only a few, but how many depends on how deep it stands.
    pub fn has_room(&self) -> bool {
        self.contexts.len() < Context::COUNT as usize / 2
    }

    /// The context of a token that stands in a macro, after this call has put it into its result.
    pub fn apply(&mut self, context: Context, expansion: Expansion, transparency: Transparency) -> Context {
        if transparency == Transparency::Opaque {
            return self.add(context, expansion, transparency);
        }
        let call = self.expansions[expansion.0 as usize].call;
        let call =
            if transparency == Transparency::SemiOpaque { self.of_macros(call) } else { self.of_macro_rules(call) };
        if call == Context::ROOT {
            return self.add(context, expansion, transparency);
        }
        // `macro_rules!` that is called by a `macro` belongs to it, as if it had been defined there.
        let mut marks = Vec::new();
        let mut rest = context;
        while let Some((parent, expansion, transparency)) = self.without_last(rest) {
            marks.push((expansion, transparency));
            rest = parent;
        }
        let context = marks.into_iter().rev().fold(call, |context, (expansion, transparency)| {
            // Each of them is a call that this one stands in.
            self.add(context, expansion, transparency)
        });
        self.add(context, expansion, transparency)
    }

    /// The context with one more call, without asking where that call stands.
    pub fn add(&mut self, parent: Context, expansion: Expansion, transparency: Transparency) -> Context {
        let key = (parent, expansion, transparency);
        let context = Context(self.contexts.len() as u32);
        let first = self.firsts[expansion.0 as usize];
        if first == Context::ROOT {
            self.firsts[expansion.0 as usize] = context;
        } else if self.without_last(first) == Some(key) {
            return first;
        } else if let Some(&known) = self.known.get(&key) {
            return known;
        } else {
            self.known.insert(key, context);
        }
        let ContextData { opaque, opaque_and_semiopaque, .. } = *self.data(parent);
        self.contexts.push(ContextData { parent, expansion, transparency, opaque, opaque_and_semiopaque });
        if transparency == Transparency::Opaque {
            self.contexts[context.0 as usize].opaque = self.add(opaque, expansion, transparency);
        }
        if transparency != Transparency::Transparent {
            let both = self.add(opaque_and_semiopaque, expansion, transparency);
            self.contexts[context.0 as usize].opaque_and_semiopaque = both;
        }
        context
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_macro_in_a_macro_belongs_to_it() {
        let mut all = Hygiene::new(Edition::E2021);
        let root = Context::ROOT;
        // `macro outer() { rules!() }`, where `rules!` is a `macro_rules!` of the crate.
        let outer = all.add_expansion(ExpansionData { call: root, edition: Edition::E2024 });
        let in_outer = all.apply(root, outer, Transparency::Opaque);
        assert_eq!((all.of_macros(in_outer), all.of_macro_rules(in_outer)), (in_outer, in_outer));
        assert_eq!((all.edition(root), all.edition(in_outer)), (Edition::E2021, Edition::E2024));
        let rules = all.add_expansion(ExpansionData { call: in_outer, edition: Edition::E2018 });
        let written = all.apply(root, rules, Transparency::SemiOpaque);
        assert_eq!(all.without_last(written), Some((in_outer, rules, Transparency::SemiOpaque)));
        assert_eq!((all.of_macros(written), all.of_macro_rules(written)), (in_outer, written));
        // The same call gives the same context to all that it writes.
        assert_eq!(all.apply(root, rules, Transparency::SemiOpaque), written);
        // Called by a person, it has only itself.
        let alone = all.add_expansion(ExpansionData { call: root, edition: Edition::E2018 });
        let written = all.apply(root, alone, Transparency::SemiOpaque);
        assert_eq!(all.without_last(written), Some((root, alone, Transparency::SemiOpaque)));
        assert_eq!((all.of_macros(written), all.of_macro_rules(written)), (root, written));
    }
}
