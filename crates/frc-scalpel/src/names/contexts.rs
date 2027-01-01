//! Where a macro looks for the names that it writes.
//!
//! A name written by a `macro` means what it means at the definition. So a lookup takes calls off the end of the name's
//! context, one after the other, until it stands in the module where it looks. After `adjust`, `glob_adjust` and
//! `reverse_glob_adjust` in `rustc_span/src/hygiene.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::{Def, ModuleId, Use};
use crate::hygiene::{Context, Expansion, ExpansionData, Hygiene};
use crate::lex::Edition;

/// Where the names that an expansion writes are looked up.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Home {
    /// Where this macro is defined.
    Macro(Def),
    Module(ModuleId),
}

/// What is known of a call apart from [`ExpansionData`].
#[derive(Clone, Copy, Debug)]
pub struct Origin {
    /// The expansion that the call stands in. The crate stands in itself.
    pub parent: Expansion,
    /// How the macro was called. `None` for what the compiler adds by itself.
    pub how: Option<Use>,
    pub home: Home,
    /// The macro is `#[macro_export(local_inner_macros)]`: it finds the macros that it calls in its own crate.
    pub is_local_inside: bool,
}

/// All contexts of the crate, with what lookups need to know of them.
#[derive(Clone)]
pub struct Contexts {
    pub hygiene: Hygiene,
    /// By the number of the expansion.
    origins: Vec<Origin>,
}

impl Contexts {
    pub(super) fn new(edition: Edition, root: ModuleId) -> Contexts {
        let home = Home::Module(root);
        let crate_itself = Origin { parent: Expansion::ROOT, how: None, home, is_local_inside: false };
        Contexts { hygiene: Hygiene::new(edition), origins: vec![crate_itself] }
    }

    pub fn add_expansion(&mut self, data: ExpansionData, origin: Origin) -> Expansion {
        let expansion = self.hygiene.add_expansion(data);
        debug_assert_eq!(expansion.0 as usize, self.origins.len());
        self.origins.push(origin);
        expansion
    }

    pub fn origin(&self, expansion: Expansion) -> &Origin {
        &self.origins[expansion.0 as usize]
    }

    /// An expansion of a call whose macro is not known yet.
    pub fn add_open(&mut self) -> Expansion {
        let edition = self.hygiene.edition(Context::ROOT);
        let origin = self.origins[0];
        self.add_expansion(ExpansionData { call: Context::ROOT, edition }, origin)
    }

    /// Says what such a call calls, once that is known.
    pub fn set(&mut self, expansion: Expansion, data: ExpansionData, origin: Origin) {
        self.hygiene.set_expansion(expansion, data);
        self.origins[expansion.0 as usize] = origin;
    }

    /// The last call that is part of the context.
    pub(super) fn last(&self, context: Context) -> Expansion {
        self.hygiene.without_last(context).map_or(Expansion::ROOT, |(_, expansion, _)| expansion)
    }

    /// Takes the last call off.
    pub(super) fn take_last(&self, context: &mut Context) -> Expansion {
        let Some((parent, expansion, _)) = self.hygiene.without_last(*context) else { return Expansion::ROOT };
        *context = parent;
        expansion
    }

    /// Whether `inner` stands in what `outer` made, or is the same one.
    pub(super) fn is_inside(&self, mut inner: Expansion, outer: Expansion) -> bool {
        // A call has a greater number than the one that made it, except when it comes from another crate.
        while inner != outer {
            if inner == Expansion::ROOT {
                return false;
            }
            inner = self.origin(inner).parent;
        }
        true
    }

    /// The context as seen by a module that `expansion` made. Returns the outermost call that was taken off.
    pub(super) fn adjust(&self, context: &mut Context, expansion: Expansion) -> Option<Expansion> {
        let mut taken = None;
        while *context != Context::ROOT && !self.is_inside(expansion, self.last(*context)) {
            taken = Some(self.take_last(context));
        }
        taken
    }

    /// The context as seen by a module that `expansion` made, through a glob written in the context `glob`. Returns the call
    /// whose definition decides what may be seen. It is `None` if the name cannot be seen through this glob.
    pub(super) fn adjust_for_glob(
        &self,
        context: &mut Context,
        expansion: Expansion,
        glob: Context,
    ) -> Option<Option<Expansion>> {
        let mut taken = None;
        let mut glob = self.hygiene.of_macros(glob);
        while glob != Context::ROOT && !self.is_inside(expansion, self.last(glob)) {
            let last = self.take_last(&mut glob);
            if self.take_last(context) != last {
                return None;
            }
            taken = Some(last);
        }
        self.adjust(context, expansion).is_none().then_some(taken)
    }

    /// The other direction: which context has to be asked for, so that it finds this one through the glob.
    pub(super) fn adjust_from_glob(
        &mut self,
        context: &mut Context,
        expansion: Expansion,
        glob: Context,
    ) -> Option<Option<Expansion>> {
        // Nearly every name and glob is written by a person or by `macro_rules!`.
        let mut glob = self.hygiene.of_macros(glob);
        if glob == Context::ROOT && *context == Context::ROOT {
            return Some(None);
        }
        if self.adjust(context, expansion).is_some() {
            return None;
        }
        let mut marks = Vec::new();
        while let Some((parent, last, how)) = self.hygiene.without_last(glob)
            && !self.is_inside(expansion, last)
        {
            marks.push((last, how));
            glob = parent;
        }
        let taken = marks.last().map(|&(last, _)| last);
        for (last, how) in marks.into_iter().rev() {
            *context = self.hygiene.apply(*context, last, how);
        }
        Some(taken)
    }
}
