//! Lets Cortex read the items of a crate off Scalpel's tree (`CTX.04/1`).
//!
//! Cortex asks for what is not in the tree, such as the number of a definition and the values of constants. The `impl`s that
//! the compiler's derives make are not in the tree yet, so they come from rustc's HIR. Everything that is compared about
//! items is then the same as in [`crate::written`].

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::time::Instant;

use frc_base::Term;
use frc_cortex::read::{Outside, read};
use frc_cortex::types::{Def, Kind, Name};
use frc_cortex::written::Const;
use frc_scalpel::names;
use rustc_abi::ExternAbi;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CRATE_DEF_ID, LocalDefId};
use rustc_hir::{PrimTy, Safety};
use rustc_span::hygiene::{AstPass, ExpnKind, MacroKind};
use rustc_span::{Span, Symbol};

use crate::facts::{Items, sort};
use crate::resolve::Kept;
use crate::written::{self, Read};

struct Elsewhere<'a, 'tcx, 's> {
    items: &'a Items<'tcx, 's>,
    kept: &'a Kept,
    arguments: FxHashMap<u32, LocalDefId>,
    /// The constants that are definitions of their own in rustc. With some features, not all are.
    constants: FxHashSet<LocalDefId>,
    /// Nodes that rustc does not have, which should not be.
    missing: RefCell<Vec<u32>>,
    /// How long rustc worked on constants, in nanoseconds.
    spent: Cell<u64>,
}

/// How the items were read.
pub struct How {
    /// So many were in the tree, and so many had to come from rustc.
    pub counts: [usize; 2],
    /// What it took to read those in the tree without the values of constants, in nanoseconds.
    pub time: u64,
    /// What should not be.
    pub faults: Vec<String>,
}

pub fn items(items: &Items<'_, '_>, kept: &Kept) -> (Read, How) {
    let tcx = items.tcx;
    let constants: Vec<_> = tcx.hir_body_owners().filter(|&def| tcx.def_kind(def) == DefKind::AnonConst).collect();
    let arguments = arguments(items, kept, &constants);
    let constants = constants.into_iter().collect();
    let elsewhere = Elsewhere { items, kept, arguments, constants, missing: RefCell::default(), spent: Cell::new(0) };
    let start = Instant::now();
    let written = read(&kept.expanded, &elsewhere);
    let time = start.elapsed().as_nanos() as u64 - elsewhere.spent.get();
    let defs: Vec<_> = written.items.iter().map(|item| items.def_id(item.def).expect_local()).collect();
    let first = defs.len();
    let read = written::rest(items, written, defs);
    let mut faults: Vec<_> =
        elsewhere.missing.take().into_iter().map(|node| format!("node {node} is nothing in rustc")).collect();
    for &item in &read.items[first..] {
        // The names of members come from what people write.
        let made = match tcx.def_kind(item).is_assoc() {
            true => tcx.local_parent(item),
            false => item,
        };
        let kind = tcx.def_span(made).ctxt().outer_expn_data().kind;
        if !matches!(kind, ExpnKind::Macro(MacroKind::Derive, _) | ExpnKind::AstPass(AstPass::ProcMacroHarness)) {
            faults.push(format!("{} is not in the tree", tcx.def_path_str(item)));
        }
    }
    let counts = [first, read.items.len() - first];
    (read, How { counts, time, faults })
}

/// The definitions of arguments that are the name of a constant. rustc makes them so late that only their places say which
/// is which. If a macro uses such a name twice, both have the same place, and the order decides.
fn arguments(items: &Items<'_, '_>, kept: &Kept, constants: &[LocalDefId]) -> FxHashMap<u32, LocalDefId> {
    let mut places: FxHashMap<Span, VecDeque<LocalDefId>> = FxHashMap::default();
    for &def in constants {
        places.entry(items.tcx.def_span(def)).or_default().push_back(def);
    }
    kept.arguments.iter().filter_map(|&(node, span)| Some((node, places.get_mut(&span)?.pop_front()?))).collect()
}

impl Outside for Elsewhere<'_, '_, '_> {
    fn def(&self, def: names::Def) -> Def {
        match self.kept.foreign.get(&def) {
            Some(&foreign) => self.items.def(foreign),
            None => self.node(def.number),
        }
    }

    fn node(&self, node: u32) -> Def {
        let def = self.kept.nodes.get(&node).copied().unwrap_or_else(|| {
            self.missing.borrow_mut().push(node);
            CRATE_DEF_ID
        });
        self.items.def(def.to_def_id())
    }

    fn hidden(&self, place: u32) -> Def {
        let def = self.kept.hidden[place as usize].unwrap_or_else(|| {
            self.missing.borrow_mut().push(self.kept.expanded.meanings.hidden[place as usize]);
            CRATE_DEF_ID
        });
        self.items.def(def.to_def_id())
    }

    fn trait_of(&self, item: names::Def) -> Def {
        let item = self.items.def_id(self.def(item));
        self.items.def(self.items.tcx.parent(item))
    }

    fn name(&self, text: &str) -> Name {
        self.items.name(Symbol::intern(text))
    }

    fn primitive(&self, name: &str) -> Term {
        let ty = PrimTy::from_name(Symbol::intern(name)).expect("Scalpel knows these names from rustc");
        written::primitive(self.items, ty)
    }

    fn never(&self) -> Term {
        self.items.with_types(|types| types.common.never)
    }

    fn foreign_type(&self, of: Def) -> Term {
        self.items.with_types(|types| types.leaf(Kind::Foreign, of.0))
    }

    fn constant(&self, node: u32) -> Const {
        let start = Instant::now();
        let (nodes, arguments) = (&self.kept.nodes, &self.arguments);
        let constant = match nodes.get(&node).or_else(|| arguments.get(&node)).filter(|&of| self.constants.contains(of))
        {
            Some(&of) => written::anonymous(self.items, of),
            None => Const::Other("a constant that rustc has in another form"),
        };
        self.spent.set(self.spent.get() + start.elapsed().as_nanos() as u64);
        constant
    }

    fn sort(&self, abi: &str, is_variadic: bool, is_unsafe: bool) -> Option<u32> {
        let safety = if is_unsafe { Safety::Unsafe } else { Safety::Safe };
        abi.parse::<ExternAbi>().ok().map(|abi| sort(abi, is_variadic, safety))
    }

    fn has_feature(&self, feature: &str) -> bool {
        self.items.tcx.features().enabled(Symbol::intern(feature))
    }

    fn target_features_are_unsafe(&self) -> bool {
        !self.items.tcx.sess.target.is_like_wasm
    }
}
