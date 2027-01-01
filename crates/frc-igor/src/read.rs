//! Lets Cortex read the items of a crate and their bodies off Scalpel's tree (`CTX.04`).
//!
//! Cortex asks for what is not in the tree, such as the number of a definition and the values of constants. The `impl`s that
//! the compiler's derives make are not in the tree yet, so they come from rustc's HIR. Everything that is compared about
//! items is then the same as in [`crate::written`].

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::path::Path;
use std::time::Instant;

use frc_base::{Interner, Term, Terms};
use frc_cortex::collect::Collector;
use frc_cortex::facts::{Clause, Lookup, World};
use frc_cortex::read::bodies::{Bodies, Constructor, Found, Library};
use frc_cortex::read::{Outside, read};
use frc_cortex::types::{Def, Kind, Name};
use frc_cortex::written::Const;
use frc_scalpel::names;
use rustc_abi::ExternAbi;
use rustc_attr_ir::find_attr;
use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::{CtorKind, DefKind};
use rustc_hir::def_id::{CRATE_DEF_ID, DefId, LocalDefId};
use rustc_hir::{ExprKind, PrimTy, Safety};
use rustc_span::hygiene::{AstPass, ExpnKind, MacroKind};
use rustc_span::{Span, Symbol};

use crate::facts::{Items, sort};
use crate::outline;
use crate::resolve::Kept;
use crate::written::{self, Read};

struct Elsewhere<'a, 'tcx, 's> {
    items: &'a Items<'tcx, 's>,
    kept: &'a Kept,
    later: FxHashMap<u32, LocalDefId>,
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

impl<'a, 'tcx, 's> Elsewhere<'a, 'tcx, 's> {
    fn new(items: &'a Items<'tcx, 's>, kept: &'a Kept) -> Self {
        let tcx = items.tcx;
        let constants: Vec<_> = tcx.hir_body_owners().filter(|&def| tcx.def_kind(def) == DefKind::AnonConst).collect();
        let later = later(items, kept, &constants);
        let constants = constants.into_iter().collect();
        Elsewhere { items, kept, later, constants, missing: RefCell::default(), spent: Cell::new(0) }
    }
}

pub fn items(items: &Items<'_, '_>, kept: &Kept) -> (Read, How) {
    let tcx = items.tcx;
    let elsewhere = Elsewhere::new(items, kept);
    let start = Instant::now();
    let (written, _) = read(&kept.expanded, &elsewhere);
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

/// What was read of each body in the tree, or why it is left to rustc.
type ByItem = FxHashMap<LocalDefId, Result<Found, &'static str>>;

/// Reads the bodies of all items and constants, and tells how many nanoseconds that took with the facts about other items at hand.
pub fn bodies<'tcx>(world: &World<Items<'tcx, '_>>, terms: &Terms, kept: &Kept) -> (ByItem, u64) {
    let items = &world.loader;
    let elsewhere = Elsewhere::new(items, kept);
    let mut found = ByItem::default();
    let Some(outline) = outline::Elsewhere::outline(items) else { return (found, 0) };
    let (written, declared) = read(&kept.expanded, &elsewhere);
    elsewhere.missing.take();
    let (whole, meanings) = (kept.expanded.whole(), &kept.expanded.meanings);
    let [unnamed, later] = [&meanings.unnamed, &meanings.later]
        .map(|all| all.iter().map(|one| (whole.item(one).number(), one)).collect::<Vec<_>>());
    let mut time = 0;
    // The second time, all facts are there.
    for _ in 0..2 {
        let collector = Collector::new(&written, &outline, Interner::new(terms));
        let mut bodies = Bodies::new(&kept.expanded, &elsewhere, &declared, collector, world, terms);
        elsewhere.spent.set(0);
        outline.abroad.spent.set(0);
        let start = Instant::now();
        let mut add = |def, body| {
            let is_whole = elsewhere.missing.take().is_empty();
            found.insert(def, if is_whole { body } else { Err("a node that is nothing in rustc") });
        };
        for (item, place) in declared.items.iter().zip(0..) {
            let Some(item) = item else { continue };
            let def = items.def_id(written.item(*item).def).expect_local();
            add(def, bodies.body(place));
        }
        let unnamed = unnamed.iter().map(|(node, one)| (kept.nodes.get(node), one));
        let later = later.iter().map(|(node, one)| (elsewhere.later.get(node), one));
        for (def, one) in unnamed.chain(later) {
            if let Some(&def) = def
                && let Some(body) = bodies.constant(one)
            {
                add(def, body);
            }
        }
        time = start.elapsed().as_nanos() as u64 - elsewhere.spent.get() - outline.abroad.spent.get();
    }
    (found, time)
}

/// The definitions of arguments that turn out to be constants. rustc makes them so late that only their places say which is
/// which. If a macro writes such an argument twice, both have the same place, and the order decides.
fn later(items: &Items<'_, '_>, kept: &Kept, constants: &[LocalDefId]) -> FxHashMap<u32, LocalDefId> {
    let mut places: FxHashMap<Span, VecDeque<LocalDefId>> = FxHashMap::default();
    for &def in constants {
        places.entry(items.tcx.def_span(def)).or_default().push_back(def);
    }
    kept.later.iter().filter_map(|&(node, span)| Some((node, places.get_mut(&span)?.pop_front()?))).collect()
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
        let (nodes, later) = (&self.kept.nodes, &self.later);
        let constant = match nodes.get(&node).or_else(|| later.get(&node)).filter(|&of| self.constants.contains(of)) {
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

impl Library for Elsewhere<'_, '_, '_> {
    fn lang(&self, name: &str) -> Option<Def> {
        let item = LangItem::from_name(Symbol::intern(name))?;
        self.items.tcx.lang_items().get(item).map(|def| self.items.def(def))
    }

    fn lang_variant(&self, name: &str) -> Option<(Def, u32)> {
        self.lang(name).map(|def| self.variant_of(self.items.def_id(def)))
    }

    fn variant(&self, def: names::Def) -> (Def, u32) {
        self.variant_of(self.items.def_id(self.def(def)))
    }

    fn variant_named(&self, of: Def, name: &str) -> Option<u32> {
        let adt = self.items.tcx.adt_def(self.items.def_id(of));
        let place = adt.variants().iter().position(|variant| variant.name.as_str() == name);
        place.filter(|_| adt.is_enum()).map(|place| place as u32)
    }

    fn constructor(&self, of: Def, variant: u32) -> Constructor {
        match self.items.tcx.adt_def(self.items.def_id(of)).variant(variant.into()).ctor {
            Some((CtorKind::Fn, def)) => Constructor::Function(self.items.def(def)),
            Some((CtorKind::Const, _)) => Constructor::Unit,
            None => Constructor::None,
        }
    }

    fn parent(&self, of: Def) -> Def {
        self.items.def(self.items.tcx.parent(self.items.def_id(of)))
    }

    fn environment(&self, of: Def) -> Vec<Clause> {
        self.items.environment(self.items.def_id(of))
    }

    fn lookup(&self, name: &str, traits: &[names::Def]) -> Lookup {
        let traits = traits.iter().map(|&of| self.items.def_id(self.def(of))).collect();
        self.items.lookup(Symbol::intern(name), traits)
    }

    fn coroutine(&self, function: u32) -> Option<Def> {
        let function = *self.kept.nodes.get(&function)?;
        match self.items.tcx.hir_maybe_body_owned_by(function)?.value.kind {
            ExprKind::Closure(closure) => Some(self.items.def(closure.def_id.to_def_id())),
            _ => None,
        }
    }

    fn constant_inputs(&self, function: Def) -> Vec<u32> {
        let function = self.items.def_id(function);
        if function.is_local() {
            return Vec::new();
        }
        let found = find_attr!(self.items.tcx, function, RustcLegacyConstGenerics { fn_indexes, .. } => {
            fn_indexes.iter().map(|&(at, _)| at as u32).collect()
        });
        found.unwrap_or_default()
    }

    fn size_of(&self, file: &Path) -> Option<usize> {
        std::fs::metadata(file).ok().map(|file| file.len() as usize)
    }
}

impl Elsewhere<'_, '_, '_> {
    /// The type and the number of a variant, which a struct has too, or of what has its constructor.
    fn variant_of(&self, mut def: DefId) -> (Def, u32) {
        let tcx = self.items.tcx;
        if let DefKind::Ctor(..) = tcx.def_kind(def) {
            def = tcx.parent(def);
        }
        if tcx.def_kind(def) != DefKind::Variant {
            return (self.items.def(def), 0);
        }
        let of = tcx.parent(def);
        (self.items.def(of), tcx.adt_def(of).variant_index_with_id(def).as_u32())
    }
}
