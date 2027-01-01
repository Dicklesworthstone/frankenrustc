//! What Scalpel found, for the phases that come later (`CTX.04/1`).
//!
//! If Scalpel's own expansion is the same as rustc's, Cortex can read the crate off Scalpel's tree. Nothing in this tree has
//! a number of rustc, so what belongs together is written down here, as the comparison has learned it.

use std::sync::{Arc, Mutex, PoisonError};

use frc_scalpel::expand::Expanded;
use frc_scalpel::names::{Def, DefKind};
use frc_scalpel::tree::NodeKind;
use rustc_ast::{AssocItemKind, ForeignItemKind, ItemKind};
use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def_id::{DefId, DefIndex, LocalDefId};
use rustc_span::Span;

use super::outside::Outside;
use super::own::{Class, Pairs};
use super::{Resolve, with_seen};

static KEPT: Mutex<Option<Arc<Kept>>> = Mutex::new(None);

pub struct Kept {
    pub expanded: Expanded,
    /// The definition of rustc that stands at a node.
    pub nodes: FxHashMap<u32, LocalDefId>,
    /// The same for lifetimes that nobody wrote, by their places.
    pub hidden: Vec<Option<LocalDefId>>,
    /// The definitions of other crates that the tree mentions.
    pub foreign: FxHashMap<Def, DefId>,
    /// The nodes of [`Meanings::later`](frc_scalpel::expand::Meanings::later), and where they stand in rustc's tree.
    pub later: Vec<(u32, Span)>,
}

/// What was kept, if all was the same.
pub fn kept() -> Option<Arc<Kept>> {
    KEPT.lock().unwrap_or_else(PoisonError::into_inner).clone()
}

/// What is left of Scalpel's own expansion.
pub struct Found<'tcx> {
    pub expanded: Expanded,
    pub world: Outside<'tcx>,
    pub numbers: Pairs<(Class, u32)>,
}

/// The kind that an item has in Scalpel's tree, if Cortex reads such items.
pub fn of_item(item: &ItemKind) -> Option<NodeKind> {
    Some(match item {
        ItemKind::Static(..) => NodeKind::Static,
        ItemKind::Const(..) => NodeKind::Const,
        ItemKind::ConstBlock(..) => NodeKind::ConstItem,
        ItemKind::Fn(..) => NodeKind::Fn,
        ItemKind::ForeignMod(..) => NodeKind::ForeignMod,
        ItemKind::TyAlias(..) => NodeKind::TypeAlias,
        ItemKind::Enum(..) => NodeKind::Enum,
        ItemKind::Struct(..) => NodeKind::Struct,
        ItemKind::Union(..) => NodeKind::Union,
        ItemKind::Trait(..) => NodeKind::Trait,
        ItemKind::Impl(..) => NodeKind::Impl,
        _ => return None,
    })
}

pub fn of_member(item: &AssocItemKind) -> Option<NodeKind> {
    Some(match item {
        AssocItemKind::Const(..) => NodeKind::Const,
        AssocItemKind::Fn(..) => NodeKind::Fn,
        AssocItemKind::Type(..) => NodeKind::TypeAlias,
        _ => return None,
    })
}

pub fn of_foreign(item: &ForeignItemKind) -> Option<NodeKind> {
    Some(match item {
        ForeignItemKind::Static(..) => NodeKind::Static,
        ForeignItemKind::Fn(..) => NodeKind::Fn,
        ForeignItemKind::TyAlias(..) => NodeKind::TypeAlias,
        ForeignItemKind::MacCall(..) => return None,
    })
}

fn has_definition(kind: DefKind) -> bool {
    use DefKind::*;
    !matches!(kind, Primitive | Builtin | OpenCrate | Tool | OfTool | Helper | EarlyHelper | Error)
}

fn is_read(kind: NodeKind) -> bool {
    use NodeKind::*;
    matches!(kind, Static | Const | ConstItem | Fn | ForeignMod | TypeAlias | Enum | Struct | Union | Trait | Impl)
}

impl Resolve<'_> {
    /// Keeps the tree if somebody reads it. The first number in `lifetimes` says whether a parameter is written.
    pub(super) fn keep(&mut self, lifetimes: &Pairs<(bool, u32)>) {
        let found = self.found.take().filter(|_| crate::phases().items || crate::phases().types);
        let Some(Found { expanded, world, mut numbers }) = found else { return };
        let whole = expanded.whole();
        let items = expanded.meanings.items.iter().map(|item| whole.item(item));
        let items: Vec<_> = items.filter(|at| is_read(at.kind())).map(|at| (at.kind(), at.number())).collect();
        let mut are = |ours: u32, theirs: u32| numbers.are((Class::Def, ours), (Class::Def, theirs * 2));
        let other = items
            .iter()
            .zip(&self.events.items)
            .position(|(ours, theirs)| ours.0 != theirs.0 || !are(ours.1, theirs.1.as_u32()));
        let unnamed = &expanded.meanings.unnamed;
        let another = unnamed.iter().map(|one| whole.item(one).number()).zip(&self.events.unnamed);
        let another = { another }.position(|(ours, theirs)| !are(ours, theirs.as_u32()));
        let later = expanded.meanings.later.iter().map(|one| whole.item(one).number());
        let later: Vec<_> = later.zip(self.meanings.later.iter().map(|node| self.events.spans[node])).collect();
        let counts = [
            [items.len(), unnamed.len(), expanded.meanings.later.len()],
            [self.events.items.len(), self.events.unnamed.len(), self.meanings.later.len()],
        ];
        if other.is_some() || another.is_some() || counts[0] != counts[1] {
            let what = format!("{other:?} of the items, {another:?} of those without a name, and there are {counts:?}");
            return with_seen(|seen| seen.find("another definition alone", "", what));
        }

        let local = |index: u32| LocalDefId { local_def_index: DefIndex::from_u32(index) };
        let mut nodes: FxHashMap<u32, LocalDefId> = FxHashMap::default();
        for (&(class, ours), &(_, theirs)) in &numbers.there {
            if class == Class::Def
                && let Some(&def) = self.defs.get(&(theirs / 2))
            {
                nodes.insert(ours, def);
            }
        }
        let mut hidden = vec![None; expanded.meanings.hidden.len()];
        for (&(is_written, ours), &(_, theirs)) in &lifetimes.there {
            if is_written {
                nodes.insert(ours, local(theirs));
            } else {
                hidden[ours as usize] = Some(local(theirs));
            }
        }
        let traits = expanded.meanings.lists.iter().flatten().copied();
        let foreign = expanded.meanings.paths.iter().map(|(_, found)| found.def).chain(traits);
        // The others have no definition in any crate, and their numbers say something else.
        let foreign = foreign.filter(|&def| has_definition(def.kind) && world.is_foreign(def));
        let foreign = foreign.map(|def| (def, world.def_id(def))).collect();
        let kept = Kept { expanded, nodes, hidden, foreign, later };
        *KEPT.lock().unwrap_or_else(PoisonError::into_inner) = Some(Arc::new(kept));
    }
}
