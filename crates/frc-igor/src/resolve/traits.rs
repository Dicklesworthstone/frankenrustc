//! Which traits are in scope where a name is found by its type, in rustc and in Scalpel (`SCL.07`).
//!
//! [`Bodies`](super::bodies::Bodies) notes each method call and each path that can have such a name. rustc has a list for those
//! that have one, and Scalpel made its lists in the same order, as it expanded the crate by itself.

use frc_scalpel::names::Def;
use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def_id::DefId;
use rustc_middle::middle::resolve::ResolverAstLowering;

use super::own::Class;
use super::{Resolve, Wrong, owners, with_seen};

/// Each trait once, in an order that depends on nothing else.
fn set(traits: impl IntoIterator<Item = DefId>) -> Vec<DefId> {
    let mut all: Vec<_> = traits.into_iter().collect();
    all.sort_unstable_by_key(|def| (def.krate.as_u32(), def.index.as_u32()));
    all.dedup();
    all
}

impl Resolve<'_> {
    /// Every list must have the same traits in both. Their order does not count.
    pub(super) fn compare_traits(&mut self, nodes: &ResolverAstLowering<'_>) {
        let Some(found) = &self.found else { return };
        let mut answers = FxHashMap::default();
        for owner in owners(nodes) {
            let found = owner.trait_map.items().map(|(node, traits)| (node.as_u32(), *traits));
            answers.extend(found.into_sorted_stable_ord_by_key(|(node, _)| node));
        }
        let of_rustc = |def: Def| {
            if found.world.is_foreign(def) {
                return Some(found.world.def_id(def));
            }
            let &(_, node) = found.numbers.there.get(&(Class::Def, def.number))?;
            self.defs.get(&(node / 2)).map(|def| def.to_def_id())
        };
        let meanings = &found.expanded.meanings;
        let lists = meanings.lists.iter().map(|list| {
            let all: Vec<_> = list.iter().map(|&def| of_rustc(def)).collect();
            // A planted mistake.
            let len = all.len() - usize::from(self.wrong == Some(Wrong::Traits) && !all.is_empty());
            all.into_iter().take(len).collect::<Option<Vec<DefId>>>().map(set)
        });
        let lists: Vec<Option<Vec<DefId>>> = lists.collect();
        let mut ours = meanings.traits.iter().map(|&(_, list)| &lists[list as usize]);
        let theirs = self.events.traits.iter().filter_map(|&(node, span)| Some((span, *answers.get(&node.as_u32())?)));
        let (mut same, mut others, mut different) = (0, 0, Vec::new());
        for (span, theirs) in theirs {
            let theirs = set(theirs.iter().map(|of| of.def_id));
            let ours = ours.next().and_then(Option::as_ref);
            if ours == Some(&theirs) {
                same += 1;
            } else if different.len() == 10 {
                others += 1;
            } else {
                let place = self.tcx.sess.source_map().span_to_diagnostic_string(span);
                different.push(format!("{ours:?}, and {theirs:?} in rustc at {place}"));
            }
        }
        let more = ours.count();
        with_seen(|seen| {
            seen.traits = same;
            different.into_iter().for_each(|what| seen.find("other traits alone", "", what));
            if others > 0 {
                seen.find("other traits alone", "", format!("{others} others in this crate"));
            }
            if more > 0 {
                seen.find("other traits alone", "", format!("{more} more than in rustc"));
            }
        });
    }
}
