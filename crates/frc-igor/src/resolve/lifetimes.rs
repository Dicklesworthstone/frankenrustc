//! What lifetimes stand for, in rustc and in Scalpel (`CTX.04`).
//!
//! [`Bodies`](super::bodies::Bodies) notes each place where a lifetime is or where one may be left out. rustc's answers are
//! known at its end, and Scalpel has one for each of them in the same order.

use frc_scalpel::names::{Def, Fault, Lifetime, What};
use rustc_ast::NodeId;
use rustc_data_structures::fx::FxHashMap;
use rustc_middle::middle::resolve::{LifetimeRes, ResolverAstLowering};
use rustc_span::Span;

use super::own::Pairs;
use super::{Resolve, owners, with_seen};

/// Where a lifetime is, for rustc.
#[derive(Clone, Copy)]
pub enum Site {
    /// A written one, or a parameter.
    One(NodeId),
    /// A reference without one.
    Reference(NodeId),
    /// A name in a path, which can leave out any number of them.
    Segment(NodeId),
}

/// What Scalpel found when it expanded the crate by itself.
#[derive(Default)]
pub struct Found {
    /// With what is written there.
    pub lifetimes: Vec<(String, Lifetime)>,
    pub faults: Vec<Fault>,
}

impl Resolve<'_> {
    /// Every lifetime must stand for the same in both.
    pub(super) fn compare_lifetimes(&mut self, nodes: &ResolverAstLowering<'_>) {
        let Some(Found { lifetimes, faults }) = self.lifetimes.take() else { return };
        let mut answers: FxHashMap<u32, LifetimeRes> = FxHashMap::default();
        for owner in owners(nodes) {
            let found = owner.lifetimes_res_map.items().map(|(node, found)| (node.as_u32(), *found));
            answers.extend(found.into_sorted_stable_ord_by_key(|(node, _)| node));
        }
        let mut theirs: Vec<(Span, Option<LifetimeRes>)> = Vec::with_capacity(lifetimes.len());
        for &(site, span) in &self.events.lifetimes {
            let (node, may_lack) = match site {
                Site::One(node) => {
                    theirs.push((span, answers.get(&node.as_u32()).copied()));
                    continue;
                }
                Site::Reference(node) => (node, false),
                Site::Segment(node) => (node, true),
            };
            match answers.get(&node.as_u32()) {
                Some(&LifetimeRes::ElidedAnchor { start, end }) => {
                    let all = start.as_u32()..end.as_u32();
                    theirs.extend(all.map(|node| (span, answers.get(&node).copied())));
                }
                None if may_lack => {}
                other => theirs.push((span, other.copied())),
            }
        }
        // A parameter that is written, and one that is not, by its number in both.
        let mut pairs: Pairs<(bool, u32)> = Pairs::new([]);
        let mut same = 0;
        let mut is_same = |ours: Lifetime, theirs: LifetimeRes| match (ours, theirs) {
            (Lifetime::Static, LifetimeRes::Static)
            | (Lifetime::Inferred, LifetimeRes::Infer)
            | (Lifetime::Error, LifetimeRes::Error(_)) => true,
            (Lifetime::Param(ours), LifetimeRes::Param { param, .. }) => {
                pairs.are((true, ours), (true, param.local_def_index.as_u32()))
            }
            (Lifetime::Hidden(ours), LifetimeRes::Fresh { def_id, .. }) => {
                pairs.are((false, ours), (false, def_id.local_def_index.as_u32()))
            }
            _ => false,
        };
        let (mut ours, mut others) = (lifetimes.iter(), theirs.iter());
        let difference = loop {
            // After the first difference, nothing says what belongs together.
            match (ours.next(), others.next()) {
                (None, None) => break None,
                (Some(&(_, ours)), Some(&(_, Some(theirs)))) if is_same(ours, theirs) => same += 1,
                different => break Some(different),
            }
        };
        if let Some((ours, theirs)) = difference {
            let place = theirs.map(|&(span, _)| self.tcx.sess.source_map().span_to_diagnostic_string(span));
            let what = format!("after {same}: {ours:?}, and {:?} in rustc at {place:?}", theirs.map(|theirs| theirs.1));
            with_seen(|seen| seen.find("another lifetime alone", "", what));
        } else {
            self.keep(&pairs);
        }
        let mut wrong: Vec<u16> = faults
            .iter()
            .map(|fault| match fault.what {
                What::Error(number) => number,
                _ => 0,
            })
            .collect();
        wrong.sort_unstable();
        wrong.dedup();
        with_seen(|seen| {
            seen.lifetimes = same;
            if !wrong.is_empty() {
                seen.shown.push(format!("lifetime faults\t\t{wrong:?}"));
            }
        });
    }
}

/// How many lifetimes a type or trait of another crate has, and for a type in a trait, how many that trait has.
pub fn count(world: &super::Outside<'_>, of: Def) -> u32 {
    if !world.is_foreign(of) || world.wrong == Some(super::Wrong::Lifetimes) {
        return 0;
    }
    let def = world.def_id(of);
    let is_inside = of.kind == frc_scalpel::names::DefKind::MemberType;
    let def = if is_inside { world.tcx.parent(def) } else { def };
    world.tcx.generics_of(def).own_counts().lifetimes as u32
}
