//! Compares what Cortex says about types with rustc's answers: whether something happens when a value goes away, whether it
//! is copied, whether there can be one, and whether it can change behind a shared reference. Whoever builds a body asks this
//! (plan §26.3, spike K10).

use std::hint::black_box;
use std::time::Instant;

use frc_base::{Term, Terms};
use frc_cortex::facts::World;
use frc_cortex::infer::{Checks, Stop};
use frc_cortex::nature::Nature;
use frc_cortex::types::Def;
use rustc_data_structures::fx::FxIndexSet;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::ty::{self, Ty, TypeVisitableExt};

use crate::facts::{Aliases, Items};
use crate::tree::Converted;

/// Four questions for every type of a body, and nanoseconds for all of them.
#[derive(Default)]
pub struct Asked {
    pub questions: u64,
    /// Cortex, with empty caches. In the second round its facts about items are loaded.
    pub ours: [u64; 2],
    /// rustc's queries, which nobody has asked before.
    pub theirs: u64,
}

const QUESTIONS: [&str; 4] = ["needs drop", "is copied", "can exist", "is frozen"];

/// The types of a body.
struct Types<'a, 'tcx> {
    def: LocalDefId,
    converted: &'a Converted,
    /// What its closures hold.
    captures: Vec<(Def, Vec<Term>)>,
    all: Vec<(Ty<'tcx>, Term)>,
}

impl<'a, 'tcx> Types<'a, 'tcx> {
    fn of(items: &Items<'tcx, '_>, def: LocalDefId, converted: &'a Converted) -> Self {
        let tcx = items.tcx;
        let typeck = tcx.typeck(def);
        let mut all: FxIndexSet<Ty<'tcx>> = FxIndexSet::default();
        for &id in converted.exprs.iter().chain(&converted.pats) {
            let adjusted = typeck.adjustments().get(id).into_iter().flatten().map(|one| one.target);
            all.extend(
                typeck.node_type_opt(id).into_iter().chain(adjusted).map(|ty| tcx.erase_and_anonymize_regions(ty)),
            );
        }
        let term = |ty| items.ty(ty, Aliases::Rigid);
        let mut captures = Vec::new();
        for ty in all.iter().flat_map(|ty| ty.walk()).filter_map(|part| part.as_type()) {
            if let ty::Closure(closure, args) = ty.kind() {
                captures.push((items.def(closure), args.as_closure().upvar_tys().iter().map(term).collect()));
            }
        }
        let all = all.into_iter().filter(|ty| !ty.has_infer() && !ty.references_error());
        Types { def, converted, captures, all: all.map(|ty| (ty, term(ty))).collect() }
    }
}

/// Asks about all types of these bodies. `differ` gets the reason and an example for each answer that is missing or wrong.
/// If `is_wrong` is set, Cortex does not hear of the clauses of a body, which the comparison has to notice.
pub fn compare<'tcx, 's>(
    world: &World<Items<'tcx, 's>>,
    terms: &'s Terms,
    bodies: &[(LocalDefId, &Converted)],
    is_wrong: bool,
    mut differ: impl FnMut(String, String),
) -> Asked {
    let items = &world.loader;
    let tcx = items.tcx;
    let bodies: Vec<_> = bodies.iter().map(|&(def, converted)| Types::of(items, def, converted)).collect();
    let mut asked = Asked::default();
    for round in 0..2 {
        let mut nature = Nature::new(world, terms);
        for Types { def, converted, captures, all } in &bodies {
            let environment = if is_wrong { &[][..] } else { &converted.body.environment };
            nature.enter(environment, &converted.body.modules);
            if !is_wrong {
                nature.enter_last_resort(&converted.body.last_resort);
            }
            for (closure, types) in captures {
                nature.capture(*closure, types.clone());
            }
            let mut answers: Vec<[Checks<bool>; 4]> = Vec::with_capacity(all.len());
            let start = Instant::now();
            for &(_, ty) in all {
                answers.push([nature.needs_drop(ty), nature.is_copy(ty), nature.can_exist(ty), nature.is_frozen(ty)]);
            }
            asked.ours[round] += start.elapsed().as_nanos() as u64;
            let answers = black_box(answers);
            if round == 1 {
                continue;
            }
            let env = ty::TypingEnv::post_typeck_through_borrowck_for_mir_build(tcx, *def);
            let module = tcx.parent_module_from_def_id(*def);
            let mut expected = Vec::with_capacity(all.len());
            let start = Instant::now();
            for &(ty, _) in all {
                let is_copy = tcx.type_is_copy_modulo_regions(env, ty);
                let can_exist = ty.is_inhabited_from(tcx, module, env);
                expected.push([ty.needs_drop(tcx, env), is_copy, can_exist, ty.is_freeze(tcx, env)]);
            }
            asked.theirs += start.elapsed().as_nanos() as u64;
            asked.questions += (QUESTIONS.len() * all.len()) as u64;
            for ((ours, theirs), (ty, _)) in answers.into_iter().zip(expected).zip(all) {
                for ((question, ours), theirs) in QUESTIONS.into_iter().zip(ours).zip(theirs) {
                    let why = match ours {
                        Ok(ours) if ours == theirs => continue,
                        Ok(_) => "another answer",
                        Err(Stop::Unsupported(why) | Stop::Unknown(why) | Stop::Mismatch(why)) => why,
                    };
                    let example = format!("{ty} in {}: rustc says {theirs}", tcx.def_path_str(*def));
                    differ(format!("{question}: {why}"), example);
                }
            }
        }
    }
    asked
}
