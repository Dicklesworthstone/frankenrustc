//! What rustc spends on the items of a crate, without their bodies. This is the first half of spike K10 (plan §26.3).

use std::fmt::Write;

use rustc_data_structures::fx::FxHashSet;
use rustc_hir::OpaqueTyOrigin;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt};

use crate::clock::{self, Class, Spent};
use crate::outline;

/// The kinds of items that have rules of their own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sort {
    Function,
    Method,
    /// Of an `impl` of a trait.
    Member,
    Adt,
    Trait,
    TraitItem,
    Impl,
    TraitImpl,
    Opaque,
    Value,
    Other,
}

impl Sort {
    const ALL: [Sort; 11] = [
        Sort::Function,
        Sort::Method,
        Sort::Member,
        Sort::Adt,
        Sort::Trait,
        Sort::TraitItem,
        Sort::Impl,
        Sort::TraitImpl,
        Sort::Opaque,
        Sort::Value,
        Sort::Other,
    ];

    fn of(tcx: TyCtxt<'_>, item: LocalDefId) -> Sort {
        let of_container = |inherent| match tcx.associated_item(item).container {
            ty::AssocContainer::InherentImpl => inherent,
            ty::AssocContainer::TraitImpl(_) => Sort::Member,
            ty::AssocContainer::Trait => Sort::TraitItem,
        };
        match tcx.def_kind(item) {
            DefKind::Fn => Sort::Function,
            DefKind::AssocFn => of_container(Sort::Method),
            DefKind::AssocTy | DefKind::AssocConst => of_container(Sort::Value),
            DefKind::Struct | DefKind::Enum | DefKind::Union => Sort::Adt,
            DefKind::Trait | DefKind::TraitAlias => Sort::Trait,
            DefKind::Impl { of_trait: false } => Sort::Impl,
            DefKind::Impl { of_trait: true } => Sort::TraitImpl,
            DefKind::OpaqueTy => Sort::Opaque,
            DefKind::Const | DefKind::Static { .. } => Sort::Value,
            _ => Sort::Other,
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Row {
    items: u64,
    /// Empty caches, then everything that the check asks for in rustc's caches.
    times: [Spent; 2],
}

fn add(to: &mut Spent, what: Spent) {
    for (to, what) in to.iter_mut().zip(what) {
        *to += what;
    }
}

/// The text of a file with tabs between columns: the name, the number of items and the CPU time by [`clock::Class`] in
/// nanoseconds, with empty and with full caches. The lines are for signatures, for each kind of item, and for the search for
/// overlapping `impl`s.
pub fn text(tcx: TyCtxt<'_>, crate_name: &str) -> String {
    if std::env::var_os("FRC_IGOR_ITEMS_FIRST").is_some() {
        clock::calibrate();
        let mut out = String::new();
        outline::collect(tcx, None).write(&mut out);
        return out;
    }
    let items = tcx.hir_crate_items(());
    // Cortex does not have hidden types yet, so whatever declares one is left out on both sides.
    let hidden = items.opaques().map(|of| match tcx.local_opaque_ty_origin(of) {
        OpaqueTyOrigin::FnReturn { parent, .. }
        | OpaqueTyOrigin::AsyncFn { parent, .. }
        | OpaqueTyOrigin::TyAlias { parent, .. } => parent,
    });
    let hidden: FxHashSet<_> = hidden.collect();
    let all: Vec<_> = items
        .definitions()
        .filter(|&item| {
            let is_other = matches!(
                tcx.def_kind(item),
                DefKind::Mod | DefKind::Use | DefKind::ExternCrate | DefKind::Macro(..) | DefKind::GlobalAsm
            );
            !is_other && !hidden.contains(&item) && tcx.def_kind(item) != DefKind::OpaqueTy
        })
        .collect();

    clock::calibrate();
    let mut rejected = FxHashSet::default();
    let ((signatures, rows, coherence), _, share) = clock::with_share(|| spend(tcx, &all, &mut rejected));

    let mut out = format!("crate\t{crate_name}");
    for class in Class::ALL {
        let _ = write!(out, "\t{class:?}");
    }
    out.push('\n');
    let mut line = |name: &str, row: &Row| {
        let _ = write!(out, "{name}\t{}", row.items);
        for &time in row.times.iter().flatten() {
            let _ = write!(out, "\t{}", (time as f64 * share) as u64);
        }
        out.push('\n');
    };
    line("Signatures", &Row { items: all.len() as u64, times: [signatures, Spent::default()] });
    for (n, row) in rows.iter().enumerate() {
        line(&format!("{:?}", Sort::ALL[n]), row);
    }
    line("Overlap", &coherence);
    outline::collect(tcx, Some(&rejected)).write(&mut out);
    out
}

/// Has rustc work out all signatures, then look for overlaps, then check each item twice. The items with errors are
/// `rejected`. Not every error is in the result of a check, so this also looks at which item was checked when it came.
fn spend(
    tcx: TyCtxt<'_>,
    all: &[LocalDefId],
    rejected: &mut FxHashSet<LocalDefId>,
) -> (Spent, [Row; Sort::ALL.len()], Row) {
    let (_, signatures) = clock::measure(|| {
        for &item in all {
            tcx.ensure_ok().generics_of(item);
            tcx.ensure_ok().clauses_of(item);
            tcx.ensure_ok().param_env(item);
            match tcx.def_kind(item) {
                DefKind::Fn | DefKind::AssocFn => tcx.ensure_ok().fn_sig(item),
                DefKind::Struct | DefKind::Enum | DefKind::Union => {
                    for field in tcx.adt_def(item).all_fields() {
                        tcx.ensure_ok().type_of(field.did);
                    }
                    tcx.ensure_ok().variances_of(item);
                }
                DefKind::Impl { of_trait } => {
                    tcx.ensure_ok().type_of(item);
                    tcx.ensure_ok().associated_items(item);
                    if of_trait {
                        tcx.ensure_ok().impl_trait_header(item);
                    }
                }
                DefKind::Trait => tcx.ensure_ok().associated_items(item),
                DefKind::Const | DefKind::Static { .. } | DefKind::AssocConst => tcx.ensure_ok().type_of(item),
                DefKind::AssocTy => {
                    let of = tcx.associated_item(item);
                    if of.container == ty::AssocContainer::Trait {
                        tcx.ensure_ok().item_bounds(item);
                    } else {
                        tcx.ensure_ok().type_of(item);
                    }
                }
                _ => {}
            }
        }
    });

    let errors = || tcx.dcx().err_count();
    if errors() > 0 {
        rejected.extend(all.iter().filter(|&&item| has_error(tcx, item)));
    }

    let mut rows = [Row::default(); Sort::ALL.len()];
    let mut coherence = Row::default();
    let traits = tcx.all_local_trait_impls(());
    let drops = tcx.lang_items().drop_trait().and_then(|of| traits.get(&of)).map_or(&[][..], |all| all);
    // rustc looks at a `Drop` when it checks its type, and says there what is wrong with it.
    let is_drop = |item: LocalDefId| {
        let adt = tcx.type_of(item).skip_binder().ty_adt_def();
        adt.is_some_and(|adt| tcx.adt_destructor(adt.did()).is_some())
    };
    let overlap = || {
        for &of in traits.keys() {
            let _ = tcx.ensure_result().coherent_trait(of);
        }
        drops.iter().for_each(|&item| _ = is_drop(item));
        let result = tcx.ensure_result().crate_inherent_impls_validity_check(());
        result.and(tcx.ensure_result().crate_inherent_impls_overlap_check(()))
    };
    coherence.items = traits.len() as u64;
    let (inherent, time) = clock::measure(overlap);
    add(&mut coherence.times[0], time);
    rejected.extend(drops.iter().filter(|&&item| !is_drop(item)));
    if inherent.is_err() {
        // It does not say which ones.
        rejected.extend(all.iter().filter(|&&item| matches!(tcx.def_kind(item), DefKind::Impl { of_trait: false })));
    }
    for &item in all {
        let row = &mut rows[Sort::of(tcx, item) as usize];
        row.items += 1;
        let before = errors();
        let (result, time) = clock::measure(|| tcx.ensure_result().check_well_formed(item));
        if result.is_err() || errors() != before {
            rejected.insert(item);
        }
        add(&mut row.times[0], time);
        add(&mut row.times[1], clock::measure(|| clock::check_again(tcx, item)).1);
    }
    // The errors in these came while their `impl` was checked.
    rejected.extend(all.iter().filter(|&&item| {
        let is_in_impl = |of: ty::AssocItem| matches!(of.container, ty::AssocContainer::TraitImpl(_));
        tcx.opt_associated_item(item.to_def_id()).is_some_and(is_in_impl)
            && tcx.ensure_result().compare_impl_item(item).is_err()
    }));
    (signatures, rows, coherence)
}

/// Whether rustc has put an error in the place of something in a signature.
fn has_error(tcx: TyCtxt<'_>, item: LocalDefId) -> bool {
    let has_error = |of: DefId| tcx.type_of(of).skip_binder().references_error();
    let is_wrong = match tcx.def_kind(item) {
        DefKind::Fn | DefKind::AssocFn => tcx.fn_sig(item).skip_binder().references_error(),
        DefKind::Struct | DefKind::Enum | DefKind::Union => {
            tcx.adt_def(item).all_fields().any(|field| has_error(field.did))
        }
        DefKind::Impl { of_trait } => {
            has_error(item.to_def_id())
                || of_trait && tcx.impl_trait_header(item).trait_ref.skip_binder().references_error()
        }
        DefKind::Const | DefKind::Static { .. } | DefKind::AssocConst | DefKind::TyAlias => has_error(item.to_def_id()),
        DefKind::AssocTy => tcx.associated_item(item).defaultness(tcx).has_value() && has_error(item.to_def_id()),
        _ => false,
    };
    is_wrong || tcx.clauses_of(item).clauses.iter().any(|(clause, _)| clause.references_error())
}
