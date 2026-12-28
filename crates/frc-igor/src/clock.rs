//! Where the time of rustc's queries goes. Each moment counts for the innermost query that has a [`Class`], so a check that
//! asks for a signature does not pay for it. A query without a class counts for whoever asked.

use std::cell::Cell;
use std::sync::OnceLock;
use std::time::Instant;

use rustc_hir::def_id::LocalDefId;
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;

/// What rustc works on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    /// Everything that no other class covers.
    Rest,
    /// From written types to types, generics and clauses.
    Signatures,
    /// Whether an item is well formed.
    Items,
    /// The items of an `impl` against those of the trait.
    Members,
    /// Which `impl`s there are, and whether two of them overlap.
    Coherence,
    /// Types, borrows and MIR of bodies, and the values of constants.
    Bodies,
    /// Facts about other crates.
    Metadata,
}

impl Class {
    pub const ALL: [Class; 7] = [
        Class::Rest,
        Class::Signatures,
        Class::Items,
        Class::Members,
        Class::Coherence,
        Class::Bodies,
        Class::Metadata,
    ];
}

/// Nanoseconds by class.
pub type Spent = [u64; Class::ALL.len()];

thread_local! {
    static NOW: Cell<Option<(Class, Instant)>> = const { Cell::new(None) };
    static SPENT: Cell<Spent> = const { Cell::new([0; Class::ALL.len()]) };
}

fn change(to: Option<Class>) -> Option<Class> {
    let time = Instant::now();
    let before = NOW.replace(to.map(|class| (class, time)));
    if let Some((class, since)) = before {
        let mut spent = SPENT.get();
        spent[class as usize] += (time - since).as_nanos() as u64;
        SPENT.set(spent);
    }
    before.map(|(class, _)| class)
}

/// Runs something that counts for a class, except for the parts that have a class themselves.
fn during<T>(class: Class, act: impl FnOnce() -> T) -> T {
    let before = change(Some(class));
    let result = act();
    change(before);
    result
}

/// What an action costs, by class. Queries that nobody measures are not timed.
pub fn measure<T>(act: impl FnOnce() -> T) -> (T, Spent) {
    let before = SPENT.get();
    let result = during(Class::Rest, act);
    let after = SPENT.get();
    (result, std::array::from_fn(|n| after[n] - before[n]))
}

static ORIGINAL: OnceLock<Providers> = OnceLock::new();

/// Checks an item once more, now that rustc has the answers to everything that this asks for.
pub fn check_again(tcx: TyCtxt<'_>, item: LocalDefId) {
    let original = &ORIGINAL.get().expect("the clock is installed").queries;
    let _ = during(Class::Items, || (original.check_well_formed)(tcx, item));
    if tcx.trait_impl_of_assoc(item.to_def_id()).is_some() {
        let _ = during(Class::Members, || (original.compare_impl_item)(tcx, item));
    }
}

macro_rules! clocked {
    ($providers:ident: $($field:ident $class:ident { $($query:ident)* })*) => {$($(
        $providers.$field.$query = |tcx, key| {
            let original = ORIGINAL.get().expect("set together with this function").$field.$query;
            if NOW.get().is_none() { original(tcx, key) } else { during(Class::$class, || original(tcx, key)) }
        };
    )*)*};
}

/// Puts a clock around the queries that the classes consist of.
pub fn install(providers: &mut Providers) {
    ORIGINAL.get_or_init(|| *providers);
    clocked! { providers:
        queries Signatures {
            generics_of type_of fn_sig explicit_clauses_of clauses_of explicit_super_clauses_of
            explicit_implied_clauses_of type_param_clauses explicit_item_bounds explicit_item_self_bounds item_bounds
            item_self_bounds inferred_outlives_of inferred_outlives_crate variances_of crate_variances param_env
            assumed_wf_types impl_trait_header adt_def trait_def associated_item associated_items
            associated_item_def_ids const_param_default adt_sizedness_constraint resolve_bound_vars
        }
        queries Items { check_well_formed }
        queries Members { compare_impl_item }
        queries Coherence {
            coherent_trait crate_inherent_impls crate_inherent_impls_validity_check crate_inherent_impls_overlap_check
            specialization_graph_of trait_impls_of inherent_impls
        }
        queries Bodies {
            typeck_root mir_borrowck mir_built mir_promoted thir_body check_match mir_for_ctfe
            eval_to_allocation_raw eval_to_const_value_raw eval_static_initializer
        }
        extern_queries Metadata {
            generics_of type_of fn_sig explicit_clauses_of explicit_super_clauses_of explicit_implied_clauses_of
            explicit_item_bounds explicit_item_self_bounds inferred_outlives_of variances_of impl_trait_header adt_def
            trait_def associated_item associated_item_def_ids const_param_default inherent_impls implementations_of_trait
            crate_incoherent_impls def_kind def_span visibility defaultness adt_destructor lookup_stability
            codegen_fn_attrs optimized_mir promoted_mir mir_for_ctfe
        }
    }
}
