//! What the solver asks about items: Cortex's own [`Outline`] answers for this crate, and whoever knows other crates
//! answers for those.

use std::cell::RefCell;
use std::collections::HashMap;

use frc_base::{Interner, Term};

use crate::collect::{Abroad, Fact, Outline};
use crate::facts::{
    Adt, Bounds, Clause, DynRules, DynShape, Fast, Field, Generics, Impl, Impls, Loader, Lookup, Member, Signature,
    Skips, Trait, TypeHead, Variant,
};
use crate::infer::Checks;
use crate::types::{Def, Kind, Name, Types};
use crate::written::{AdtSort, Item, ItemKind, MemberKind, Place, Written};

/// For the checks of items. Names of fields and of members are only for bodies, and are not here.
///
/// What was not collected is also asked abroad, so that an item without an outline here does not spoil others.
pub struct Home<'a, 's, A> {
    pub(crate) outline: &'a Outline<A>,
    pub(crate) written: &'a Written,
    /// The implementations in this crate, by their trait.
    impls: HashMap<Def, Vec<Def>, Fast>,
    pub(crate) types: RefCell<Types<'s>>,
}

impl<'a, 's, A: Abroad + Loader> Home<'a, 's, A> {
    pub fn new(written: &'a Written, outline: &'a Outline<A>, terms: Interner<'s>) -> Self {
        let mut impls: HashMap<_, Vec<_>, _> = HashMap::default();
        for item in &written.items {
            if let ItemKind::Impl { of_trait: Some((of, _)), .. } = item.kind {
                impls.entry(of).or_default().push(item.def);
            }
        }
        Home { outline, written, impls, types: RefCell::new(Types::new(terms)) }
    }

    fn local(&self, item: Def) -> Option<&'a Item> {
        match self.written.find(item)? {
            Place::Item(id) => Some(self.written.item(id)),
            Place::Param(..) => None,
        }
    }

    /// The type that decides whether a type with this last field is `Sized`, unless it always is.
    fn sized_if(&self, adt: Def, last: Term) -> Option<Term> {
        let types = self.types.borrow();
        let says_so = |fact: &Fact| match *fact {
            Fact::Trait(of) => types.def(of.term) == self.outline.sizes.sized && types.arg(of.term, 0) == last,
            _ => false,
        };
        let clauses = self.outline.clauses(adt);
        let is_always = is_sized_by_kind(types.kind(last)) || clauses.is_some_and(|all| all.list.iter().any(says_so));
        (!is_always).then_some(last)
    }
}

/// Whether every type of this kind has a size that is known.
pub(crate) fn is_sized_by_kind(kind: Kind) -> bool {
    use Kind::*;
    matches!(kind, Bool | Char | Never | Int | Uint | Float | FnDef | Ref | Ptr | Array | FnPtr | Closure | Coroutine)
}

/// A fact for the solver, which knows nothing about lifetimes and takes the types of constants from elsewhere.
pub(crate) fn clause(fact: &Fact) -> Option<Clause> {
    match *fact {
        Fact::Trait(of) => Some(Clause::Trait(of.term)),
        Fact::Projection(of, to) => Some(Clause::Projection(of.term, to.term)),
        Fact::Outlives(..) | Fact::Longer(..) | Fact::WellFormed(_) | Fact::ConstType(..) => None,
    }
}

impl<A: Abroad + Loader> Loader for Home<'_, '_, A> {
    fn generics(&self, item: Def) -> Generics {
        self.outline.generics(item).cloned().unwrap_or_else(|| self.outline.abroad.generics(item))
    }

    fn clauses(&self, item: Def) -> Vec<Clause> {
        let (Some(of), Some(own)) = (self.local(item), self.outline.clauses(item)) else {
            return self.outline.abroad.clauses(item);
        };
        let mut all = of.parent.map_or_else(Vec::new, |parent| self.clauses(self.written.item(parent).def));
        all.extend(own.list.iter().filter_map(clause));
        all
    }

    fn signature(&self, function: Def) -> Signature {
        let Some(known) = self.outline.function(function) else { return self.outline.abroad.signature(function) };
        let pointer = known.pointer.term;
        let types = self.types.borrow();
        let mut inputs = types.args(pointer);
        let output = inputs.pop().expect("a signature has an output");
        let has_size = |&&ty: &&Term| is_sized_by_kind(types.kind(ty));
        let unsized_parts = inputs.iter().chain([&output]).filter(|ty| !has_size(ty)).copied().collect();
        let is_variadic = types.data(pointer) & 2 != 0;
        Signature { inputs, output, pointer, is_variadic, unsized_parts, needs_features: false, is_intrinsic: false }
    }

    fn type_of(&self, item: Def) -> Term {
        self.outline.whole(item).map_or_else(|| self.outline.abroad.type_of(item), |whole| whole.term)
    }

    fn adt(&self, adt: Def) -> Adt {
        let (Some(&Item { kind: ItemKind::Adt { sort, discriminant, .. }, .. }), Some(fields)) =
            (self.local(adt), self.outline.fields(adt))
        else {
            return self.outline.abroad.adt(adt);
        };
        let last = fields.list.last().filter(|_| sort == AdtSort::Struct);
        let fields = fields.list.iter().map(|part| Field { name: Name(0), ty: part.term, visible_in: None });
        Adt {
            variants: vec![Variant { fields: fields.collect(), may_grow: false }],
            is_enum: sort == AdtSort::Enum,
            is_union: sort == AdtSort::Union,
            may_grow: false,
            is_box: false,
            is_phantom: false,
            // As for `has_rules` below, whoever wants that needs a feature that is left to rustc.
            is_fundamental: false,
            sized_if: last.and_then(|last| self.sized_if(adt, last.term)),
            discriminant,
            is_number: false,
            inside: None,
        }
    }

    fn a_trait(&self, of: Def) -> Trait {
        if self.local(of).is_none() {
            return self.outline.abroad.a_trait(of);
        }
        let facts = self.outline.any_supers(of);
        Trait {
            members: HashMap::default(),
            supers: facts.clauses.list.iter().filter_map(clause).collect(),
            known: None,
            is_auto: facts.is_auto,
            is_alias: false,
            is_marker: false,
            is_fundamental: false,
            has_rules: false,
            is_builtin: false,
            skips: Skips::default(),
        }
    }

    fn implementation(&self, of: Def) -> Impl {
        let (Some(&Item { kind: ItemKind::Impl { of_trait, members, is_negative, .. }, .. }), Some(header), Some(ty)) =
            (self.local(of), self.outline.header(of), self.outline.whole(of))
        else {
            return self.outline.abroad.implementation(of);
        };
        let mut types = HashMap::default();
        if let Some((of_trait, _)) = of_trait {
            let facts = self.outline.any_supers(of_trait);
            for member in self.written.members[members].iter().filter(|one| one.kind == MemberKind::Type) {
                if let (Some(declared), Some(ty)) = (facts.named(member.name), self.outline.whole(member.def)) {
                    types.insert(declared, ty.term);
                }
            }
        }
        Impl { trait_ref: header.as_ref().map(|of| of.term), self_type: ty.term, is_negative, types }
    }

    fn impls(&self, of: Def) -> Impls {
        let mut impls = Loader::impls(&self.outline.abroad, of);
        for &one in self.impls.get(&of).into_iter().flatten() {
            // Without a header it is as good as not there.
            if let (Some(ty), Some(Some(_))) = (self.outline.whole(one), self.outline.header(one)) {
                impls.add(self.types.borrow().head(ty.term), one);
            }
        }
        impls
    }

    fn inherent(&self, head: TypeHead) -> HashMap<Name, Vec<Member>, Fast> {
        self.outline.abroad.inherent(head)
    }

    fn in_scope(&self, lookup: Lookup) -> Vec<Member> {
        self.outline.abroad.in_scope(lookup)
    }

    fn bounds(&self, item: Def) -> Bounds {
        let (Some(bounds), Some(generics)) = (self.outline.bounds(item), self.outline.generics(item)) else {
            return self.outline.abroad.bounds(item);
        };
        let mut types = self.types.borrow_mut();
        let args = types.identity(&generics.params);
        // They are asked for only where the type itself is known to be rigid.
        let (itself, rigid) = (types.make(Kind::Alias, item.0, &args), types.make(Kind::Rigid, item.0, &args));
        let mut all = Vec::new();
        for clause in bounds.list.iter().filter_map(clause) {
            let clause = each(clause, |term| types.exchange(term, itself, rigid));
            add_with_supers(&mut all, clause, &mut types, |of| {
                self.outline.any_supers(of).clauses.list.iter().filter_map(self::clause)
            });
        }
        Bounds::new(&types, item, all)
    }

    fn shape(&self, dynamic: u32) -> DynShape {
        self.outline.abroad.shape(dynamic)
    }

    fn const_types(&self, item: Def) -> Vec<Term> {
        let of = |fact: &Fact| if let Fact::ConstType(_, ty) = *fact { Some(ty) } else { None };
        match self.outline.clauses(item) {
            Some(own) => own.list.iter().filter_map(of).collect(),
            None => self.outline.abroad.const_types(item),
        }
    }

    fn dyn_rules(&self, of: Def) -> Checks<DynRules> {
        self.rules_for_dyn(of)
    }

    fn is_local(&self, item: Def) -> bool {
        self.written.find(item).is_some()
    }
}

/// Adds a clause and what it implies because of supertraits, each only once.
pub(crate) fn add_with_supers<I: Iterator<Item = Clause>>(
    all: &mut Vec<Clause>,
    clause: Clause,
    types: &mut Types<'_>,
    supers: impl FnOnce(Def) -> I,
) {
    let mut add = |clause| {
        if !all.contains(&clause) {
            all.push(clause);
        }
    };
    add(clause);
    if let Clause::Trait(of) = clause {
        let args = types.args(of);
        for more in supers(types.def(of)) {
            add(each(more, |term| types.instantiate(term, &args)));
        }
    }
}

/// The clause with other terms.
pub(crate) fn each(clause: Clause, mut change: impl FnMut(Term) -> Term) -> Clause {
    match clause {
        Clause::Trait(of) => Clause::Trait(change(of)),
        Clause::Projection(of, to) => Clause::Projection(change(of), change(to)),
    }
}
