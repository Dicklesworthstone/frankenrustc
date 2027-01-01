//! What Scalpel asks about other crates, answered from their metadata, and rustc's numbers in Scalpel's terms.
//!
//! A definition of this crate has twice the number of its node, and one of another crate an odd number. For a crate that
//! Scalpel expands by itself, see [`Numbers`].

use std::sync::Arc;
use std::time::{Duration, Instant};

use frc_scalpel::hygiene::{Context, Expansion, ExpansionData, Transparency as OurTransparency};
use frc_scalpel::names::{
    Child, Children, Contexts, Def, DefKind, ForeignModule, Home, Ident, ModuleId, Name, Origin, Space, Use, Uses,
    Words, World,
};
use rustc_ast::{self as ast, NodeId};
use rustc_attr_ir::{Attribute, find_attr};
use rustc_data_structures::fx::{FxHashMap, FxIndexSet};
use rustc_hir::def::{CtorKind, DefKind as TheirKind, MacroKinds, Namespace, NonMacroAttrKind, Res};
use rustc_hir::def_id::{CrateNum, DefId, LocalDefId};
use rustc_metadata::creader::{CStore, LoadedMacro};
use rustc_middle::middle::resolve::ModChild;
use rustc_middle::ty::{TyCtxt, Visibility};
use rustc_span::def_id::ModId;
use rustc_span::hygiene::{ExpnKind, LocalExpnId, MacroKind, Transparency};
use rustc_span::{ExpnId, Symbol, SyntaxContext};

use super::Wrong;
use super::replay::Step;
use crate::expand::edition;

/// Which numbers the definitions have.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Numbers {
    OfRustc,
    /// Scalpel numbers those of this crate, and the others start at [`OTHERS`].
    OfScalpel,
}

/// Scalpel gives no such number to a node.
const OTHERS: u32 = 1 << 31;

/// The rest of the world, and the names of everything.
pub struct Outside<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub words: Words,
    numbers: Numbers,
    known_names: FxHashMap<Symbol, Name>,
    contexts: FxHashMap<SyntaxContext, Context>,
    expansions: FxHashMap<ExpnId, Expansion>,
    crates: FxHashMap<Name, Option<Def>>,
    defs: FxIndexSet<DefId>,
    /// By the number of the macro.
    macros: FxHashMap<u32, Facts>,
    /// How the macros that the compiler itself expands can be called.
    pub builtins: FxHashMap<Name, Uses>,
    /// The nodes of the definitions of this crate. rustc gives them away only at the end.
    pub nodes: FxHashMap<LocalDefId, NodeId>,
    /// The modules of blocks with items.
    pub blocks: FxHashMap<NodeId, ModuleId>,
    pub wrong: Option<Wrong>,
    /// All that was said and answered.
    pub log: Vec<Step>,
    /// The modules of other crates that Scalpel looked into, and how many names each has.
    pub opened: Vec<(Def, usize)>,
    /// What it took to make their tables. That is no part of a replay, as a build needs each only once.
    pub table_time: Duration,
}

/// What a macro says of itself.
#[derive(Clone, Default)]
pub struct Facts {
    pub helpers: Vec<Name>,
    pub builtin: Option<Name>,
}

/// The kind of a definition as far as names care.
fn kind(kind: TheirKind) -> DefKind {
    match kind {
        TheirKind::Mod => DefKind::Module,
        TheirKind::Enum => DefKind::Enum,
        TheirKind::Trait => DefKind::Trait,
        TheirKind::TraitAlias => DefKind::TraitAlias,
        TheirKind::Struct => DefKind::Struct,
        TheirKind::Union => DefKind::Union,
        TheirKind::Variant => DefKind::Variant,
        TheirKind::TyAlias => DefKind::Alias,
        TheirKind::ForeignTy => DefKind::ForeignType,
        TheirKind::Const => DefKind::Constant,
        TheirKind::Static { .. } => DefKind::Static,
        TheirKind::Fn => DefKind::Function,
        TheirKind::Ctor(_, CtorKind::Const) => DefKind::UnitConstructor,
        TheirKind::Ctor(_, CtorKind::Fn) => DefKind::TupleConstructor,
        TheirKind::AssocTy => DefKind::MemberType,
        TheirKind::AssocConst => DefKind::MemberConstant,
        TheirKind::AssocFn => DefKind::MemberFunction,
        TheirKind::TyParam => DefKind::TypeParam,
        TheirKind::ConstParam => DefKind::ConstantParam,
        TheirKind::Macro(kinds) => DefKind::Macro(uses(kinds)),
        other => unreachable!("no name means {other:?}"),
    }
}

pub fn uses(kinds: MacroKinds) -> Uses {
    let all = [(MacroKinds::BANG, Uses::CALL), (MacroKinds::ATTR, Uses::ATTRIBUTE), (MacroKinds::DERIVE, Uses::DERIVE)];
    all.into_iter().filter(|&(kind, _)| kinds.contains(kind)).fold(Uses(0), |sum, (_, uses)| sum.and(uses))
}

/// A definition of this crate.
pub fn local(kind: DefKind, node: NodeId) -> Def {
    Def { kind, number: node.as_u32() * 2 }
}

pub fn node_of(def: Def) -> Option<NodeId> {
    def.number.is_multiple_of(2).then(|| NodeId::from_u32(def.number / 2))
}

impl<'tcx> Outside<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, wrong: Option<Wrong>, numbers: Numbers) -> Outside<'tcx> {
        let expansions = FxHashMap::from_iter([(ExpnId::root(), Expansion::ROOT)]);
        Outside {
            tcx,
            words: Words::default(),
            numbers,
            known_names: FxHashMap::default(),
            contexts: FxHashMap::default(),
            expansions,
            crates: FxHashMap::default(),
            defs: FxIndexSet::default(),
            macros: FxHashMap::default(),
            builtins: FxHashMap::default(),
            nodes: FxHashMap::default(),
            blocks: FxHashMap::default(),
            wrong,
            log: Vec::new(),
            opened: Vec::new(),
            table_time: Duration::ZERO,
        }
    }

    pub fn name(&mut self, symbol: Symbol) -> Name {
        let Outside { known_names, words, .. } = self;
        *known_names.entry(symbol).or_insert_with(|| words.add(symbol.as_str()))
    }

    pub fn ident(&mut self, ident: rustc_span::Ident, contexts: &mut Contexts) -> Ident {
        Ident { name: self.name(ident.name), context: self.context(ident.span.ctxt(), contexts) }
    }

    pub fn path(&mut self, path: &ast::Path, contexts: &mut Contexts) -> Vec<Ident> {
        path.segments.iter().map(|segment| self.ident(segment.ident, contexts)).collect()
    }

    pub fn context(&mut self, context: SyntaxContext, contexts: &mut Contexts) -> Context {
        if context.is_root() || self.wrong == Some(Wrong::Hygiene) {
            return Context::ROOT;
        }
        if let Some(&known) = self.contexts.get(&context) {
            return known;
        }
        let mut ours = Context::ROOT;
        for (expansion, how) in context.marks() {
            let expansion = self.expansion(expansion, contexts);
            let how = match how {
                Transparency::Transparent => OurTransparency::Transparent,
                Transparency::SemiOpaque => OurTransparency::SemiOpaque,
                Transparency::Opaque => OurTransparency::Opaque,
            };
            self.log.push(Step::AddContext(ours, expansion, how));
            ours = contexts.hygiene.add(ours, expansion, how);
        }
        self.contexts.insert(context, ours);
        ours
    }

    /// The expansion of a call of this crate, also before its macro is known.
    pub fn call(&mut self, id: LocalExpnId, contexts: &mut Contexts) -> Expansion {
        *self.expansions.entry(id.to_expn_id()).or_insert_with(|| {
            self.log.push(Step::AddOpen);
            contexts.add_open()
        })
    }

    /// The calls of this crate.
    pub fn local_expansions(&self) -> impl Iterator<Item = (LocalExpnId, Expansion)> {
        self.expansions.iter().filter_map(|(id, &expansion)| Some((id.as_local()?, expansion)))
    }

    /// Says that this is the same call.
    pub fn know(&mut self, id: ExpnId, expansion: Expansion) {
        self.expansions.insert(id, expansion);
    }

    /// An expansion that is done. Those of other crates come with the names that they wrote.
    fn expansion(&mut self, id: ExpnId, contexts: &mut Contexts) -> Expansion {
        if let Some(&known) = self.expansions.get(&id) {
            return known;
        }
        let made_by = id.expn_data().macro_def_id;
        let home = match made_by {
            Some(def) if !def.is_local() => Home::Macro(self.def(def)),
            _ => Home::Module(ModuleId::ROOT),
        };
        let (data, origin) = self.data(id, home, contexts);
        self.log.push(Step::AddExpansion(data, origin));
        let ours = contexts.add_expansion(data, origin);
        self.expansions.insert(id, ours);
        ours
    }

    fn data(&mut self, id: ExpnId, home: Home, contexts: &mut Contexts) -> (ExpansionData, Origin) {
        let data = id.expn_data();
        let how = match data.kind {
            ExpnKind::Macro(MacroKind::Bang, _) => Some(Use::Call),
            ExpnKind::Macro(MacroKind::Attr, _) => Some(Use::Attribute),
            ExpnKind::Macro(MacroKind::Derive, _) => Some(Use::Derive),
            _ => None,
        };
        let parent = self.expansion(data.parent, contexts);
        let origin = Origin { parent, how, home, is_local_inside: data.local_inner_macros };
        let call = self.context(data.call_site.ctxt(), contexts);
        (ExpansionData { call, edition: edition(data.edition) }, origin)
    }

    /// Says what a call of this crate calls, after rustc has said it.
    pub fn set_call(&mut self, id: LocalExpnId, home: Home, contexts: &mut Contexts) {
        let expansion = self.call(id, contexts);
        let (data, origin) = self.data(id.to_expn_id(), home, contexts);
        self.log.push(Step::SetExpansion(expansion, data, origin));
        contexts.set(expansion, data, origin);
    }

    /// A macro of this crate that the compiler itself expands.
    pub fn add_macro(&mut self, def: Def, facts: Facts) {
        self.macros.insert(def.number, facts);
    }

    pub fn def(&mut self, def: DefId) -> Def {
        let kind = kind(match def.as_local() {
            Some(_) => self.tcx.def_kind(def),
            None => CStore::from_tcx(self.tcx).def_kind_untracked(def),
        });
        Def { kind, number: self.number(def) }
    }

    pub fn number(&mut self, def: DefId) -> u32 {
        match def.as_local() {
            Some(def) => self.nodes[&def].as_u32() * 2,
            None => {
                let at = self.defs.insert_full(def).0 as u32;
                if self.numbers == Numbers::OfRustc { at * 2 + 1 } else { OTHERS + at }
            }
        }
    }

    pub fn is_foreign(&self, def: Def) -> bool {
        if self.numbers == Numbers::OfRustc { def.number % 2 == 1 } else { def.number >= OTHERS }
    }

    /// The same definition in rustc. Only those of other crates have one from the start.
    pub fn def_id(&self, def: Def) -> DefId {
        let at = if self.numbers == Numbers::OfRustc { def.number / 2 } else { def.number - OTHERS };
        *self.defs.get_index(at as usize).expect("Scalpel only knows such definitions from here")
    }

    fn crate_root(&mut self, krate: CrateNum) -> Def {
        self.def(krate.as_def_id())
    }

    /// `None` for what is an error already.
    pub fn res<Id>(&mut self, res: Res<Id>) -> Option<Def> {
        Some(match res {
            Res::Def(their_kind, def) => Def { kind: kind(their_kind), number: self.number(def) },
            Res::PrimTy(primitive) => Def { kind: DefKind::Primitive, number: self.name(primitive.name()).0 },
            Res::ToolMod => Def { kind: DefKind::Tool, number: 0 },
            Res::OpenMod(name) => Def { kind: DefKind::OpenCrate, number: self.name(name).0 },
            Res::NonMacroAttr(NonMacroAttrKind::Builtin(name)) => {
                Def { kind: DefKind::Builtin, number: self.name(name).0 }
            }
            Res::NonMacroAttr(NonMacroAttrKind::Tool) => Def { kind: DefKind::OfTool, number: 0 },
            Res::NonMacroAttr(NonMacroAttrKind::DeriveHelper) => Def { kind: DefKind::Helper, number: 0 },
            Res::NonMacroAttr(NonMacroAttrKind::DeriveHelperCompat) => Def { kind: DefKind::EarlyHelper, number: 0 },
            _ => return None,
        })
    }

    /// The module that can see something, or `None` if everybody can.
    pub fn seen_in(&mut self, vis: Visibility<ModId>) -> Option<Def> {
        match vis {
            Visibility::Public => None,
            Visibility::Restricted(module) => Some(self.def(module.to_def_id())),
        }
    }

    fn child(&mut self, child: &ModChild, rival: Option<&ModChild>, contexts: &mut Contexts) -> Option<Child> {
        let def = self.res(child.res)?;
        let seen_in = self.seen_in(child.vis);
        let name = self.ident(child.ident, contexts);
        let rival = rival.and_then(|rival| Some((self.res(rival.res)?, self.seen_in(rival.vis))));
        Some(Child { name, space: space(child.res.ns()?), def, seen_in, rival })
    }

    pub fn facts(&mut self, of_macro: Def) -> Facts {
        if let Some(known) = self.macros.get(&of_macro.number) {
            return known.clone();
        }
        if !self.is_foreign(of_macro) {
            return Facts::default();
        }
        let loaded = CStore::from_tcx(self.tcx).load_macro_untracked(self.tcx, self.def_id(of_macro));
        let facts = match loaded {
            LoadedMacro::MacroDef { ident, attrs, .. } => self.facts_of(ident.name, &attrs),
            LoadedMacro::ProcMacro(extension) => Facts {
                helpers: extension.helper_attrs.iter().map(|&name| self.name(name)).collect(),
                builtin: extension.builtin_name.map(|name| self.name(name)),
            },
        };
        self.macros.insert(of_macro.number, facts.clone());
        facts
    }

    /// What the compiler calls a derive that `core`, this crate, declares. This works before rustc says which definition has
    /// which node, because such a macro has the name of the derive.
    pub fn builtin_of_crate(&mut self, of_macro: DefId) -> Option<Name> {
        let name = self.tcx.opt_item_name(of_macro)?;
        let name = self.name(name);
        self.macros.iter().any(|(&def, facts)| def.is_multiple_of(2) && facts.builtin == Some(name)).then_some(name)
    }

    pub fn facts_of(&mut self, name: Symbol, attributes: &[Attribute]) -> Facts {
        let found = find_attr!(attributes, RustcBuiltinMacro { builtin_name, helper_attrs } => {
            (builtin_name.unwrap_or(name), helper_attrs.clone())
        });
        let Some((builtin, helpers)) = found else { return Facts::default() };
        Facts { helpers: helpers.iter().map(|&name| self.name(name)).collect(), builtin: Some(self.name(builtin)) }
    }
}

pub fn space(space: Namespace) -> Space {
    match space {
        Namespace::TypeNS => Space::Types,
        Namespace::ValueNS => Space::Values,
        Namespace::MacroNS => Space::Macros,
    }
}

/// Every answer is written down for [`super::replay`].
impl World for Outside<'_> {
    fn crate_named(&mut self, name: Name) -> Option<Def> {
        let found = self.read_crate(name);
        self.log.push(Step::Crate(found));
        found
    }

    fn joined(&mut self, outer: Name, inner: Name) -> Name {
        let joined = format!("{}::{}", self.words.text(outer), self.words.text(inner));
        let joined = self.words.add(&joined);
        self.log.push(Step::Joined(joined));
        joined
    }

    fn module(&mut self, module: Def, contexts: &mut Contexts) -> ForeignModule {
        let module = self.read_module(module, contexts);
        self.log.push(Step::Module(module));
        module
    }

    fn children(&mut self, module: Def, contexts: &mut Contexts) -> Arc<Children> {
        let children = self.read_children(module, contexts);
        self.opened.push((module, children.len()));
        let start = Instant::now();
        let children = Arc::new(Children::new(children, &contexts.hygiene));
        self.table_time += start.elapsed();
        self.log.push(Step::Children(children.clone()));
        children
    }

    fn home_of(&mut self, of_macro: Def) -> Def {
        let home = self.read_home(of_macro);
        self.log.push(Step::Home(home));
        home
    }

    fn helpers(&mut self, of_macro: Def) -> Vec<Name> {
        let helpers = self.facts(of_macro).helpers;
        self.log.push(Step::Helpers(helpers.clone()));
        helpers
    }

    fn builtin(&mut self, of_macro: Def) -> Option<Name> {
        let builtin = self.facts(of_macro).builtin;
        self.log.push(Step::Builtin(builtin));
        builtin
    }

    fn constant_inputs(&mut self, function: Def) -> Vec<u32> {
        let inputs = match self.is_foreign(function) {
            false => None,
            true => find_attr!(self.tcx, self.def_id(function), RustcLegacyConstGenerics { fn_indexes, .. } => {
                fn_indexes.iter().map(|&(at, _)| at as u32).collect()
            }),
        };
        let inputs: Vec<u32> = inputs.unwrap_or_default();
        self.log.push(Step::ConstantInputs(inputs.clone()));
        inputs
    }

    fn lifetimes(&mut self, of: Def) -> u32 {
        super::lifetimes::count(self, of)
    }
}

impl Outside<'_> {
    fn read_crate(&mut self, name: Name) -> Option<Def> {
        if let Some(&known) = self.crates.get(&name) {
            return known;
        }
        let symbol = Symbol::intern(self.words.text(name));
        let found = CStore::from_tcx_mut(self.tcx).maybe_process_path_extern(self.tcx, symbol);
        let found = found.map(|krate| self.crate_root(krate));
        self.crates.insert(name, found);
        found
    }

    fn read_module(&mut self, module: Def, contexts: &mut Contexts) -> ForeignModule {
        let def = self.def_id(module);
        let store = CStore::from_tcx(self.tcx);
        let mut parent = self.tcx.opt_parent(def);
        while let Some(outer) = parent
            && !store.def_kind_untracked(outer).is_module_like()
        {
            parent = self.tcx.opt_parent(outer);
        }
        let made_by = store.expn_that_defined_untracked(self.tcx, def);
        let written = store.def_span_untracked(self.tcx, def).ctxt();
        drop(store);
        ForeignModule {
            parent: parent.map(|parent| self.def(parent)),
            seen_in: self.seen_in(self.tcx.visibility(def)),
            expansion: self.expansion(made_by, contexts),
            context: self.context(written, contexts),
        }
    }

    fn read_children(&mut self, module: Def, contexts: &mut Contexts) -> Vec<Child> {
        let def = self.def_id(module);
        let children = self.tcx.module_children(def);
        let ambiguous: Vec<_> = CStore::from_tcx(self.tcx).ambig_module_children_untracked(self.tcx, def).collect();
        let all = children.iter().map(|child| (child, None));
        let all = all.chain(ambiguous.iter().map(|child| (&child.main, Some(&child.second))));
        all.filter_map(|(child, rival)| self.child(child, rival, contexts)).collect()
    }

    fn read_home(&mut self, of_macro: Def) -> Def {
        let store = CStore::from_tcx(self.tcx);
        let mut home = self.def_id(of_macro);
        while !store.def_kind_untracked(home).is_module_like() {
            home = self.tcx.parent(home);
        }
        drop(store);
        self.def(home)
    }
}
