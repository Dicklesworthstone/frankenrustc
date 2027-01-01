//! What names mean, in rustc and in Scalpel (`IGR.02/1`, `SCL.04`, `SCL.07`).
//!
//! While rustc expands the crate, `frc_scalpel::names` hears what each piece of it declares, and answers the same questions
//! as rustc's resolver at the same moments: which macro a call means, or that this cannot be known yet. In the end both
//! must have the same meaning for every import, and the same names in every module, with the imports that lead there. Then
//! every path in a signature or body is compared, see [`bodies`].

mod again;
mod alone;
mod bodies;
mod functions;
mod kept;
mod lifetimes;
mod outside;
mod own;
mod replay;
mod show;
mod traits;
mod walk;

use std::collections::BTreeMap;
use std::collections::hash_map::Entry;
use std::ops::Range;
use std::sync::{Mutex, PoisonError};
use std::time::Duration;

use frc_scalpel::hygiene::Expansion;
use frc_scalpel::names::{
    Answer, Def, DefKind, Home, Ident, Link, Lint, Meaning, ModuleId, Name, Named, Names, Space, Use, Vis,
};
use rustc_ast::attr::contains_name;
use rustc_ast::{self as ast, NodeId};
use rustc_data_structures::fx::FxHashMap;
use rustc_expand::base::SyntaxExtensionKind;
use rustc_expand::expand::{AstFragment, Invocation, InvocationKind, SupportsMacroExpansion};
use rustc_hir::PrimTy;
use rustc_hir::def::MacroKinds;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::middle::resolve::{
    ModChild, PerOwnerResolverData, Reexport, ResolverAstLowering, ResolverGlobalCtxt,
};
use rustc_middle::ty::TyCtxt;
use rustc_span::hygiene::LocalExpnId;
use rustc_span::{Symbol, sym};

use self::alone::{Asked, Theirs};
use self::bodies::{Events, Meanings};
use self::functions::Functions;
pub use self::kept::{Kept, kept};
use self::outside::{Numbers, Outside, local, node_of};
use self::own::Own;
use self::replay::{Replayed, Setup, Told};
use self::walk::Walk;
use crate::driver::{Found, Observer, Part};
use crate::expand::edition;

/// Something wrong that Scalpel is told, which the comparison has to notice (`FRC_IGOR_WRONG_NAMES`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Wrong {
    /// Every item is `pub`.
    Vis,
    /// Every module is `#[macro_use]`.
    Rules,
    /// Nobody but people writes names.
    Hygiene,
    /// Imports are resolved only at the end.
    Imports,
    /// Every import has the number of another one.
    Chain,
    /// No name alone in a pattern can be that of a constant.
    Constants,
    /// Nothing is set that `cfg` can ask for.
    Cfg,
    /// No type of another crate has lifetimes.
    Lifetimes,
    /// The last trait in scope is missing.
    Traits,
    /// Derives write `self` for `&self`.
    Derives,
}

impl Wrong {
    fn wanted() -> Option<Wrong> {
        Some(match std::env::var("FRC_IGOR_WRONG_NAMES").ok()?.as_str() {
            "vis" => Wrong::Vis,
            "rules" => Wrong::Rules,
            "hygiene" => Wrong::Hygiene,
            "imports" => Wrong::Imports,
            "chain" => Wrong::Chain,
            "constants" => Wrong::Constants,
            "cfg" => Wrong::Cfg,
            "lifetimes" => Wrong::Lifetimes,
            "traits" => Wrong::Traits,
            "derives" => Wrong::Derives,
            other => panic!("FRC_IGOR_WRONG_NAMES={other} is unknown"),
        })
    }
}

/// What was compared so far.
static SEEN: Mutex<Option<Seen>> = Mutex::new(None);

#[derive(Default)]
struct Seen {
    /// Questions for a macro with the same answer, and how many of these answers were "not yet".
    calls: u64,
    open: u64,
    /// Calls that Scalpel does not know.
    left: u64,
    derives: u64,
    accessible: u64,
    imports: u64,
    modules: u64,
    names: u64,
    /// Names that two globs disagree about.
    rivals: u64,
    /// Lints of both, and those that only rustc has.
    lints: u64,
    later: u64,
    /// Paths in signatures and bodies that mean a variable, all others, and those that Scalpel is not asked about.
    locals: u64,
    paths: u64,
    left_paths: u64,
    /// `break` and `continue` with a label.
    jumps: u64,
    /// What Scalpel found in the files of the crate by itself: steps and calls as in rustc, and files. Or that it leaves
    /// the crate to rustc.
    own_steps: usize,
    own_calls: u64,
    files: usize,
    left_files: u64,
    /// What that took with all files, and for the walk alone.
    own_time: [Duration; 2],
    /// What Scalpel expanded by itself: pieces and steps as in rustc. Or that it leaves the crate to rustc.
    alone_pieces: usize,
    alone_steps: usize,
    /// Names in signatures and bodies that mean the same there.
    alone_names: usize,
    /// Literals there: all that say the same, those of them that a macro made, and those that Scalpel does not know.
    literals: [usize; 3],
    /// Derives of the compiler that wrote the same text.
    derived: usize,
    /// Lifetimes that stand for the same there.
    lifetimes: usize,
    /// Method calls and paths there with the same traits in scope.
    traits: usize,
    left_alone: u64,
    /// What the expansion took, and the walk through signatures and bodies.
    alone_time: [Duration; 2],
    /// The same without rustc and without comparing, see [`again`].
    again: again::Measured,
    /// Modules of other crates that Scalpel looked into, and the names in them.
    opened: [usize; 2],
    /// What the tables of these modules took.
    table_time: Duration,
    /// Whether the end was reached.
    is_done: bool,
    errors: usize,
    /// What rustc took for each [`Part`]. That includes reading about other crates.
    theirs: [Duration; 3],
    /// What Scalpel took in the first and the fastest [`replay`], also for looking everything up again at the end, and for
    /// the signatures and bodies. There it has all about other crates at hand.
    first: [Duration; 5],
    fastest: [Duration; 5],
    findings: Vec<String>,
    shown: Vec<String>,
    /// Findings that did not fit.
    more: u64,
}

const MOST_FINDINGS: usize = 400;

impl Seen {
    fn find(&mut self, class: &str, name: &str, what: String) {
        if self.findings.len() < MOST_FINDINGS {
            self.findings.push(format!("{class}\t{name}\t{}", what.replace('\n', "\\n")));
        } else {
            self.more += 1;
        }
    }
}

/// How often Scalpel is measured (`FRC_IGOR_TRIES`).
fn tries() -> usize {
    std::env::var("FRC_IGOR_TRIES").map_or(3, |tries| tries.parse().expect("FRC_IGOR_TRIES is a number of tries"))
}

fn with_seen<T>(part: impl FnOnce(&mut Seen) -> T) -> T {
    part(SEEN.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert_default())
}

/// What the file says about the crate: numbers on the first line, then a line for each finding.
pub fn text(crate_name: &str) -> String {
    with_seen(|seen| {
        let mut text = format!(
            "{crate_name}\tdone {}\tcalls {}\topen {}\tleft {}\tderives {}\taccessible {}\timports {}\tmodules {}\tnames {}\t\
             rivals {}\tlints {}\tlater {}\tpaths {}\tlocals {}\tleft paths {}\tjumps {}\terrors {}\tmore {}\t\
             opened {}\topened names {}\ttable ns {}",
            u8::from(seen.is_done),
            seen.calls,
            seen.open,
            seen.left,
            seen.derives,
            seen.accessible,
            seen.imports,
            seen.modules,
            seen.names,
            seen.rivals,
            seen.lints,
            seen.later,
            seen.paths,
            seen.locals,
            seen.left_paths,
            seen.jumps,
            seen.errors,
            seen.more,
            seen.opened[0],
            seen.opened[1],
            seen.table_time.as_nanos(),
        );
        for (at, part) in ["walk", "import", "call", "last", "body"].iter().enumerate() {
            if let Some(theirs) = seen.theirs.get(at) {
                text += &format!("\t{part} ns {}", theirs.as_nanos());
            }
            let [first, fastest] = [seen.first, seen.fastest].map(|times| times[at].as_nanos());
            text += &format!("\tour first {part} ns {first}\tour {part} ns {fastest}");
        }
        text += &format!(
            "\town steps {}\town calls {}\tfiles {}\tleft files {}\tfiles ns {}\town walk ns {}\t\
             alone pieces {}\talone steps {}\talone names {}\tliterals {}\tmade literals {}\tunknown literals {}\t\
             derived {}\tlifetimes {}\ttraits {}\tleft alone {}\talone ns {}\talone body ns {}\t\
             tries {}\trounds {}\tforced {}\tagain ns {}\tagain body ns {}",
            seen.own_steps,
            seen.own_calls,
            seen.files,
            seen.left_files,
            seen.own_time[0].as_nanos(),
            seen.own_time[1].as_nanos(),
            seen.alone_pieces,
            seen.alone_steps,
            seen.alone_names,
            seen.literals[0],
            seen.literals[1],
            seen.literals[2],
            seen.derived,
            seen.lifetimes,
            seen.traits,
            seen.left_alone,
            seen.alone_time[0].as_nanos(),
            seen.alone_time[1].as_nanos(),
            seen.again.effort.tries,
            seen.again.effort.rounds,
            seen.again.effort.forced,
            seen.again.alone[0].as_nanos(),
            seen.again.alone[1].as_nanos(),
        );
        for (team, spent) in &seen.again.together {
            let [read, expanded, walked] = spent.map(|spent| spent.as_nanos());
            text += &format!("\tagain by {team} {read}+{expanded}+{walked}");
        }
        text += "\n";
        for line in seen.findings.iter().chain(&seen.shown) {
            text += &format!("{line}\n");
        }
        text
    })
}

/// A macro of this crate, as both found it. Only at the end it is known whether these are the same.
struct Later {
    name: String,
    ours: Def,
    theirs: DefId,
}

pub struct Resolve<'tcx> {
    tcx: TyCtxt<'tcx>,
    names: Told<'tcx>,
    wrong: Option<Wrong>,
    /// The derives of the calls that are not done.
    derives: FxHashMap<LocalExpnId, Vec<Vec<Ident>>>,
    later: Vec<Later>,
    /// The calls, if they are to be shown.
    shown: Option<Vec<(String, Answer)>>,
    /// The definitions of the crate by their nodes, which are only known at the end.
    defs: BTreeMap<u32, LocalDefId>,
    /// What is compared at the end.
    imports: Vec<(u32, [Option<Def>; 3])>,
    modules: Vec<(Def, Vec<Named>)>,
    events: Events,
    meanings: Meanings,
    /// Where rustc says that the jumps lead.
    jumps: BTreeMap<u32, u32>,
    /// What Scalpel found in the files, if it is the same as in rustc.
    own: Option<Own>,
    /// What rustc's walk said about each expansion, as a part of the log, and the module where it stands.
    pieces: FxHashMap<Expansion, (ModuleId, Range<usize>)>,
    /// What the compiler put behind the crate.
    harness: Option<(ModuleId, Range<usize>)>,
    /// How many faults and lints there were before the bodies.
    complaints: [usize; 2],
    asked: FxHashMap<Expansion, Asked>,
    functions: Functions<'tcx>,
    /// The world for Scalpel alone.
    alone: Option<(Outside<'tcx>, Setup)>,
    /// What Scalpel found out about lifetimes, if all else is the same.
    lifetimes: Option<lifetimes::Found>,
    /// Scalpel's tree, under the same condition.
    found: Option<kept::Found<'tcx>>,
}

/// What the names of a crate depend on.
fn setup(world: &mut Outside<'_>, attributes: &[ast::Attribute]) -> Setup {
    let tcx = world.tcx;
    let mut crates = Vec::new();
    for (name, entry) in tcx.sess.opts.externs.iter() {
        let name = Symbol::intern(name);
        if entry.add_prelude && name.can_be_raw() {
            crates.push(name);
        }
    }
    let bases = crates.iter().filter_map(|name| Some(Symbol::intern(name.as_str().split_once("::")?.0)));
    let open: Vec<_> = bases.filter(|base| base.can_be_raw() && !crates.contains(base)).collect();
    if !contains_name(attributes, sym::no_core) {
        crates.push(sym::core);
        if !contains_name(attributes, sym::no_std) {
            crates.push(sym::std);
        }
    }
    let mut all = |list: &[Symbol]| list.iter().map(|&name| world.name(name)).collect::<Vec<_>>();
    let (crates, open_crates) = (all(&crates), all(&open));
    let builtins = all(rustc_feature::BUILTIN_ATTRIBUTES);
    let primitives = all(&PrimTy::ALL.map(PrimTy::name));
    let tools: Vec<Symbol> = tcx.registered_attr_tools(()).keys().map(|tool| tool.name).collect();
    let context = frc_scalpel::hygiene::Context::ROOT;
    let tools: Vec<_> = all(&tools).into_iter().map(|name| Ident { name, context }).collect();
    Setup {
        edition: edition(tcx.sess.edition()),
        root: local(DefKind::Module, ast::CRATE_NODE_ID),
        no_prelude: contains_name(attributes, sym::no_implicit_prelude),
        crates,
        open_crates,
        attributes: builtins,
        tools,
        primitives,
        imports_members: tcx.features().import_trait_associated_functions(),
    }
}

impl<'tcx> Resolve<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, attributes: &[ast::Attribute]) -> Resolve<'tcx> {
        let wrong = Wrong::wanted();
        let new = |numbers| {
            let mut world = Outside::new(tcx, wrong, numbers);
            let setup = setup(&mut world, attributes);
            (world, setup)
        };
        let (world, setup) = new(Numbers::OfRustc);
        Resolve {
            tcx,
            names: Told::new(world, setup),
            wrong,
            derives: FxHashMap::default(),
            later: Vec::new(),
            shown: std::env::var_os("FRC_IGOR_SHOW_NAMES").map(|_| Vec::new()),
            defs: BTreeMap::new(),
            imports: Vec::new(),
            modules: Vec::new(),
            events: Events::default(),
            meanings: Meanings::default(),
            jumps: BTreeMap::new(),
            own: None,
            pieces: FxHashMap::default(),
            harness: None,
            complaints: [0; 2],
            asked: FxHashMap::default(),
            functions: Functions::new(tcx),
            alone: Some(new(Numbers::OfScalpel)),
            lifetimes: None,
            found: None,
        }
    }

    fn show(&self, path: &ast::Path) -> String {
        let place = self.tcx.sess.source_map().span_to_diagnostic_string(path.span);
        format!("{} at {place}", rustc_ast_pretty::pprust::path_to_string(path))
    }

    /// The home of what a call writes, if both agree on the macro.
    fn compare_call(&mut self, path: &ast::Path, ours: Answer, theirs: Option<Option<DefId>>) -> Home {
        let theirs = match theirs {
            None if ours == Answer::NotYet => {
                with_seen(|seen| (seen.calls, seen.open) = (seen.calls + 1, seen.open + 1));
                return Home::Module(ModuleId::ROOT);
            }
            None => {
                let what = format!("{} is {ours:?}, and rustc has to wait", self.show(path));
                with_seen(|seen| seen.find("Scalpel knows a macro too early", &self.name_of(path), what));
                return Home::Module(ModuleId::ROOT);
            }
            Some(theirs) => theirs,
        };
        let is_same = match (ours, theirs) {
            (Answer::Found(ours @ Def { kind: DefKind::Macro(_), .. }), Some(theirs)) => match theirs.as_local() {
                Some(_) => {
                    self.later.push(Later { name: self.show(path), ours, theirs });
                    node_of(ours).is_some()
                }
                None => self.names.world.def(theirs) == ours,
            },
            (Answer::Found(ours), None) => !matches!(ours.kind, DefKind::Macro(_)),
            (Answer::Nothing, None) => true,
            _ => false,
        };
        if is_same {
            with_seen(|seen| seen.calls += 1);
        } else {
            // The nice way to write a path asks for the resolver.
            let theirs = theirs.map_or("no macro".to_owned(), |def| self.tcx.def_path_debug_str(def));
            let what = format!("{} is {ours:?}, and for rustc {theirs}", self.show(path));
            with_seen(|seen| seen.find("another macro", &self.name_of(path), what));
        }
        match (ours, theirs) {
            (_, Some(theirs)) if !theirs.is_local() => Home::Macro(self.names.world.def(theirs)),
            (Answer::Found(ours @ Def { kind: DefKind::Macro(_), .. }), Some(_)) if node_of(ours).is_some() => {
                Home::Macro(ours)
            }
            _ => Home::Module(ModuleId::ROOT),
        }
    }

    /// Lets Scalpel read the crate by itself. `first` is the first step that rustc's tree gave.
    fn compare_files(&mut self, first: usize) {
        let has_cfg = self.wrong != Some(Wrong::Cfg);
        let Names { world, contexts, .. } = &mut *self.names;
        let Outside { tcx, words, builtins, log, .. } = world;
        let builtins = builtins.iter().map(|(&name, &uses)| (name, uses)).collect();
        let mut own = match own::walk(*tcx, builtins, words, has_cfg) {
            Ok(own) => own,
            Err(why) => {
                with_seen(|seen| {
                    seen.left_files += 1;
                    seen.shown.push(format!("files left to rustc\t\t{}", why.replace('\n', "\\n")));
                });
                return;
            }
        };
        let steps = own.compare(&log[first..], words, &contexts.hygiene);
        with_seen(|seen| {
            seen.files = own.files.list.len();
            seen.own_time = own.spent;
            match steps {
                Ok(steps) => seen.own_steps = steps,
                Err(what) => seen.find("another step", "", what),
            }
        });
        self.own = Some(own);
    }

    /// Lets Scalpel expand the whole crate by itself.
    fn expand_alone(&mut self) {
        let Some((mut world, setup)) = self.alone.take() else { return };
        let builtins = world.builtins.iter().map(|(&name, &uses)| (name, uses)).collect();
        let has_cfg = self.wrong != Some(Wrong::Cfg);
        let outcome = own::rules(self.tcx, builtins, &mut world.words, has_cfg).map(|(root, rules)| {
            let theirs = Theirs {
                names: &self.names,
                pieces: &self.pieces,
                harness: self.harness.as_ref(),
                faults: self.names.faults.split_at(self.complaints[0]).into(),
                lints: self.names.lints.split_at(self.complaints[1]).into(),
                calls: &self.asked,
                made: &self.functions.made.lock().unwrap_or_else(PoisonError::into_inner),
                modules: &self.modules,
                imports: &self.imports,
                meanings: &self.meanings,
                events: &self.events,
            };
            alone::expand(&root, world, &setup, &rules, &theirs)
        });
        let (mut outcome, found) =
            outcome.unwrap_or_else(|why| (alone::Outcome { left: Some(why), ..Default::default() }, None));
        self.found = found;
        self.lifetimes = outcome.lifetimes.take();
        with_seen(|seen| {
            (seen.alone_pieces, seen.alone_steps) = (outcome.pieces, outcome.steps);
            seen.alone_names = outcome.names;
            seen.literals = outcome.literals;
            seen.derived = outcome.derived;
            seen.alone_time = outcome.spent;
            seen.again = outcome.again;
            if let Some(why) = outcome.left {
                seen.left_alone += 1;
                seen.shown.push(format!("left to rustc alone\t\t{}", why.replace('\n', "\\n")));
            }
            outcome.findings.into_iter().for_each(|(class, what)| seen.find(class, "", what));
        });
    }

    fn compare_own_call(
        &mut self,
        expansion: Expansion,
        call: &Invocation,
        path: &[Ident],
        how: Use,
        derives: &[Vec<Ident>],
    ) {
        let own = self.own.as_ref();
        let same = own.and_then(|own| own.compare_call(self.tcx, expansion, call, path, how, derives));
        with_seen(|seen| match same {
            None => {}
            Some(Ok(())) => seen.own_calls += 1,
            Some(Err(what)) => seen.find("another call in the files", "", what),
        });
    }

    fn name_of(&self, path: &ast::Path) -> String {
        path.segments.last().map_or(String::new(), |last| last.ident.to_string())
    }
}

impl Observer for Resolve<'_> {
    fn spent(&mut self, part: Part, time: Duration) {
        with_seen(|seen| seen.theirs[part as usize] += time);
    }

    fn resolved(&mut self, call: &Invocation, root: LocalExpnId, force: bool, found: Found) -> Found {
        let id = call.expansion_data.id;
        let (path, how, derives) = match &call.kind {
            InvocationKind::Attr { attr, derives, .. } => {
                let is_inner = attr.style == ast::AttrStyle::Inner;
                let how = match call.fragment_kind.supports_macro_expansion() {
                    SupportsMacroExpansion::Yes { supports_inner_attrs } if supports_inner_attrs || !is_inner => {
                        Use::Attribute
                    }
                    _ => Use::Mark,
                };
                (&attr.get_normal_item().path, how, derives.as_slice())
            }
            InvocationKind::Bang { mac, .. } => (&mac.path, Use::Call, &[][..]),
            InvocationKind::Derive { path, .. } => (path, Use::Derive, &[][..]),
            InvocationKind::GlobDelegation { .. } => {
                with_seen(|seen| seen.left += 1);
                if found.is_ok() {
                    self.names.set_call(id, Home::Module(ModuleId::ROOT));
                }
                return found;
            }
        };
        let (own, eager) = (self.names.expansion(id), self.names.expansion(root));
        let names = self.names.path(path);
        let derives: Vec<_> = derives.iter().map(|derive| self.names.path(derive)).collect();
        self.compare_own_call(own, call, &names, how, &derives);
        self.asked.insert(own, Asked { path: names.clone(), how, derives: derives.clone() });
        self.names.part(Part::Calls);
        let ours = self.names.resolve_macro(own, eager, &names, how, &derives, force);
        self.show_call(path, ours);
        let home = self.compare_call(path, ours, found.is_ok().then(|| id.expn_data().macro_def_id));
        if found.is_ok() {
            self.names.set_call(id, home);
        }
        Ok(self.functions.stand_in(found?, id.expn_data().macro_def_id))
    }

    fn collected(&mut self, expansion: LocalExpnId, fragment: &AstFragment) {
        let expansion = self.names.expansion(expansion);
        let first = self.names.world.log.len();
        self.names.part(Part::Walk);
        let (place, in_attribute) = (self.names.start(expansion), self.names.is_in_attribute(expansion));
        let mut walk = Walk { names: &mut self.names, place, in_attribute };
        fragment.visit_with(&mut walk);
        let end = walk.place;
        self.names.end(expansion, end);
        let piece = (place.module, first..self.names.world.log.len());
        match self.pieces.entry(expansion) {
            Entry::Vacant(entry) => _ = entry.insert(piece),
            // The harness of a macro crate or of a test build comes after the crate, and also belongs to nobody.
            Entry::Occupied(_) => self.harness = Some(piece),
        }
        if matches!(fragment, AstFragment::Crate(_)) && expansion == Expansion::ROOT {
            self.compare_files(first);
        }
    }

    fn imported(&mut self) {
        if self.wrong != Some(Wrong::Imports) {
            self.names.part(Part::Imports);
            self.names.resolve_imports();
        }
    }

    fn derived(&mut self, call: LocalExpnId, force: bool, paths: Option<Vec<ast::Path>>, is_known: bool) {
        if let Some(paths) = paths {
            let paths = paths.iter().map(|path| self.names.path(path)).collect();
            self.derives.insert(call, paths);
        }
        let own = self.names.expansion(call);
        let paths = &self.derives[&call];
        self.names.part(Part::Calls);
        let ours = self.names.resolve_derives(own, paths, force);
        with_seen(|seen| {
            if ours.is_some() == is_known {
                seen.derives += 1;
            } else {
                seen.find("derives known at another time", "derive", format!("{is_known} in rustc: {paths:?}"));
            }
        });
        if is_known {
            self.derives.remove(&call);
        }
    }

    fn accessible(&mut self, call: LocalExpnId, path: &ast::Path, in_macros: bool, found: Option<bool>) {
        let own = self.names.expansion(call);
        let names = self.names.path(path);
        let spaces = if in_macros { &[Space::Macros][..] } else { &Space::ALL };
        self.names.part(Part::Calls);
        let ours = self.names.is_there(own, &names, spaces);
        let what = format!("{} is {ours:?}, and {found:?} in rustc", self.show(path));
        with_seen(|seen| {
            if ours == found {
                seen.accessible += 1;
            } else {
                seen.find("another answer to `cfg_accessible`", &self.name_of(path), what);
            }
        });
    }

    fn registered(&mut self, symbol: Symbol, extension: &SyntaxExtensionKind) {
        let kinds = match extension {
            SyntaxExtensionKind::MacroRules(rules) => rules.kinds(),
            SyntaxExtensionKind::Attr(_) | SyntaxExtensionKind::AstAttr(_) | SyntaxExtensionKind::NonMacroAttr => {
                MacroKinds::ATTR
            }
            SyntaxExtensionKind::Derive(_) | SyntaxExtensionKind::AstDerive(_) => MacroKinds::DERIVE,
            SyntaxExtensionKind::Bang(_) | SyntaxExtensionKind::AstBang(_) | SyntaxExtensionKind::GlobDelegation(_) => {
                MacroKinds::BANG
            }
        };
        let name = self.names.world.name(symbol);
        self.names.world.builtins.insert(name, outside::uses(kinds));
        if let Some((world, _)) = &mut self.alone {
            let name = world.name(symbol);
            world.builtins.insert(name, outside::uses(kinds));
        }
    }

    fn added(&mut self, expansion: LocalExpnId, module: Option<NodeId>) {
        let home = match module {
            None => ModuleId::EMPTY,
            Some(node) => self
                .names
                .known_module(local(DefKind::Module, node))
                .expect("the compiler adds things only to modules of the crate"),
        };
        self.names.set_call(expansion, Home::Module(home));
    }

    fn finish(&mut self, krate: &ast::Crate) {
        if self.wrong == Some(Wrong::Imports) {
            self.names.resolve_imports();
        }
        self.names.finish();
        self.complaints = [self.names.faults.len(), self.names.lints.len()];
        (self.events, self.meanings) = self.names.bodies(krate);
        self.imports = self.names.imports().collect();
        self.modules = self.names.modules();
        self.expand_alone();
        self.replay();
        // rustc may end before the comparison because of the same thing.
        let words = &self.names.world.words;
        let (opened, table_time) = (&self.names.world.opened, self.names.world.table_time);
        with_seen(|seen| {
            seen.opened = [opened.len(), opened.iter().map(|(_, names)| names).sum()];
            seen.table_time = table_time;
            for fault in &self.names.faults {
                seen.find("fault", words.text(fault.name), format!("{:?}", fault.what));
            }
        });
    }

    fn compare(&mut self, all: &ResolverGlobalCtxt, nodes: &ResolverAstLowering<'_>) {
        for owner in owners(nodes) {
            let inner = owner.node_id_to_def_id.items().map(|(&node, &def)| (node.as_u32(), def));
            let inner = inner.into_sorted_stable_ord_by_key(|(node, _)| node);
            self.defs.extend(inner);
            self.defs.insert(owner.id.as_u32(), owner.def_id);
        }
        self.names.world.nodes = self.defs.iter().map(|(&node, &def)| (def, NodeId::from_u32(node))).collect();
        for Later { name, ours, theirs } in std::mem::take(&mut self.later) {
            if self.names.world.nodes.get(&theirs.expect_local()).copied() != node_of(ours) {
                let what = format!("{name} is {ours:?}, and for rustc {}", self.tcx.def_path_debug_str(theirs));
                with_seen(|seen| seen.find("another macro of the crate", "", what));
            }
        }
        if self.shown.is_some() {
            let calls = self.show_calls();
            let imports = self.imports.iter().map(|&(number, found)| self.show_import(number, found));
            let modules = self
                .modules
                .iter()
                .flat_map(|(module, names)| names.iter().map(|named| self.show_name(*module, &self.line_of(named))));
            let opened = self.names.world.opened.iter().map(|&(module, names)| self.show_opened(module, names));
            let bodies = self.show_meanings(&self.meanings);
            let shown = calls.into_iter().chain(imports).chain(modules).chain(opened).chain(bodies).collect();
            with_seen(|seen| seen.shown.extend::<Vec<_>>(shown));
        }
        self.compare_imports(nodes);
        self.compare_modules(all);
        self.compare_bodies(nodes);
        self.compare_traits(nodes);
        self.compare_lifetimes(nodes);
        self.compare_faults(nodes);
        with_seen(|seen| {
            seen.is_done = true;
            seen.errors = self.tcx.dcx().err_count();
        });
    }
}

impl Resolve<'_> {
    /// Measures Scalpel alone. The same things must come out each time.
    fn replay(&self) {
        for at in 0..tries() {
            let Replayed { spent, modules, imports, meanings, faults } = self.names.replay(&self.events, at == 0);
            let is_same = modules.is_none_or(|modules| modules == self.modules)
                && imports == self.imports
                && meanings == self.meanings
                && faults == self.names.faults;
            with_seen(|seen| {
                if !is_same {
                    seen.find("another result in a replay", "", String::new());
                }
                if seen.first == [Duration::ZERO; 5] {
                    seen.first = spent;
                    seen.fastest = spent;
                } else if spent.iter().sum::<Duration>() < seen.fastest.iter().sum() {
                    seen.fastest = spent;
                }
            });
        }
    }

    fn compare_imports(&mut self, nodes: &ResolverAstLowering<'_>) {
        let mut theirs: BTreeMap<u32, _> = BTreeMap::new();
        for owner in owners(nodes) {
            let found = owner.import_res.items().map(|(node, found)| (node.as_u32(), *found));
            theirs.extend(found.into_sorted_stable_ord_by_key(|(node, _)| node));
        }
        for (number, ours) in std::mem::take(&mut self.imports) {
            let found = theirs.remove(&number);
            let spaces = found.map(|found| [found.type_ns, found.value_ns, found.macro_ns]);
            let spaces = spaces.unwrap_or_default().map(|res| res.and_then(|res| self.names.world.res(res)));
            let ours = ours.map(|def| def.filter(|def| def.kind != DefKind::Error));
            let place = self.place_of(number);
            with_seen(|seen| {
                if spaces == ours {
                    seen.imports += 1;
                } else {
                    seen.find("another import", &place, format!("{ours:?}, and {spaces:?} in rustc"));
                }
            });
        }
        for number in theirs.into_keys() {
            let place = self.place_of(number);
            with_seen(|seen| seen.find("an import that Scalpel does not see", &place, String::new()));
        }
    }

    /// Where a node of the crate stands.
    fn place_of(&self, node: u32) -> String {
        let Some(&def) = self.defs.get(&node) else { return format!("node {node}") };
        self.tcx.sess.source_map().span_to_diagnostic_string(self.tcx.source_span(def))
    }

    /// Writes down what rustc found. The chain ends where another crate begins: rustc copies the rest from its metadata.
    fn show_theirs(&mut self, child: &ModChild) -> Option<Shown> {
        let def = self.names.world.res(child.res)?;
        let vis = self.names.world.seen_in(child.vis);
        let nodes = &self.names.world.nodes;
        let number = |def: DefId| def.as_local().map(|def| nodes[&def].as_u32());
        let chain = child.reexport_chain.iter().map_while(|link| match *link {
            Reexport::Single(def) => number(def).map(Link::Single),
            Reexport::Glob(def) => number(def).map(Link::Glob),
            Reexport::ExternCrate(def) => number(def).map(Link::Crate),
            Reexport::MacroUse => Some(Link::MacroUse),
            Reexport::MacroExport => Some(Link::MacroExport),
        });
        Some(Shown::new(def, vis, chain.collect()))
    }

    fn show_ours(&self, meaning: &Meaning) -> Shown {
        let vis = match meaning.vis {
            Vis::Public => None,
            Vis::In(module) => Some(self.names.def_of(module)),
        };
        Shown::new(meaning.def, vis, meaning.chain.clone())
    }

    fn compare_modules(&mut self, all: &ResolverGlobalCtxt) {
        let mut theirs: BTreeMap<u32, Vec<Line>> = BTreeMap::new();
        for (node, def) in self.defs.clone() {
            let mut lines = Vec::new();
            for child in all.module_children.get(&def).into_iter().flatten() {
                lines.extend(self.line(child, None));
            }
            for child in all.ambig_module_children.get(&def).into_iter().flatten() {
                lines.extend(self.line(&child.main, Some(&child.second)));
            }
            if !lines.is_empty() {
                theirs.insert(node, lines);
            }
        }
        let mut modules = std::mem::take(&mut self.modules);
        for (node, lines) in &theirs {
            let def = local(DefKind::Module, NodeId::from_u32(*node));
            if !modules.iter().any(|(module, _)| module.number == def.number) {
                with_seen(|seen| seen.find("a module only in rustc", "", format!("{} names", lines.len())));
                modules.push((def, Vec::new()));
            }
        }
        for (module, names) in modules {
            let mut ours: Vec<Line> = names.iter().map(|named| self.line_of(named)).collect();
            let node = node_of(module).map_or(0, NodeId::as_u32);
            let mut theirs = theirs.remove(&node).unwrap_or_default();
            ours.sort();
            theirs.sort();
            let rivals = ours.iter().filter(|line| line.3.is_some()).count();
            with_seen(|seen| {
                seen.modules += 1;
                seen.names += ours.len() as u64;
                seen.rivals += rivals as u64;
            });
            if ours == theirs {
                continue;
            }
            let place = self.place_of(node);
            for (class, one, other) in
                [("a name only in Scalpel", &ours, &theirs), ("a name only in rustc", &theirs, &ours)]
            {
                for line in one.iter().filter(|line| !other.contains(line)) {
                    let name = self.names.world.words.text(Name(line.0)).to_owned();
                    let what = format!("in {place}: {:?} {:?} rival {:?}", line.1, line.2, line.3);
                    with_seen(|seen| seen.find(class, &name, what));
                }
            }
        }
    }

    fn line_of(&self, named: &Named) -> Line {
        let rival = named.rival.as_ref().map(|rival| self.show_ours(rival));
        (named.key.name.0, named.space, self.show_ours(&named.meaning), rival)
    }

    fn line(&mut self, child: &ModChild, rival: Option<&ModChild>) -> Option<Line> {
        let name = self.names.world.name(child.ident.name);
        let space = outside::space(child.res.ns()?);
        let rival = match rival {
            Some(rival) => Some(self.show_theirs(rival)?),
            None => None,
        };
        Some((name.0, space, self.show_theirs(child)?, rival))
    }

    fn compare_faults(&mut self, nodes: &ResolverAstLowering<'_>) {
        let mut lints: FxHashMap<&str, [u64; 2]> = FxHashMap::default();
        for &(lint, _) in &self.names.lints {
            lints.entry(name_of(lint)).or_default()[0] += 1;
        }
        let known = LINTS.map(name_of);
        let mut count = |name: String| {
            if let Some(known) = known.iter().find(|&&known| known == name) {
                lints.entry(known).or_default()[1] += 1;
            }
        };
        nodes.lint_buffer.borrow().map.values().flatten().for_each(|lint| count(lint.lint_id.lint.name_lower()));
        // Some wait elsewhere, with those of the parser.
        self.tcx.sess.psess.buffered_lints.with_lock(|lints| {
            lints.iter().flatten().for_each(|lint| count(lint.lint_id.lint.name_lower()));
        });
        with_seen(|seen| {
            for name in known {
                let [ours, theirs] = lints.get(name).copied().unwrap_or_default();
                seen.lints += ours;
                // rustc finds more of them in bodies and signatures.
                seen.later += theirs.saturating_sub(ours);
                if ours > theirs {
                    seen.find("lints that rustc does not have", name, format!("{ours}, and {theirs} in rustc"));
                }
            }
        });
    }
}

/// What rustc found, in the order of the nodes.
fn owners<'a, 'tcx>(nodes: &'a ResolverAstLowering<'tcx>) -> impl Iterator<Item = &'a PerOwnerResolverData<'tcx>> {
    let owners = nodes.owners.items().map(|(node, owner)| (node.as_u32(), owner));
    owners.into_sorted_stable_ord_by_key(|(node, _)| node).into_iter().map(|(_, owner)| owner)
}

/// A name in a module: the word, the space, what it means, and what another glob says.
type Line = (u32, Space, Shown, Option<Shown>);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Shown {
    def: Def,
    /// The module that can see it, or `None` if everybody can.
    vis: Option<Def>,
    chain: Vec<Link>,
}

impl Shown {
    fn new(def: Def, vis: Option<Def>, mut chain: Vec<Link>) -> Shown {
        // For a macro of another crate, nobody can tell where such a link was made.
        while node_of(def).is_none() && matches!(chain.last(), Some(Link::MacroUse | Link::MacroExport)) {
            chain.pop();
        }
        Shown { def, vis, chain }
    }
}

const LINTS: [Lint; 8] = [
    Lint::AmbiguousGlobs,
    Lint::AmbiguousVis,
    Lint::AmbiguousPanic,
    Lint::PrivateMacro,
    Lint::PrivateCrate,
    Lint::MacroByPath,
    Lint::EarlyHelper,
    Lint::MacroOutside,
];

/// The name in rustc.
fn name_of(lint: Lint) -> &'static str {
    match lint {
        Lint::AmbiguousGlobs => "ambiguous_glob_imports",
        Lint::AmbiguousVis => "ambiguous_import_visibilities",
        Lint::AmbiguousPanic => "ambiguous_panic_imports",
        Lint::PrivateMacro => "private_macro_use",
        Lint::PrivateCrate => "pub_use_of_private_extern_crate",
        Lint::MacroByPath => "macro_expanded_macro_exports_accessed_by_absolute_paths",
        Lint::EarlyHelper => "legacy_derive_helpers",
        Lint::MacroOutside => "out_of_scope_macro_calls",
        Lint::DeriveFallback => "proc_macro_derive_resolution_fallback",
    }
}
