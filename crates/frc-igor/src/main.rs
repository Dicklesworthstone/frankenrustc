//! Igor, the bridge to the pinned rustc.
//!
//! `frc-igor` takes rustc's place: `RUSTC=frc-igor cargo check` or `cargo build` works as before, and each crate leaves
//! an export beside its other outputs, named like them and ending in `.frcx`. The format is declared in `frc-export`.
//!
//! What a file holds:
//!
//! - Every body rustc built for the crate, as it is after borrow checking, before drops are elaborated.
//! - When rustc would generate code (`cargo build`), also what its collector decided: every instance with the callee of
//!   every call, vtables, shims, drop glue, layouts, constant memory, symbol names and calling conventions.
//! - For a rejected crate, the errors with code and place, and no bodies.
//!
//! Environment:
//!
//! - `FRC_IGOR_PHASES`: which bodies to export, from `checked`, `elaborated` and `runtime`, separated by commas. The
//!   default is `checked,runtime`. With `none`, Igor writes no export: this is what its cost is measured against.
//!   `goals` is not a body: it leaves a second file ending in `.goals`, with the trait goals of type checking. `types`
//!   leaves one ending in `.types`, with a comparison of Cortex's type checker and rustc's. With `resolve,types`, Cortex
//!   checks what it reads off Scalpel's trees, as far as it can and that is the same as in HIR. `borrows` leaves one
//!   ending in `.borrows`, with a comparison of Custody's borrow checker and rustc's, and one ending in `.facts`.
//!   `names` leaves one ending in `.names`, with what it costs Scalpel to find the items in the crate's files. `items`
//!   leaves one ending in `.items`, with what rustc spends on signatures and on checking items. `built` leaves one
//!   ending in `.built`, with a comparison of the bodies that Custody and rustc build. `macros` leaves one ending in
//!   `.macros`, with a comparison of what each `macro_rules!` call expands to in Scalpel and in rustc, as tokens and as
//!   a tree. `resolve` leaves one ending in `.resolve`, with a comparison of what Scalpel and rustc find for every macro
//!   call, import and name in a module.
//! - `FRC_IGOR_ALL_FEATURES`: set to compare the checks of `items` also in crates with unstable features that Cortex does
//!   not know. That says something about crates without errors, such as the standard library.
//! - `FRC_IGOR_BORROWS_FIRST`: set to let Custody check each function before rustc does, for `borrows`. Then it finds the
//!   caches of rustc's solver as empty as rustc finds them otherwise. `FRC_IGOR_BUILT_FIRST` does the same for `built`.
//! - `FRC_IGOR_CODEGEN`: set to generate code with Reflex where it can, see [`backend`]. There is no export then unless
//!   `FRC_IGOR_PHASES` asks for one. Cargo does not notice that this changes, so use a target folder of its own.
//! - `FRC_IGOR_ITEMS_FIRST`: set to let Cortex judge the items before rustc does, for `items`. The file then has its
//!   verdicts and no comparison. Some errors, such as a type of infinite size, end rustc before it has judged all items.
//! - `FRC_IGOR_OWN_BODIES`: set to let Custody check the borrows of bodies that it has built itself, for `borrows`.
//! - `FRC_IGOR_REPLAY`: a number of rounds. With `types`, also checks the bodies on the compute lane with 1, 8, 36 and 64
//!   workers.
//! - `FRC_IGOR_SHOW_NAMES`: set to let `resolve` also write down all that Scalpel found, for people to read.
//! - `FRC_IGOR_TIME`: set to print the time spent on the export or on code.
//! - `FRC_IGOR_TRIES`: how often `types` measures each body. The default is 5, and 0 only compares. `macros` measures each
//!   call and each correct definition 3 times, and at least once. `resolve` tells Scalpel 3 times all that it was told, to
//!   measure it without rustc, and never with 0.
//! - `FRC_IGOR_WORKERS`: numbers such as `1,8,64`. With `resolve`, Scalpel expands the crate again with so many workers, and
//!   must find the same. Not with `FRC_IGOR_TRIES=0`.
//! - `FRC_IGOR_WRONG_BODIES`: `drop`, `edge`, `move` or `mut`. With `built`, spoils one such thing in every body of ours
//!   before the comparison, which has to notice it. With `written`, places where the same type is written share an entry.
//!   With `arm` or `guard`, Custody does not see the last arm of a `match` or its guards as it checks patterns. With
//!   `clauses`, Cortex does not hear of a body's clauses when Custody asks it.
//! - `FRC_IGOR_WRONG_MACROS`: `edition`, `groups`, `hygiene`, `name` or `spacing`. With `macros`, tells Scalpel something
//!   wrong of that kind about the macros, their calls or what those made. The comparison has to notice it.
//! - `FRC_IGOR_WRONG_NAMES`: `cfg`, `chain`, `constants`, `derives`, `hygiene`, `imports`, `lifetimes`, `rules`, `traits` or
//!   `vis`. With `resolve`, tells Scalpel something wrong of that kind about the crate, asks it too late, or changes what it
//!   wrote. The comparison has to notice it.
//! - `FRC_IGOR_WRONG_TYPES`: `1`, `backwards`, `nature`, `replay` or `tree`. With `types`, makes numbers without a type
//!   `i64`, some answers about types wrong, or a borrow in each body from Scalpel's trees one of the other kind. The
//!   comparison has to notice it.

#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_arena;
extern crate rustc_ast;
extern crate rustc_ast_passes;
extern crate rustc_ast_pretty;
extern crate rustc_attr_ir;
extern crate rustc_attr_parsing;
extern crate rustc_borrowck;
extern crate rustc_builtin_macros;
extern crate rustc_codegen_ssa;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_expand;
extern crate rustc_feature;
extern crate rustc_fs_util;
extern crate rustc_hir;
extern crate rustc_hir_typeck;
extern crate rustc_incremental;
extern crate rustc_index;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_lint;
extern crate rustc_lint_defs;
extern crate rustc_metadata;
extern crate rustc_middle;
extern crate rustc_parse;
extern crate rustc_pattern_analysis;
extern crate rustc_resolve;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_structures;
extern crate rustc_symbol_mangling;
extern crate rustc_target;
extern crate rustc_trait_selection;
extern crate rustc_type_ir;

mod backend;
mod bodies;
mod borrows;
mod clock;
mod collect;
mod driver;
mod expand;
mod facts;
mod goals;
mod items;
mod lower;
mod names;
mod nature;
mod outline;
mod plans;
mod read;
mod resolve;
mod structure;
mod table;
mod tree;
mod types;
mod written;

use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::Instant;

use frc_export as x;
use rustc_ast::Crate;
use rustc_data_structures::steal::Steal;
use rustc_driver::Compilation;
use rustc_errors::DiagInner;
use rustc_hir::def_id::{LOCAL_CRATE, LocalDefId};
use rustc_interface::interface;
use rustc_middle::mir;
use rustc_middle::mono::CodegenUnit;
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_middle::ty::{self, Instance, TyCtxt};
use rustc_middle::util::Providers;
use rustc_session::Session;
use rustc_session::config::{DebugInfo, Input};
use rustc_span::{ErrorGuaranteed, RealFileName, RemapPathScopeComponents, sym};
use rustc_target::spec::PanicStrategy;

use crate::collect::Collect;
use crate::lower::Tables;

/// The compiler this source is written for.
const PIN: &str = "1.103.0-nightly (6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf)";
/// The compiler it was built against.
const BUILT_AGAINST: &str = env!("IGOR_BUILT_AGAINST");

fn main() -> ExitCode {
    if let Err(why) = check_pin(PIN, BUILT_AGAINST) {
        eprintln!("{why}");
        return ExitCode::from(101);
    }
    let early = rustc_session::EarlyDiagCtxt::new(rustc_session::output::ErrorOutputType::default());
    rustc_driver::init_rustc_env_logger(&early);
    rustc_driver::install_ice_hook("https://github.com/Dicklesworthstone/frankenrustc/issues", |_| ());
    let args = rustc_driver::args::raw_args(&early);
    if args.get(1..) == Some(&["-vV".to_owned()]) {
        // Cargo rebuilds when this text changes. Without a line of our own it would keep the exports of an older Igor.
        println!("igor: export format {}, program {:016x}", x::file::VERSION, own_hash());
    }
    let mut igor = Igor::default();
    let exit = rustc_driver::catch_with_exit_code(|| rustc_driver::compiler_entrypoint(&args, &mut igor));
    if let Some(path) = &igor.path
        && phases().goals
    {
        // Also for a rejected crate. In others, hardly a goal fails.
        write(&path.with_extension("goals"), goals::text(&igor.crate_name).as_bytes());
    }
    if let Some(path) = &igor.path
        && phases().macros
    {
        // Also for a rejected crate, because an error in a macro ends rustc before any other comparison could be written.
        write(&path.with_extension("macros"), expand::text(&igor.crate_name).as_bytes());
    }
    if let Some(path) = &igor.path
        && phases().resolve
    {
        write(&path.with_extension("resolve"), resolve::text(&igor.crate_name).as_bytes());
    }
    if let Some(path) = igor.path.filter(|_| exit != ExitCode::SUCCESS && phases().bodies()) {
        write_rejection(&path, &igor.crate_name);
    }
    exit
}

fn own_hash() -> u64 {
    let mut hasher = std::hash::DefaultHasher::new();
    if let Ok(program) = std::env::current_exe().and_then(std::fs::read) {
        program.hash(&mut hasher);
    }
    hasher.finish()
}

/// Decisions of another compiler version would be wrong in ways nobody sees, so a mismatch ends the program.
fn check_pin(pin: &str, built_against: &str) -> Result<(), String> {
    if pin == built_against {
        return Ok(());
    }
    Err(format!(
        "frc-igor is written for rustc {pin} but was built against rustc {built_against}. Rebuild it with the toolchain \
         that rust-toolchain.toml names."
    ))
}

#[derive(Clone, Copy, Default)]
struct Phases {
    checked: bool,
    elaborated: bool,
    runtime: bool,
    goals: bool,
    types: bool,
    borrows: bool,
    names: bool,
    items: bool,
    built: bool,
    macros: bool,
    resolve: bool,
}

impl Phases {
    fn bodies(self) -> bool {
        self.checked || self.elaborated || self.runtime
    }

    fn any(self) -> bool {
        let early = self.names || self.macros || self.resolve;
        self.bodies() || self.goals || self.types || self.borrows || self.items || self.built || early
    }
}

fn phases() -> Phases {
    static PHASES: OnceLock<Phases> = OnceLock::new();
    *PHASES.get_or_init(|| {
        let wanted = std::env::var("FRC_IGOR_PHASES")
            .unwrap_or_else(|_| if backend::wanted() { "none".into() } else { "checked,runtime".into() });
        let has = |name| wanted.split(',').any(|part| part.trim() == name);
        Phases {
            checked: has("checked"),
            elaborated: has("elaborated"),
            runtime: has("runtime"),
            goals: has("goals"),
            types: has("types"),
            borrows: has("borrows"),
            names: has("names"),
            items: has("items"),
            built: has("built"),
            macros: has("macros"),
            resolve: has("resolve"),
        }
    })
}

/// Bodies converted while rustc still had them. Later passes consume the originals.
static EARLY: Mutex<Option<Early>> = Mutex::new(None);

#[derive(Default)]
struct Early {
    tables: Tables,
    checked: rustc_data_structures::fx::FxHashSet<LocalDefId>,
    promoted: u32,
}

impl Early {
    fn checked<'tcx>(&mut self, tcx: TyCtxt<'tcx>, def: LocalDefId, bodies: Bodies<'tcx>) {
        if self.checked.insert(def) {
            for body in std::iter::once(&*bodies.0.borrow()).chain(bodies.1.borrow().iter()) {
                let (record, _) = lower::body(tcx, &mut self.tables, body);
                self.promoted += u32::from(record.promoted.is_some());
                self.tables.out.push(&record);
            }
        }
    }
}

type Bodies<'tcx> = (&'tcx Steal<mir::Body<'tcx>>, &'tcx Steal<rustc_index::IndexVec<mir::Promoted, mir::Body<'tcx>>>);

type Elaborate = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx Steal<mir::Body<'tcx>>;
static ELABORATE: OnceLock<Elaborate> = OnceLock::new();
static BORROWCK: OnceLock<borrows::Provider> = OnceLock::new();

/// Stands in for rustc's drop elaboration, which consumes the checked body: converts the body first.
fn elaborate(tcx: TyCtxt<'_>, def: LocalDefId) -> &Steal<mir::Body<'_>> {
    let with = |convert: &dyn Fn(&mut Early)| {
        convert(EARLY.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert_default());
    };
    if phases().checked {
        let bodies = tcx.mir_promoted(def);
        with(&|early| with_no_trimmed_paths!(early.checked(tcx, def, bodies)));
    }
    let original = ELABORATE.get().expect("set together with this function");
    let elaborated = original(tcx, def);
    if phases().elaborated {
        with(&|early| {
            let (record, _) = with_no_trimmed_paths!(lower::body(tcx, &mut early.tables, &elaborated.borrow()));
            early.tables.out.push(&record);
        });
    }
    elaborated
}

fn override_queries(_: &Session, providers: &mut Providers) {
    let original = providers.queries.mir_drops_elaborated_and_const_checked;
    ELABORATE.get_or_init(|| original);
    BORROWCK.get_or_init(|| providers.queries.mir_borrowck);
    providers.queries.mir_drops_elaborated_and_const_checked = elaborate;
    if phases().goals {
        providers.queries.typeck_root = goals::typeck_root;
    }
    if phases().items || phases().borrows || phases().built {
        clock::install(providers);
    }
    if phases().built {
        bodies::install(providers);
    }
    if phases().macros || phases().resolve {
        driver::install(providers);
    }
}

#[derive(Default)]
struct Igor {
    /// Where the export goes. Absent for runs that only print something.
    path: Option<PathBuf>,
    crate_name: String,
    /// When rustc had parsed the first file.
    root_parsed: Option<Instant>,
}

impl rustc_driver::Callbacks for Igor {
    fn config(&mut self, config: &mut interface::Config) {
        // rustc's own `main` sets this as well. Without it, messages would name every item by its full path.
        config.opts.trimmed_def_paths = true;
        let from_file = matches!(config.input, Input::File(_));
        if from_file && backend::wanted() {
            backend::prepare(config);
        }
        if !config.opts.prints.is_empty() || !from_file || !phases().any() {
            return;
        }
        self.crate_name = match &config.opts.crate_name {
            Some(name) => name.clone(),
            None => config.input.filestem().replace('-', "_"),
        };
        let extra = &config.opts.cg.extra_filename;
        let directory = match (&config.output_dir, &config.output_file) {
            (Some(directory), _) => directory.clone(),
            (None, Some(file)) => file.parent().map(Path::to_owned).unwrap_or_default(),
            (None, None) => PathBuf::new(),
        };
        self.path = Some(directory.join(format!("{}{extra}.frcx", self.crate_name)));
        // A query that is answered from an earlier session runs no code, so its body would be missing here.
        config.opts.incremental = None;
        config.override_queries = Some(override_queries);
        config.psess_created = Some(Box::new(|_| watch_errors()));
    }

    /// A crate can also name itself. The command line wins, and rustc compares the two.
    fn after_crate_root_parsing(&mut self, compiler: &interface::Compiler, krate: &mut Crate) -> Compilation {
        let named = krate.attrs.iter().find(|attribute| attribute.has_name(sym::crate_name));
        if compiler.sess.opts.crate_name.is_none()
            && let Some(name) = named.and_then(|attribute| attribute.value_str())
            && let Some(path) = &mut self.path
        {
            let extra = &compiler.sess.opts.cg.extra_filename;
            path.set_file_name(format!("{name}{extra}.frcx"));
            self.crate_name = name.to_string();
        }
        self.root_parsed = Some(Instant::now());
        Compilation::Continue
    }

    /// This early because the analysis computes constants, which consumes their bodies. It also ends the program if the crate
    /// has errors.
    fn after_expansion<'tcx>(&mut self, _: &interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if let Some(path) = self.path.as_ref().filter(|_| phases().names) {
            let since_root = self.root_parsed.expect("the first file is parsed before the others").elapsed();
            write(&path.with_extension("names"), names::text(tcx, &self.crate_name, since_root).as_bytes());
        }
        if let Some(path) = self.path.as_ref().filter(|_| phases().items) {
            let text = with_no_trimmed_paths!(items::text(tcx, &self.crate_name));
            write(&path.with_extension("items"), text.as_bytes());
        }
        if let Some(path) = self.path.as_ref().filter(|_| phases().types) {
            let text = with_no_trimmed_paths!(types::text(tcx, &self.crate_name));
            write(&path.with_extension("types"), text.as_bytes());
        }
        if let Some(path) = self.path.as_ref().filter(|_| phases().built) {
            let text = with_no_trimmed_paths!(bodies::text(tcx, &self.crate_name));
            write(&path.with_extension("built"), text.as_bytes());
        }
        if let Some(path) = self.path.as_ref().filter(|_| phases().borrows) {
            let provider = *BORROWCK.get().expect("set together with the other queries");
            let [text, facts] = with_no_trimmed_paths!(borrows::texts(tcx, &self.crate_name, provider));
            write(&path.with_extension("borrows"), text.as_bytes());
            write(&path.with_extension("facts"), facts.as_bytes());
        }
        Compilation::Continue
    }

    fn after_analysis<'tcx>(&mut self, _: &interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if self.path.is_some() && phases().goals {
            goals::check_again(tcx);
        }
        if let Some(path) = &self.path
            && phases().bodies()
            && tcx.dcx().has_errors().is_none()
        {
            let start = Instant::now();
            // Short paths are for messages only: rustc stops with an internal error if one is made and none follows.
            let file = with_no_trimmed_paths!(export(tcx, phases(), Wanted::Crate));
            let len = file.len();
            write(path, &file);
            if std::env::var_os("FRC_IGOR_TIME").is_some() {
                eprintln!("igor: {} {} bytes {} us", self.crate_name, len, start.elapsed().as_micros());
            }
        }
        Compilation::Continue
    }
}

/// What an export is about.
#[derive(Clone, Copy)]
enum Wanted<'tcx> {
    Crate,
    /// The instances and statics of one codegen unit. `main` belongs to one of them.
    Unit(&'tcx CodegenUnit<'tcx>),
    /// Only the functions that rustc adds to a program for its allocator.
    Shims,
}

fn export<'tcx>(tcx: TyCtxt<'tcx>, phases: Phases, wanted: Wanted<'tcx>) -> Vec<u8> {
    let mut early = EARLY.lock().unwrap_or_else(PoisonError::into_inner).take().unwrap_or_default();
    let (mut built, mut constructors) = (0, Vec::new());
    // What is made from a part must not depend on the bodies of others, and even their number would count.
    let bodies = matches!(wanted, Wanted::Crate).then(|| Collect::local_bodies(tcx));
    for def in bodies.into_iter().flatten() {
        built += 1;
        if !phases.checked || early.checked.contains(&def) {
            continue;
        }
        if Collect::is_constructor(tcx, def) {
            constructors.push(def);
        } else if tcx.is_trivial_const(def) {
            // Such as the length of an array. rustc keeps only the value and has no later form of the body.
            let (record, _) = lower::body(tcx, &mut early.tables, &tcx.mir_built(def).borrow());
            early.tables.out.push(&record);
        } else if tcx.mir_promoted(def).0.is_stolen() {
            early.tables.omit("checked bodies that rustc consumed first", 1);
        } else {
            early.checked(tcx, def, tcx.mir_promoted(def));
        }
    }
    let promoted = early.promoted;
    let mut collect = Collect::new(tcx, early.tables);
    for def in constructors {
        // rustc makes these up when needed, in their final form. There is nothing to borrow-check.
        collect.body(ty::InstanceKind::Item(def.to_def_id()));
    }
    let (mut entry, mut shims) = (None, Vec::new());
    if phases.runtime && tcx.sess.opts.output_types.should_codegen() {
        entry = match wanted {
            Wanted::Crate => collect.instances(None),
            Wanted::Unit(unit) => collect.instances(Some(unit)),
            Wanted::Shims => None,
        };
        if !matches!(wanted, Wanted::Unit(_)) {
            shims = collect.shims();
        }
        collect.omit_linked_data();
    }
    let externs = collect.externs();
    let (mut tables, location) = collect.finish();

    let session = tcx.sess;
    let omitted = std::mem::take(&mut tables.omitted);
    let omitted = omitted.iter().map(|(what, places)| x::Omitted { what: tables.str(what), places: *places }).collect();
    let (rustc, commit) = PIN.split_once(' ').expect("the pin names version and commit");
    // The same choice as in rustc's own backends: a crate without the item leaves it to the final program.
    let personality =
        (session.panic_strategy() == PanicStrategy::Unwind).then(|| match tcx.lang_items().eh_personality() {
            Some(def) => tables.str(tcx.symbol_name(Instance::mono(tcx, def)).name),
            None => tables.str("rust_eh_personality"),
        });
    let debug = (session.opts.debuginfo != DebugInfo::None).then(|| {
        let shown = |name: &RealFileName| name.path(RemapPathScopeComponents::DEBUGINFO).to_string_lossy().into_owned();
        let source = session.local_crate_source_file().map(|name| shown(&name)).unwrap_or_default();
        x::Debug { folder: tables.str(&shown(session.source_map().working_dir())), source: tables.str(&source) }
    });
    let meta = x::Meta {
        rustc: tables.str(rustc),
        commit: tables.str(commit.trim_matches(['(', ')'])),
        crate_name: tables.symbol(tcx.crate_name(LOCAL_CRATE)),
        crate_types: tcx.crate_types().iter().map(|kind| tables.str(&kind.to_string())).collect(),
        target: tables.str(session.opts.target_triple.tuple()),
        pointer_bytes: u32::from(session.target.pointer_width) / 8,
        opt_level: tables.str(&format!("{:?}", session.opts.optimize)),
        panic: tables.str(session.panic_strategy().desc()),
        debug_assertions: session.opts.debug_assertions,
        overflow_checks: session.overflow_checks(),
        verdict: x::Verdict::Accepted,
        built,
        promoted,
        externs,
        entry,
        shims,
        location,
        personality,
        debug,
        omitted,
    };
    tables.out.push(&meta);
    let id = tcx.stable_crate_id(LOCAL_CRATE).as_u64();
    tables.out.finish(id)
}

/// Writes to a neighbouring name first, so that no reader sees half a file.
fn write(path: &Path, bytes: &[u8]) {
    let partial = path.with_extension(format!("frcx-{}", std::process::id()));
    let result = std::fs::write(&partial, bytes).and_then(|()| std::fs::rename(&partial, path));
    if let Err(why) = result {
        eprintln!("frc-igor: cannot write {}: {why}", path.display());
        std::process::exit(101);
    }
}

struct Error {
    code: Option<String>,
    message: String,
    place: Option<(String, u32, u32)>,
}

static ERRORS: Mutex<Vec<Error>> = Mutex::new(Vec::new());

type Track = fn(DiagInner, &mut dyn FnMut(DiagInner) -> Option<ErrorGuaranteed>) -> Option<ErrorGuaranteed>;
static TRACK: OnceLock<&'static Track> = OnceLock::new();

/// Records errors on their way to rustc's own output.
fn watch_errors() {
    static OURS: Track = |diagnostic, emit| {
        if diagnostic.is_error() && !matches!(diagnostic.level(), rustc_errors::Level::DelayedBug) {
            let place = diagnostic.span.primary_span().filter(|span| !span.is_dummy()).and_then(|span| {
                let map = rustc_span::source_map::get_source_map()?;
                let at = map.lookup_char_pos(span.lo());
                Some((at.file.name.prefer_local_unconditionally().to_string(), at.line as u32, at.col.0 as u32 + 1))
            });
            let message = rustc_errors::formatting::format_diag_messages(&diagnostic.messages, &diagnostic.args);
            let error = Error { code: diagnostic.code.map(|code| code.to_string()), message, place };
            ERRORS.lock().unwrap_or_else(PoisonError::into_inner).push(error);
        }
        match TRACK.get() {
            Some(theirs) => theirs(diagnostic, emit),
            None => emit(diagnostic),
        }
    };
    TRACK.get_or_init(|| rustc_errors::TRACK_DIAGNOSTIC.swap(&OURS));
}

fn write_rejection(path: &Path, crate_name: &str) {
    let mut tables = Tables::default();
    for error in std::mem::take(&mut *ERRORS.lock().unwrap_or_else(PoisonError::into_inner)) {
        let record = x::Rejection {
            code: error.code.map(|code| tables.str(&code)),
            message: tables.str(&error.message),
            place: error.place.map(|(file, line, column)| x::Point { file: tables.str(&file), line, column }),
        };
        tables.out.push(&record);
    }
    let (rustc, commit) = PIN.split_once(' ').expect("the pin names version and commit");
    let empty = tables.str("");
    let meta = x::Meta {
        rustc: tables.str(rustc),
        commit: tables.str(commit.trim_matches(['(', ')'])),
        crate_name: tables.str(crate_name),
        crate_types: Vec::new(),
        target: empty,
        pointer_bytes: 0,
        opt_level: empty,
        panic: empty,
        debug_assertions: false,
        overflow_checks: false,
        verdict: x::Verdict::Rejected,
        built: 0,
        promoted: 0,
        externs: Vec::new(),
        entry: None,
        shims: Vec::new(),
        location: None,
        personality: None,
        debug: None,
        omitted: Vec::new(),
    };
    tables.out.push(&meta);
    write(path, &tables.out.finish(0));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn another_compiler_is_refused_by_name() {
        assert_eq!(check_pin(PIN, PIN), Ok(()));
        let why = check_pin(PIN, "1.104.0-nightly (0123456789abcdef)").unwrap_err();
        assert!(why.contains(PIN) && why.contains("1.104.0-nightly (0123456789abcdef)"), "{why}");
    }
}
