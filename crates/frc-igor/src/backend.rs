//! frc's code generator in rustc's place: `FRC_IGOR_CODEGEN=1 RUSTC=frc-igor cargo build`.
//!
//! rustc checks the crate, decides which functions it needs, and links, all as usual. Between these steps Reflex turns the
//! crate's export, which stays in memory, into one object file. Functions that Reflex has no code for, and global assembly,
//! go to LLVM and into a second object file. Some crates go to LLVM as a whole, see [`beyond_reflex`]. `FRC_IGOR_TIME`
//! prints what happened and why.
//!
//! With `FRC_IGOR_CODEGEN=sinew`, the code comes from the generator that starts from Sinew, and not from Reflex's older one.
//! An incremental build then has an object file for each of rustc's codegen units. rustc writes down what the export of a
//! unit depends on, and where nothing of that has changed since the last build, the object file stays as it is.

use std::any::Any;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::Instant;

use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_export::{Export, InstId};
use frc_reflex::object::Target;
use frc_reflex::program::Program;
use frc_reflex::sinew::functions::{Functions, Why};
use frc_reflex::{Finished, Text};
use frc_spark::{Config as Team, Worker, par_map, session};
use rustc_attr_ir::Linkage;
use rustc_codegen_ssa::base::allocator_kind_for_codegen;
use rustc_codegen_ssa::traits::CodegenBackend;
use rustc_codegen_ssa::{CompiledModule, CompiledModules, CrateInfo, ModuleKind, TargetConfig};
use rustc_fs_util::link_or_copy;
use rustc_incremental::{copy_cgu_workproduct_to_incr_comp_cache_dir, in_incr_comp_dir_sess};
use rustc_interface::interface::Config;
use rustc_metadata::EncodedMetadata;
use rustc_metadata::creader::MetadataLoaderDyn;
use rustc_middle::dep_graph::{DepKind, DepNode, DepNodeIndex, IncrCompSession, WorkProduct, WorkProductId};
use rustc_middle::mono::{CodegenUnit, MonoItem, Visibility};
use rustc_middle::ty::TyCtxt;
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_middle::util::Providers;
use rustc_session::config::{
    CFProtection, DebugInfo, FunctionReturn, InstrumentCoverage, InstrumentMcount, Lto, OptLevel, OutputFilenames,
    PatchableFunctionEntry, PrintRequest,
};
use rustc_session::output::OutputType;
use rustc_session::{CodegenBackendInit, EarlyDiagCtxt, EarlySession, Session};
use rustc_span::Symbol;
use rustc_span::def_id::LOCAL_CRATE;
use rustc_structures::CrateType;
use rustc_target::spec::{CodeModel, Env, Os, SplitDebuginfo, StackProtector, SymbolVisibility};

use crate::{Phases, Wanted};

pub fn wanted() -> bool {
    std::env::var_os("FRC_IGOR_CODEGEN").is_some()
}

/// Puts Reflex in LLVM's place.
pub fn prepare(config: &mut Config) {
    config.make_codegen_backend = Some(Box::new(make));
    // rustc may use again what it found out about the source, but no object file of LLVM's: it would not notice that Reflex
    // now leaves other functions to it. What is kept also depends on these, so each Igor has a folder of its own.
    config.opts.unstable_opts.disable_incr_comp_backend_caching = true;
    config.opts.incremental = config.opts.incremental.take().zip(own_name()).map(|(folder, name)| folder.join(name));
    if config.opts.optimize == OptLevel::No && !(is_by_sinew() && config.opts.incremental.is_some()) {
        // Without an earlier build, one object file is enough.
        config.opts.cg.codegen_units = Some(1);
    }
}

fn is_by_sinew() -> bool {
    std::env::var_os("FRC_IGOR_CODEGEN").is_some_and(|value| value == "sinew")
}

/// A name for this Igor with this generator. Reading the whole program would take longer than compiling a small crate.
fn own_name() -> Option<String> {
    let about = std::env::current_exe().and_then(std::fs::metadata).ok()?;
    let changed = about.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?.as_nanos();
    let generator = std::env::var("FRC_IGOR_CODEGEN").ok()?;
    Some(format!("igor-{generator}-{:x}-{changed:x}", about.len()))
}

fn make(session: &EarlySession) -> Box<dyn CodegenBackend> {
    let early = EarlyDiagCtxt::new(session.opts.error_format);
    let llvm = rustc_interface::util::get_codegen_backend(&early, &session.opts.sysroot, None, &session.target);
    Box::new(Backend { llvm, ours: Mutex::default() })
}

struct Backend {
    llvm: Box<dyn CodegenBackend>,
    /// Reflex's object files, until all are there.
    ours: Mutex<Vec<Part>>,
}

/// The symbols of the functions that Reflex has left to LLVM.
static LEFT: OnceLock<HashSet<String>> = OnceLock::new();

type Unit = for<'tcx> fn(TyCtxt<'tcx>, Symbol) -> &'tcx CodegenUnit<'tcx>;
static WHOLE_UNIT: OnceLock<Unit> = OnceLock::new();

fn override_queries(providers: &mut Providers) {
    let original = providers.queries.codegen_unit;
    WHOLE_UNIT.get_or_init(|| original);
    providers.queries.codegen_unit = unit;
}

/// What LLVM has to generate, or, under the name of a [`Part`], all of the codegen unit.
fn unit<'tcx>(tcx: TyCtxt<'tcx>, name: Symbol) -> &'tcx CodegenUnit<'tcx> {
    let whole = WHOLE_UNIT.get().expect("`override_queries` ran before any query");
    if let Some(name) = name.as_str().strip_prefix(OURS) {
        return whole(tcx, Symbol::intern(name));
    }
    // rustc cannot know that this also depends on what is left. Without a word, it would think that it is what an earlier
    // build got for the same functions.
    tcx.dep_graph.read_index(DepNodeIndex::FOREVER_RED_NODE);
    let whole = whole(tcx, name);
    let Some(left) = LEFT.get() else { return whole };
    let mut rest = CodegenUnit::new(name);
    for (item, data) in whole.items() {
        let is_left = match item {
            MonoItem::Fn(instance) => left.contains(tcx.symbol_name(*instance).name),
            MonoItem::GlobalAsm(_) => true,
            MonoItem::Static(_) => false,
        };
        if is_left {
            let mut data = *data;
            if data.linkage == Linkage::Internal {
                // Reflex's code calls it. The name may also be in other crates, with the same meaning.
                (data.linkage, data.visibility) = (Linkage::WeakAny, Visibility::Hidden);
            }
            rest.items_mut().insert(*item, data);
        }
    }
    rest.compute_size_estimate();
    tcx.arena.alloc(rest)
}

/// Why this crate needs LLVM, as far as that shows before any code is generated.
fn beyond_reflex(tcx: TyCtxt<'_>) -> Option<&'static str> {
    let session = tcx.sess;
    let (options, target) = (&session.opts, &session.target);
    let (stable, unstable) = (&options.cg, &options.unstable_opts);
    let is_usual = |kind: &OutputType| matches!(kind, OutputType::Exe | OutputType::Metadata | OutputType::DepInfo);
    let is_shared = |kind: &CrateType| matches!(kind, CrateType::Dylib | CrateType::Cdylib | CrateType::Sdylib);
    let is_near = matches!(session.code_model(), None | Some(CodeModel::Small));
    // Whoever optimizes a program with this library later wants more than machine code. Cargo asks for it only then, and
    // rustc always, see `need_bitcode_in_object` in `compiler/rustc_codegen_ssa/src/back/write.rs`.
    let has_bitcode = stable.embed_bitcode
        && tcx.crate_types().contains(&CrateType::Rlib)
        && options.output_types.contains_key(&OutputType::Exe);
    let reasons = [
        // Other libraries may replace what such a library exports, so it needs other addresses.
        (tcx.crate_types().iter().any(is_shared), "a shared library"),
        (session.split_debuginfo() != SplitDebuginfo::Off, "debug information in a file of its own"),
        (session.dwarf_version() != 4, "another version of DWARF"),
        (options.optimize != OptLevel::No, "optimization"),
        (session.lto() != Lto::No, "optimization between crates"),
        (has_bitcode, "what other crates need for optimization"),
        (target.os != Os::Linux || target.env != Env::Gnu, "another target"),
        (!options.output_types.keys().all(is_usual), "other outputs than a library or program"),
        (options.cg.instrument_coverage != InstrumentCoverage::No, "coverage"),
        (!session.sanitizers().is_empty(), "a sanitizer"),
        // The user has asked for something in every function, often for protection. Leaving it out would go unnoticed.
        (session.stack_protector() != StackProtector::None, "a stack protector"),
        (unstable.cf_protection != CFProtection::None, "control-flow protection"),
        (session.branch_protection().is_some(), "branch protection"),
        (unstable.retpoline || unstable.retpoline_external_thunk, "retpolines"),
        (unstable.indirect_branch_cs_prefix, "prefixes for indirect branches"),
        (unstable.function_return != FunctionReturn::Keep, "another way to return"),
        (unstable.fixed_x18, "a reserved register"),
        (unstable.instrument_mcount != InstrumentMcount::Disabled, "calls of mcount"),
        (unstable.instrument_xray.is_some(), "XRay"),
        (unstable.patchable_function_entry != PatchableFunctionEntry::default(), "patchable functions"),
        (unstable.min_function_alignment.is_some(), "an alignment of functions"),
        (unstable.emit_stack_sizes, "a list of stack sizes"),
        (unstable.codegen_emit_retag.is_some(), "retags"),
        (!is_near, "another code model"),
        // Reflex does not say anything about symbols that it only refers to.
        (session.default_visibility() != SymbolVisibility::Interposable, "another visibility of symbols"),
        (stable.profile_generate.enabled(), "a profile to write"),
        (stable.profile_use.is_some() || stable.profile_sample_use.is_some(), "a profile to use"),
        (stable.linker_plugin_lto.enabled(), "optimization in the linker"),
        (!stable.passes.is_empty() || !unstable.llvm_plugins.is_empty(), "passes of LLVM"),
        (!stable.llvm_args.is_empty(), "options of LLVM"),
    ];
    let why = reasons.iter().find(|(applies, _)| *applies).map(|(_, why)| *why);
    why.or_else(|| has_second_names(tcx).then_some("an item that other crates know by a second name"))
}

/// Whether this crate says what an item of another one is (`#[eii]`). rustc then also gives it the symbol of that item.
fn has_second_names(tcx: TyCtxt<'_>) -> bool {
    let units = tcx.collect_and_partition_mono_items(()).codegen_units;
    let has_one = |item: &MonoItem<'_>| match item {
        MonoItem::Fn(instance) => tcx.codegen_instance_attrs(instance.def).foreign_item_symbol_alias.is_some(),
        MonoItem::Static(def) => tcx.codegen_fn_attrs(*def).foreign_item_symbol_alias.is_some(),
        MonoItem::GlobalAsm(_) => false,
    };
    units.iter().any(|unit| unit.items().keys().any(has_one))
}

fn has_asm(unit: &CodegenUnit<'_>) -> bool {
    unit.items().keys().any(|item| matches!(item, MonoItem::GlobalAsm(_)))
}

fn count_functions(unit: &CodegenUnit<'_>) -> usize {
    unit.items().keys().filter(|item| matches!(item, MonoItem::Fn(_))).count()
}

/// Comes before the name of a codegen unit where that stands for what we make of it.
const OURS: &str = "frc-";
/// Where a build writes down what it says about its parts.
const ABOUT: &str = "frc-parts";

/// A part of a crate that has an object file of its own: one of rustc's codegen units if the build is incremental, and
/// otherwise the whole crate.
struct Part {
    name: String,
    object: PathBuf,
    /// What the object file is made from. If an earlier build made it, there is nothing.
    export: Option<Vec<u8>>,
    /// How many functions rustc wants here.
    functions: usize,
    /// Whether it has global assembly, which is for LLVM.
    has_asm: bool,
    about: About,
}

/// What we say about a part, and what LLVM has to know about it.
#[derive(Clone, Default)]
struct About {
    functions: usize,
    /// The symbols of the functions that Reflex left out, each with the reason.
    left: Vec<(String, Why)>,
}

impl Part {
    fn new<'tcx>(tcx: TyCtxt<'tcx>, before: Option<&Before>, name: String, wanted: Wanted<'tcx>) -> Part {
        let object = tcx.output_filenames(()).temp_path_for_cgu(OutputType::Object, &name);
        let key = Symbol::intern(&name);
        let node = DepNode::construct(tcx, DepKind::CompileCodegenUnit, &key);
        let old = before.and_then(|before| before.part(tcx, &name, &node, &object));
        let export = old.is_none().then(|| {
            let runtime = Phases { runtime: true, ..Phases::default() };
            let export = || {
                // It is the same unit. But now rustc knows that this depends on it.
                let wanted = if let Wanted::Unit(_) = wanted { Wanted::Unit(tcx.codegen_unit(key)) } else { wanted };
                with_no_trimmed_paths!(crate::export(tcx, runtime, wanted))
            };
            tcx.dep_graph.with_task(node, tcx, export, None).0
        });
        let units = match wanted {
            Wanted::Crate => tcx.collect_and_partition_mono_items(()).codegen_units,
            Wanted::Unit(unit) => std::slice::from_ref(unit),
            Wanted::Shims => &[],
        };
        let functions = units.iter().map(count_functions).sum();
        Part { name, object, export, functions, has_asm: units.iter().any(has_asm), about: old.unwrap_or_default() }
    }

    /// Whether LLVM has something to do for it.
    fn is_shared(&self) -> bool {
        self.has_asm || !self.about.left.is_empty()
    }
}

/// The file in which the crate starts, as a line of its own. The debug information of each part names it, and rustc does not
/// notice that a part depends on it.
fn source(session: &Session) -> String {
    format!("{:?}\n", session.local_crate_source_file())
}

/// What an earlier build has left.
struct Before {
    folder: PathBuf,
    about: HashMap<String, About>,
}

impl Before {
    fn find(tcx: TyCtxt<'_>) -> Option<Before> {
        let folder = tcx.incr_comp_session?.old_session_directory.as_deref()?.to_path_buf();
        let product = tcx.dep_graph.previous_work_product(&WorkProductId::from_cgu_name(ABOUT))?;
        let text = std::fs::read_to_string(folder.join(product.saved_files.get("txt")?)).ok()?;
        let text = text.strip_prefix(&source(tcx.sess))?;
        let mut about: HashMap<String, About> = HashMap::new();
        let mut last = "";
        for line in text.lines() {
            if let Some((symbol, why)) = line.strip_prefix("    ").and_then(|line| line.split_once(": ")) {
                about.get_mut(last)?.left.push((symbol.to_owned(), why.to_owned().into()));
            } else {
                let (name, functions) = line.split_once(' ')?;
                about.insert(name.to_owned(), About { functions: functions.parse().ok()?, left: Vec::new() });
                last = name;
            }
        }
        Some(Before { folder, about })
    }

    /// Puts the object file of a part at its place, if all that it depends on is as it was.
    fn part(&self, tcx: TyCtxt<'_>, name: &str, node: &DepNode, to: &Path) -> Option<About> {
        let about = self.about.get(name)?;
        let product = tcx.dep_graph.previous_work_product(&WorkProductId::from_cgu_name(name))?;
        let from = self.folder.join(product.saved_files.get(OutputType::Object.extension())?);
        tcx.dep_graph.try_mark_green(tcx, node)?;
        // From here on, rustc takes it that the file is there.
        if let Err(why) = link_or_copy(&from, to, true) {
            tcx.dcx().fatal(format!("cannot copy {} to {}: {why}", from.display(), to.display()));
        }
        Some(about.clone())
    }
}

/// Keeps the object files for the next build.
fn keep(session: &Session, into: &mut IncrCompSession, parts: &[Part]) {
    let mut text = source(session);
    // `#[export_name]` allows any symbol. A part with one that this file could not tell from the rest is made each time.
    let is_plain = |(symbol, _): &(String, Why)| !symbol.contains(": ") && !symbol.contains('\n');
    for Part { name, object, about, .. } in parts.iter().filter(|part| part.about.left.iter().all(is_plain)) {
        copy_cgu_workproduct_to_incr_comp_cache_dir(session, into, name, &[(OutputType::Object.extension(), object)]);
        text += &format!("{name} {}\n", about.functions);
        about.left.iter().for_each(|(symbol, why)| text += &format!("    {symbol}: {why}\n"));
    }
    let file = format!("{ABOUT}.txt");
    // Without this file, the next build makes everything again.
    if std::fs::write(in_incr_comp_dir_sess(into, &file), text).is_ok() {
        let saved_files = [("txt".to_owned(), file)].into_iter().collect();
        let product = WorkProduct { cgu_name: ABOUT.to_owned(), saved_files };
        into.new_work_products.insert(WorkProductId::from_cgu_name(ABOUT), product);
    }
}

/// The parts of a crate, as far as Reflex has code for them.
fn code(tcx: TyCtxt<'_>) -> Result<Vec<Part>, String> {
    if let Some(why) = beyond_reflex(tcx) {
        return Err(why.into());
    }
    let target = tcx.sess.opts.target_triple.tuple();
    if is_by_sinew() && Target::of(target) != Some(Target::X64) {
        return Err(format!("no code from Sinew for {target}"));
    }
    if !(is_by_sinew() && tcx.dep_graph.is_fully_enabled()) {
        let mut parts = vec![Part::new(tcx, None, "frc".to_owned(), Wanted::Crate)];
        objects(tcx, &mut parts)?;
        return Ok(parts);
    }
    let units = tcx.collect_and_partition_mono_items(()).codegen_units;
    let name = |unit: &CodegenUnit<'_>| format!("{OURS}{}", unit.name());
    // rustc cannot find out by itself whether one of them has changed, see `codegen_crate` in `rustc_codegen_ssa`.
    units.iter().for_each(|unit| tcx.ensure_ok().codegen_unit(Symbol::intern(&name(unit))));
    let before = Before::find(tcx);
    // `-Ztime-passes` prints this time.
    let mut parts: Vec<Part> = tcx.sess.time("igor_export", || {
        units.iter().map(|unit| Part::new(tcx, before.as_ref(), name(unit), Wanted::Unit(unit))).collect()
    });
    objects(tcx, &mut parts)?;
    // LLVM adds the functions for the allocator if it makes anything, and that changes while the parts stay as they are.
    if !parts.iter().any(Part::is_shared) && allocator_kind_for_codegen(tcx).is_some() {
        let mut shims = [Part::new(tcx, before.as_ref(), format!("{OURS}allocator"), Wanted::Shims)];
        objects(tcx, &mut shims)?;
        parts.extend(shims);
    }
    Ok(parts)
}

/// Has Reflex make the object files that are not there yet.
fn objects(tcx: TyCtxt<'_>, parts: &mut [Part]) -> Result<(), String> {
    /// Below this number of functions, a session would cost more than it saves.
    const FEW: usize = 100;
    let new: Vec<(&Part, &[u8])> = parts.iter().filter_map(|part| Some((part, part.export.as_deref()?))).collect();
    let made = tcx.sess.time("igor_objects", || {
        if new.iter().map(|(part, _)| part.functions).sum::<usize>() < FEW {
            return share(None, &new);
        }
        let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false).build();
        let runtime = runtime.unwrap_or_else(|error| tcx.dcx().bug(format!("asupersync cannot start: {error}")));
        let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
        // A build runs many Igors at once. None of them may claim a core for itself.
        let done = session(&cx, &Team { workers: None, unpinned: true }, |w| share(Some(w), &new));
        done.unwrap_or_else(|error| tcx.dcx().bug(format!("the code generator has stopped: {error}"))).0
    })?;
    let new = parts.iter_mut().filter(|part| part.export.is_some());
    for (part, made) in new.zip(made) {
        part.about = match made {
            Ok(about) => about,
            Err(why) => tcx.dcx().fatal(format!("cannot write {}: {why}", part.object.display())),
        };
    }
    Ok(())
}

/// Writes the object files of these parts. What a function becomes depends on nothing but the export, so the threads of a
/// team can share them in any way.
fn share(w: Option<&Worker>, parts: &[(&Part, &[u8])]) -> Result<Vec<std::io::Result<About>>, String> {
    /// How long a function takes, in nanoseconds. For ripgrep it was 45,000 on average.
    const COST: u32 = 45_000;
    // To read or write a part takes about a nanosecond for each byte.
    let size = |(_, export): &(&Part, &[u8])| export.len() as u32;
    let programs = each(w, parts, size, |_, (_, export)| {
        Export::open(export).and_then(Program::new).map_err(|fault| fault.to_string())
    });
    let programs = programs.into_iter().collect::<Result<Vec<Program<'_>>, String>>()?;
    let finished: Vec<Mutex<Vec<Finished>>> = programs.iter().map(|_| Mutex::default()).collect();
    if is_by_sinew() {
        let all = programs.iter().enumerate().flat_map(|(n, p)| p.here().map(move |inst| (n, inst)));
        let all: Vec<(usize, InstId)> = all.collect();
        // Nobody else uses the one of a thread. It stays while the functions are of the same part.
        let own: Vec<Mutex<Option<(usize, Functions<'_>)>>> =
            (0..w.map_or(1, Worker::team)).map(|_| Mutex::default()).collect();
        let done = each(
            w,
            &all,
            |_| COST,
            |worker, &(n, inst)| {
                let mut own = lock(&own[worker]);
                let (_, functions) = match own.take() {
                    Some(same) if same.0 == n => own.insert(same),
                    _ => own.insert((n, Functions::new(&programs[n]))),
                };
                functions.make(inst).map_err(|why| (inst, why))
            },
        );
        all.iter().zip(done).for_each(|((n, _), one)| lock(&finished[*n]).push(one));
    }
    let numbers: Vec<usize> = (0..parts.len()).collect();
    let written = each(
        w,
        &numbers,
        |n| size(&parts[*n]),
        |_, &n| {
            let (part, p) = (parts[n].0, &programs[n]);
            let finished = is_by_sinew().then(|| std::mem::take(&mut *lock(&finished[n])));
            let may_share = |text: &Text| part.has_asm || !text.skipped.is_empty();
            let (text, object) = frc_reflex::object(p, finished, may_share)?;
            let name = |inst: InstId| p.instances[inst.index()].symbol.map_or("", |name| p.str(name)).to_string();
            let left = text.skipped.into_iter().map(|(inst, why)| (name(inst), why)).collect();
            let about = About { functions: text.functions.len(), left };
            Ok(std::fs::write(&part.object, object).map(|()| about))
        },
    );
    written.into_iter().collect()
}

/// Does something with all items, one after the other if there is no team. It also gets the number of the thread.
fn each<T: Sync, R: Send>(
    w: Option<&Worker>,
    items: &[T],
    cost: impl Fn(&T) -> u32 + Sync,
    work: impl Fn(usize, &T) -> R + Sync,
) -> Vec<R> {
    match w {
        Some(w) => par_map(w, items, cost, |w, item| work(w.index(), item)),
        None => items.iter().map(|item| work(0, item)).collect(),
    }
}

/// A panic elsewhere leaves nothing half done behind these locks.
fn lock<T>(of: &Mutex<T>) -> MutexGuard<'_, T> {
    of.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Stands for LLVM's work where it has none.
struct NothingForLlvm;

impl CodegenBackend for Backend {
    fn codegen_crate(&self, tcx: TyCtxt<'_>) -> Box<dyn Any> {
        let start = Instant::now();
        let made = code(tcx);
        if std::env::var_os("FRC_IGOR_TIME").is_some() {
            let name = tcx.crate_name(LOCAL_CRATE);
            let time = start.elapsed().as_micros();
            match &made {
                Ok(parts) => {
                    let functions: usize = parts.iter().map(|part| part.about.functions).sum();
                    let left: Vec<_> = parts.iter().flat_map(|part| &part.about.left).collect();
                    let has_asm = left.is_empty() && parts.iter().any(|part| part.has_asm);
                    let asm = if has_asm { ", llvm has global assembly" } else { "" };
                    let debug = tcx.sess.opts.debuginfo != DebugInfo::None;
                    let debug = if debug { ", debug information without variables and types" } else { "" };
                    let old = parts.iter().filter(|part| part.export.is_none()).count();
                    let old = if old > 0 { format!(", {old} of {} parts are old", parts.len()) } else { String::new() };
                    let count = left.len();
                    eprintln!("igor: {name} reflex {functions} functions {time} us, llvm {count}{asm}{debug}{old}");
                    left.iter().for_each(|(name, why)| eprintln!("    {name}: {why}"));
                }
                Err(why) => eprintln!("igor: {name} llvm because of {why}"),
            }
        }
        // rustc reports what the collector found wrong when LLVM starts.
        let Ok(parts) = made else { return self.llvm.codegen_crate(tcx) };
        let is_shared = parts.iter().any(Part::is_shared);
        if is_shared {
            let left = parts.iter().flat_map(|part| &part.about.left).map(|(name, _)| name.clone());
            LEFT.get_or_init(|| left.collect());
        }
        *lock(&self.ours) = parts;
        if is_shared { self.llvm.codegen_crate(tcx) } else { Box::new(NothingForLlvm) }
    }

    // LLVM has the last word on everything else.

    fn name(&self) -> &'static str {
        self.llvm.name()
    }

    fn init(&mut self, session: &EarlySession) -> (CodegenBackendInit, TargetConfig) {
        self.llvm.init(session)
    }

    fn print(&self, request: &PrintRequest, out: &mut String, session: &Session) {
        self.llvm.print(request, out, session);
    }

    fn supported_crate_types(&self, session: &Session) -> Vec<CrateType> {
        self.llvm.supported_crate_types(session)
    }

    fn print_passes(&self) {
        self.llvm.print_passes();
    }

    fn print_version(&self) {
        self.llvm.print_version();
    }

    fn has_zstd(&self) -> bool {
        self.llvm.has_zstd()
    }

    fn has_mnemonic(&self, session: &Session, mnemonic: &str) -> bool {
        self.llvm.has_mnemonic(session, mnemonic)
    }

    fn metadata_loader(&self) -> Box<MetadataLoaderDyn> {
        self.llvm.metadata_loader()
    }

    fn provide(&self, providers: &mut Providers) {
        self.llvm.provide(providers);
        override_queries(providers);
    }

    fn target_cpu(&self, session: &Session) -> String {
        self.llvm.target_cpu(session)
    }

    fn join_codegen(
        &self,
        ongoing: Box<dyn Any>,
        session: &Session,
        mut old: Option<&mut IncrCompSession>,
    ) -> Box<dyn Any> {
        let mut done: Box<dyn Any> = if ongoing.is::<NothingForLlvm>() {
            Box::new(CompiledModules { modules: Vec::new(), allocator_module: None })
        } else {
            self.llvm.join_codegen(ongoing, session, old.as_deref_mut())
        };
        let parts = std::mem::take(&mut *lock(&self.ours));
        if let (Some(into), true) = (old, parts.iter().all(|part| part.name.starts_with(OURS))) {
            keep(session, into, &parts);
        }
        // This type says that no optimization between modules follows, which only optimized builds want.
        if let Some(all) = done.downcast_mut::<CompiledModules>() {
            all.modules.extend(parts.into_iter().map(|part| CompiledModule {
                name: part.name,
                kind: ModuleKind::Regular,
                object: Some(part.object),
                global_asm_object: None,
                dwarf_object: None,
                bytecode: None,
                assembly: None,
                llvm_ir: None,
            }));
        }
        done
    }

    fn perform_lto(
        &self,
        pending: Box<dyn Any>,
        session: &Session,
        old: Option<&mut IncrCompSession>,
        info: &CrateInfo,
    ) -> CompiledModules {
        self.llvm.perform_lto(pending, session, old, info)
    }

    fn post_codegen_metrics(&self, session: &Session, outputs: &OutputFilenames) {
        self.llvm.post_codegen_metrics(session, outputs);
    }

    fn link(
        &self,
        session: &Session,
        modules: CompiledModules,
        info: CrateInfo,
        metadata: EncodedMetadata,
        outputs: &OutputFilenames,
    ) {
        self.llvm.link(session, modules, info, metadata, outputs);
    }
}
