//! frc's code generator in rustc's place: `FRC_IGOR_CODEGEN=1 RUSTC=frc-igor cargo build`.
//!
//! rustc checks the crate, decides which functions it needs, and links, all as usual. Between these steps Reflex turns the
//! crate's export, which stays in memory, into one object file. Functions that Reflex has no code for, and global assembly,
//! go to LLVM and into a second object file. Some crates go to LLVM as a whole, see [`beyond_reflex`]. `FRC_IGOR_TIME`
//! prints what happened and why.
//!
//! With `FRC_IGOR_CODEGEN=sinew`, the generator that starts from Sinew comes first, and Reflex's older one gets what that
//! has no code for.

use std::any::Any;
use std::collections::{BTreeMap, HashSet};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::Instant;

use frc_export::{Export, InstId};
use frc_reflex::Text;
use frc_reflex::program::Program;
use frc_reflex::sinew::functions::Why;
use frc_sinew::import;
use rustc_attr_ir::Linkage;
use rustc_codegen_ssa::traits::CodegenBackend;
use rustc_codegen_ssa::{CompiledModule, CompiledModules, CrateInfo, ModuleKind, TargetConfig};
use rustc_interface::interface::Config;
use rustc_metadata::EncodedMetadata;
use rustc_metadata::creader::MetadataLoaderDyn;
use rustc_middle::dep_graph::IncrCompSession;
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

use crate::Phases;

pub fn wanted() -> bool {
    std::env::var_os("FRC_IGOR_CODEGEN").is_some()
}

/// Puts Reflex in LLVM's place.
pub fn prepare(config: &mut Config) {
    config.make_codegen_backend = Some(Box::new(make));
    // rustc would not notice that Reflex now leaves other functions to LLVM, and take an old object file.
    config.opts.incremental = None;
    if config.opts.optimize == OptLevel::No {
        // LLVM gets a few functions at most, and one object file is enough for them.
        config.opts.cg.codegen_units = Some(1);
    }
}

fn make(session: &EarlySession) -> Box<dyn CodegenBackend> {
    let early = EarlyDiagCtxt::new(session.opts.error_format);
    let llvm = rustc_interface::util::get_codegen_backend(&early, &session.opts.sysroot, None, &session.target);
    Box::new(Backend { llvm, ours: Mutex::default() })
}

struct Backend {
    llvm: Box<dyn CodegenBackend>,
    /// Reflex's object file while LLVM is at work on the second one.
    ours: Mutex<Option<CompiledModule>>,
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

/// What LLVM has to generate.
fn unit<'tcx>(tcx: TyCtxt<'tcx>, name: Symbol) -> &'tcx CodegenUnit<'tcx> {
    let whole = WHOLE_UNIT.get().expect("`override_queries` ran before any query")(tcx, name);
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

fn has_asm(tcx: TyCtxt<'_>) -> bool {
    let units = tcx.collect_and_partition_mono_items(()).codegen_units;
    units.iter().any(|unit| unit.items().keys().any(|item| matches!(item, MonoItem::GlobalAsm(_))))
}

/// What Reflex has made of a crate.
struct Made {
    object: Vec<u8>,
    functions: usize,
    /// How many of them come from Sinew, and how many do not for each reason. Nothing if nobody asked for that.
    sinew: Option<(usize, BTreeMap<Why, usize>)>,
    /// The symbols of the functions that it left out, each with the reason.
    left: Vec<(String, &'static str)>,
    /// Whether LLVM has something to do.
    shared: bool,
}

/// The code of the whole crate, as far as Reflex has it.
fn code(tcx: TyCtxt<'_>) -> Result<Made, String> {
    if let Some(why) = beyond_reflex(tcx) {
        return Err(why.into());
    }
    let runtime = Phases { runtime: true, ..Phases::default() };
    let export = with_no_trimmed_paths!(crate::export(tcx, runtime));
    let program = Export::open(&export).and_then(Program::new).map_err(|fault| fault.to_string())?;
    // rustc makes a variable for such an item, with the address of what the other library has under that name, or zero.
    if program.statics.values().any(|one| one.memory.is_none() && one.linkage.is_some()) {
        return Err("an item of another library with a linkage of its own".into());
    }
    let by_sinew = std::env::var_os("FRC_IGOR_CODEGEN").is_some_and(|value| value == "sinew");
    let source =
        by_sinew.then(|| import::Program::new(program.export)).transpose().map_err(|fault| fault.to_string())?;
    let has_asm = has_asm(tcx);
    let may_share = |text: &Text| has_asm || !text.skipped.is_empty();
    let (mut text, object) = frc_reflex::object(&program, source.as_ref(), may_share)?;
    let name = |inst: InstId| program.instances[inst.index()].symbol.map_or("", |name| program.str(name)).to_string();
    let left = text.skipped.iter().map(|(inst, why)| (name(*inst), why.0)).collect();
    let mut reasons = BTreeMap::new();
    for (_, why) in std::mem::take(&mut text.declined) {
        *reasons.entry(why).or_default() += 1;
    }
    let sinew = by_sinew.then_some((text.by_sinew, reasons));
    Ok(Made { object, functions: text.functions.len(), sinew, left, shared: may_share(&text) })
}

impl CodegenBackend for Backend {
    fn codegen_crate(&self, tcx: TyCtxt<'_>) -> Box<dyn Any> {
        let start = Instant::now();
        let made = code(tcx);
        if std::env::var_os("FRC_IGOR_TIME").is_some() {
            let name = tcx.crate_name(LOCAL_CRATE);
            let time = start.elapsed().as_micros();
            match &made {
                Ok(Made { functions, sinew, left, shared, .. }) => {
                    let asm = if *shared && left.is_empty() { ", llvm has global assembly" } else { "" };
                    let debug = tcx.sess.opts.debuginfo != DebugInfo::None;
                    let debug = if debug { ", debug information without variables and types" } else { "" };
                    eprintln!("igor: {name} reflex {functions} functions {time} us, llvm {}{asm}{debug}", left.len());
                    left.iter().for_each(|(name, why)| eprintln!("    {name}: {why}"));
                    if let Some((by_sinew, reasons)) = sinew {
                        eprintln!("igor: {name} sinew {by_sinew} of these functions");
                        reasons.iter().for_each(|(why, count)| eprintln!("    not {count}: {why}"));
                    }
                }
                Err(why) => eprintln!("igor: {name} llvm because of {why}"),
            }
        }
        // rustc reports what the collector found wrong when LLVM starts.
        let Ok(Made { object, left, shared, .. }) = made else { return self.llvm.codegen_crate(tcx) };
        let name = "frc".to_owned();
        let path = tcx.output_filenames(()).temp_path_for_cgu(OutputType::Object, &name);
        if let Err(why) = std::fs::write(&path, object) {
            tcx.dcx().fatal(format!("cannot write {}: {why}", path.display()));
        }
        let module = CompiledModule {
            name,
            kind: ModuleKind::Regular,
            object: Some(path),
            global_asm_object: None,
            dwarf_object: None,
            bytecode: None,
            assembly: None,
            llvm_ir: None,
        };
        if shared {
            LEFT.get_or_init(|| left.into_iter().map(|(name, _)| name).collect());
            *self.ours.lock().unwrap_or_else(PoisonError::into_inner) = Some(module);
            return self.llvm.codegen_crate(tcx);
        }
        // rustc does not ask for more code if it gets this type.
        Box::new(CompiledModules { modules: vec![module], allocator_module: None })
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
        old: Option<&mut IncrCompSession>,
    ) -> Box<dyn Any> {
        let mut done = self.llvm.join_codegen(ongoing, session, old);
        // This type says that no optimization between modules follows, which only optimized builds want.
        if let Some(all) = done.downcast_mut::<CompiledModules>() {
            all.modules.extend(self.ours.lock().unwrap_or_else(PoisonError::into_inner).take());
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
