//! frc's code generator in rustc's place: `FRC_IGOR_CODEGEN=1 RUSTC=frc-igor cargo build`.
//!
//! rustc checks the crate, decides which functions it needs, and links, all as usual. Between these steps Reflex turns the
//! crate's export, which stays in memory, into one object file. A crate that needs something Reflex does not have yet goes
//! to LLVM as a whole, and `FRC_IGOR_TIME` prints the reason. See [`beyond_reflex`] for the list.

use std::any::Any;
use std::time::Instant;

use frc_export::Export;
use frc_reflex::program::Program;
use rustc_codegen_ssa::traits::CodegenBackend;
use rustc_codegen_ssa::{CompiledModule, CompiledModules, CrateInfo, ModuleKind, TargetConfig};
use rustc_metadata::EncodedMetadata;
use rustc_metadata::creader::MetadataLoaderDyn;
use rustc_middle::dep_graph::IncrCompSession;
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::TyCtxt;
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_middle::util::Providers;
use rustc_session::config::{DebugInfo, InstrumentCoverage, OptLevel, OutputFilenames, PrintRequest};
use rustc_session::output::OutputType;
use rustc_session::{CodegenBackendInit, EarlyDiagCtxt, EarlySession, Session};
use rustc_span::def_id::LOCAL_CRATE;
use rustc_structures::CrateType;
use rustc_target::spec::{Env, Os, PanicStrategy};

use crate::Phases;

pub fn wanted() -> bool {
    std::env::var_os("FRC_IGOR_CODEGEN").is_some()
}

pub fn make(session: &EarlySession) -> Box<dyn CodegenBackend> {
    let early = EarlyDiagCtxt::new(session.opts.error_format);
    let llvm = rustc_interface::util::get_codegen_backend(&early, &session.opts.sysroot, None, &session.target);
    Box::new(Backend { llvm })
}

struct Backend {
    llvm: Box<dyn CodegenBackend>,
}

/// Why this crate needs LLVM, as far as that shows before any code is generated.
fn beyond_reflex(tcx: TyCtxt<'_>) -> Option<&'static str> {
    let session = tcx.sess;
    let (options, target) = (&session.opts, &session.target);
    let has_asm = || {
        let units = tcx.collect_and_partition_mono_items(()).codegen_units;
        units.iter().any(|unit| unit.items().keys().any(|item| matches!(item, MonoItem::GlobalAsm(_))))
    };
    let is_usual = |kind: &OutputType| matches!(kind, OutputType::Exe | OutputType::Metadata | OutputType::DepInfo);
    let reasons = [
        (session.panic_strategy() != PanicStrategy::Abort, "a panic has to unwind"),
        (options.debuginfo != DebugInfo::None, "debug information"),
        (options.optimize != OptLevel::No, "optimization"),
        (target.os != Os::Linux || target.env != Env::Gnu, "another target"),
        (!options.output_types.keys().all(is_usual), "other outputs than a library or program"),
        (options.cg.instrument_coverage != InstrumentCoverage::No, "coverage"),
        (!session.sanitizers().is_empty(), "a sanitizer"),
    ];
    let first = reasons.iter().find(|(applies, _)| *applies).map(|(_, why)| *why);
    first.or_else(|| has_asm().then_some("global assembly"))
}

/// The code of the whole crate, and how many functions it has.
fn code(tcx: TyCtxt<'_>) -> Result<(Vec<u8>, usize), String> {
    if let Some(why) = beyond_reflex(tcx) {
        return Err(why.into());
    }
    let runtime = Phases { runtime: true, ..Phases::default() };
    let export = with_no_trimmed_paths!(crate::export(tcx, runtime));
    let program = Export::open(&export).and_then(Program::new).map_err(|fault| fault.to_string())?;
    let (text, object) = frc_reflex::object(&program)?;
    match text.skipped.first() {
        Some((_, why)) => Err(format!("{} functions, one of them for {}", text.skipped.len(), why.0)),
        None => Ok((object, text.functions.len())),
    }
}

impl CodegenBackend for Backend {
    fn codegen_crate(&self, tcx: TyCtxt<'_>) -> Box<dyn Any> {
        let start = Instant::now();
        let made = code(tcx);
        if std::env::var_os("FRC_IGOR_TIME").is_some() {
            let name = tcx.crate_name(LOCAL_CRATE);
            match &made {
                Ok((_, count)) => eprintln!("igor: {name} reflex {count} functions {} us", start.elapsed().as_micros()),
                Err(why) => eprintln!("igor: {name} llvm because of {why}"),
            }
        }
        // rustc reports what the collector found wrong when LLVM starts.
        let Ok((object, _)) = made else { return self.llvm.codegen_crate(tcx) };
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
        self.llvm.join_codegen(ongoing, session, old)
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
