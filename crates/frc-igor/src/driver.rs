//! Lets others look on while rustc expands and resolves the crate.
//!
//! rustc keeps most of what happens there to itself. So this module takes the place of the driver around rustc's expander,
//! which is small and made of public parts, and stands between the expander and the resolver. That is after
//! `configure_and_expand` in `rustc_interface/src/passes.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::cell::RefCell;
use std::sync::Arc;
use std::time::{Duration, Instant};

use rustc_ast::{self as ast, NodeId};
use rustc_data_structures::steal::Steal;
use rustc_data_structures::sync::WorkerLocal;
use rustc_errors::BufferedEarlyLint;
use rustc_expand::base::{
    DeriveResolution, ExtCtxt, Indeterminate, LintStoreExpand, ResolverExpand, SyntaxExtension, SyntaxExtensionKind,
};
use rustc_expand::expand::{AstFragment, ExpansionConfig, Invocation};
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId};
use rustc_lint::{EarlyCheckNode, LintStore};
use rustc_lint_defs::RegisteredTools;
use rustc_metadata::creader::CStore;
use rustc_middle::middle::resolve::{ResolverAstLowering, ResolverGlobalCtxt};
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;
use rustc_resolve::Resolver;
use rustc_session::Session;
use rustc_span::hygiene::{AstPass, LocalExpnId};
use rustc_span::{Ident, Span, Symbol};
use rustc_structures::CrateType;

use crate::{expand, phases, resolve};

pub fn install(providers: &mut Providers) {
    providers.queries.resolver_for_lowering_raw = resolver_for_lowering;
}

/// What a macro call calls, or that this is not known yet.
pub type Found = Result<Arc<SyntaxExtension>, Indeterminate>;

/// What the expander asks of the resolver.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Part {
    /// To take in a piece of the crate. rustc also makes its definitions then, and compiles its macros.
    Walk,
    Imports,
    /// Which macro a call or a derive means. rustc also loads the macro then.
    Calls,
}

/// Looks on. Each function is called when rustc's resolver has done the same.
pub trait Observer {
    /// How long the resolver has just taken for something.
    fn spent(&mut self, _part: Part, _time: Duration) {}
    /// Says what the expander is to use in place of `found`.
    fn resolved(&mut self, _call: &Invocation, _root: LocalExpnId, _force: bool, found: Found) -> Found {
        found
    }
    /// Before the resolver sees a piece of the crate.
    fn coming(&mut self, _fragment: &AstFragment) {}
    /// Afterwards.
    fn collected(&mut self, _expansion: LocalExpnId, _fragment: &AstFragment) {}
    fn imported(&mut self) {}
    /// `paths` are those in `#[derive(…)]`, if they are asked for the first time.
    fn derived(&mut self, _call: LocalExpnId, _force: bool, _paths: Option<Vec<ast::Path>>, _is_known: bool) {}
    fn accessible(&mut self, _call: LocalExpnId, _path: &ast::Path, _in_macros: bool, _found: Option<bool>) {}
    /// A macro that the compiler itself expands.
    fn registered(&mut self, _name: Symbol, _extension: &SyntaxExtensionKind) {}
    /// The compiler starts to add something to the crate, as if it stood in `module` or in no module.
    fn added(&mut self, _expansion: LocalExpnId, _module: Option<NodeId>) {}
    /// The whole crate is expanded. This is the last moment at which other crates can be loaded.
    fn finish(&mut self, _krate: &ast::Crate) {}
    fn compare(&mut self, _all: &ResolverGlobalCtxt, _nodes: &ResolverAstLowering<'_>) {}
}

/// Stands in for rustc's own function of nearly the same name, and does the same with a [`Watcher`] in between.
fn resolver_for_lowering<'tcx>(
    tcx: TyCtxt<'tcx>,
    (): (),
) -> (&'tcx Steal<ResolverAstLowering<'tcx>>, &'tcx Steal<ast::Crate>, &'tcx ResolverGlobalCtxt) {
    let arenas = WorkerLocal::new(|_| Resolver::arenas());
    let _ = tcx.registered_attr_tools(());
    let _ = tcx.registered_lint_tools(());
    let (krate, attributes) = tcx.crate_for_resolver(()).steal();
    let resolver = Resolver::new(tcx, &attributes, krate.spans.inner_span, krate.spans.inject_use_span, &arenas);
    let mut observers: Vec<Box<dyn Observer + 'tcx>> = Vec::new();
    if phases().macros {
        observers.push(Box::new(expand::Macros::new(tcx)));
    }
    if phases().resolve {
        observers.push(Box::new(resolve::Resolve::new(tcx, &attributes)));
    }
    let mut watcher = Watcher { inner: resolver, observers };
    let krate = expand(tcx, krate, &attributes, &mut watcher);
    let Watcher { inner: resolver, mut observers } = watcher;
    tcx.untracked().freeze_cstore();
    let outputs = resolver.into_outputs();
    observers.iter_mut().for_each(|observer| observer.compare(&outputs.global_ctxt, &outputs.ast_lowering));
    (
        tcx.arena.alloc(Steal::new(outputs.ast_lowering)),
        tcx.arena.alloc(Steal::new(krate)),
        tcx.arena.alloc(outputs.global_ctxt),
    )
}

/// `configure_and_expand` without the errors about the types of a crate, which have nothing to do with macros.
fn expand<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut krate: ast::Crate,
    attributes: &[ast::Attribute],
    watcher: &mut Watcher<'_, 'tcx>,
) -> ast::Crate {
    let (sess, features) = (tcx.sess, tcx.features());
    let lints = rustc_lint::unerased_lint_store(sess);
    let crate_name = tcx.crate_name(LOCAL_CRATE);
    let node = EarlyCheckNode::CrateRoot(&krate, attributes);
    rustc_lint::check_ast_node(sess, features, true, lints, tcx.registered_lint_tools(()), None, node);
    rustc_builtin_macros::register_builtin_macros(watcher);
    let imports =
        rustc_builtin_macros::standard_library_imports::inject(&mut krate, attributes, watcher, sess, features);

    let config = ExpansionConfig {
        crate_name,
        features,
        recursion_limit: tcx.recursion_limit(),
        trace_mac: sess.opts.unstable_opts.trace_macros,
        should_test: sess.is_test_crate(),
        span_debug: sess.opts.unstable_opts.span_debug,
        proc_macro_backtrace: sess.opts.unstable_opts.proc_macro_backtrace,
    };
    let lints = Lints(lints);
    let mut ecx = ExtCtxt::new(sess, config, watcher, Some(&lints));
    ecx.num_standard_library_imports = imports;
    krate = ecx.monotonic_expander().expand_crate(krate);
    if ecx.nb_macro_errors > 0 || ecx.reduced_recursion_limit.is_some() {
        sess.dcx().abort_if_errors();
    }
    sess.psess.buffered_lints.with_lock(|lints: &mut Option<Vec<BufferedEarlyLint>>| {
        lints.as_mut().expect("they are taken later").append(&mut ecx.buffered_early_lint);
    });
    ecx.resolver.check_unused_macros();

    rustc_builtin_macros::test_harness::inject(&mut krate, sess, features, watcher);
    let has_macros = rustc_ast_passes::ast_validation::check_crate(
        sess,
        features,
        &krate,
        tcx.is_sdylib_interface_build(),
        watcher.inner.lint_buffer(),
    );
    let is_macro_crate = tcx.crate_types().contains(&CrateType::ProcMacro);
    rustc_builtin_macros::proc_macro_harness::inject(
        &mut krate,
        sess,
        features,
        watcher,
        is_macro_crate,
        has_macros,
        sess.is_test_crate(),
        sess.dcx(),
    );
    watcher.tell(|observer| observer.finish(&krate));
    watcher.inner.resolve_crate(&krate);
    CStore::from_tcx(tcx).report_session_incompatibilities(tcx, &krate);
    krate
}

struct Lints<'a>(&'a LintStore);

impl LintStoreExpand for Lints<'_> {
    fn pre_expansion_lint(
        &self,
        sess: &Session,
        features: &rustc_feature::Features,
        tools: &RegisteredTools,
        attributes: &[ast::Attribute],
        items: &[Box<ast::Item>],
        _: Symbol,
    ) {
        rustc_lint::check_ast_node(
            sess,
            features,
            true,
            self.0,
            tools,
            None,
            EarlyCheckNode::LoadedMod(attributes, items),
        );
    }
}

/// Stands between rustc's expander and its resolver.
struct Watcher<'ra, 'tcx> {
    inner: Resolver<'ra, 'tcx>,
    observers: Vec<Box<dyn Observer + 'tcx>>,
}

impl Watcher<'_, '_> {
    fn tell(&mut self, tell: impl FnMut(&mut Box<dyn Observer + '_>)) {
        self.observers.iter_mut().for_each(tell);
    }
}

impl<'ra, 'tcx> Watcher<'ra, 'tcx> {
    fn ask<T>(&mut self, part: Part, ask: impl FnOnce(&mut Resolver<'ra, 'tcx>) -> T) -> T {
        let start = Instant::now();
        let found = ask(&mut self.inner);
        let time = start.elapsed();
        self.tell(|observer| observer.spent(part, time));
        found
    }
}

impl ResolverExpand for Watcher<'_, '_> {
    fn resolve_macro_invocation(&mut self, call: &Invocation, root: LocalExpnId, force: bool) -> Found {
        let found = self.ask(Part::Calls, |resolver| resolver.resolve_macro_invocation(call, root, force));
        self.observers.iter_mut().fold(found, |found, observer| observer.resolved(call, root, force, found))
    }

    fn visit_ast_fragment_with_placeholders(&mut self, expansion: LocalExpnId, fragment: &AstFragment) {
        self.tell(|observer| observer.coming(fragment));
        self.ask(Part::Walk, |resolver| resolver.visit_ast_fragment_with_placeholders(expansion, fragment));
        self.tell(|observer| observer.collected(expansion, fragment));
    }

    fn resolve_imports(&mut self) {
        self.ask(Part::Imports, ResolverExpand::resolve_imports);
        self.tell(|observer| observer.imported());
    }

    fn resolve_derives(
        &mut self,
        call: LocalExpnId,
        force: bool,
        derives: &dyn Fn() -> Vec<DeriveResolution>,
    ) -> Result<(), Indeterminate> {
        // To make the list a second time could give the same errors again.
        let paths = RefCell::new(None);
        let derives = || {
            let made = derives();
            *paths.borrow_mut() = Some(made.iter().map(|derive| derive.path.clone()).collect::<Vec<_>>());
            made
        };
        let found = self.ask(Part::Calls, |resolver| resolver.resolve_derives(call, force, &derives));
        let paths = paths.into_inner();
        self.tell(|observer| observer.derived(call, force, paths.clone(), found.is_ok()));
        found
    }

    fn cfg_accessible(&mut self, call: LocalExpnId, path: &ast::Path) -> Result<bool, Indeterminate> {
        let found = self.ask(Part::Calls, |resolver| resolver.cfg_accessible(call, path));
        self.tell(|observer| observer.accessible(call, path, false, found.as_ref().ok().copied()));
        found
    }

    fn macro_accessible(&mut self, call: LocalExpnId, path: &ast::Path) -> Result<bool, Indeterminate> {
        let found = self.ask(Part::Calls, |resolver| resolver.macro_accessible(call, path));
        self.tell(|observer| observer.accessible(call, path, true, found.as_ref().ok().copied()));
        found
    }

    fn expansion_for_ast_pass(
        &mut self,
        call_site: Span,
        pass: AstPass,
        features: &[Symbol],
        module: Option<NodeId>,
    ) -> LocalExpnId {
        let made = self.inner.expansion_for_ast_pass(call_site, pass, features, module);
        self.tell(|observer| observer.added(made, module));
        made
    }

    fn register_builtin_macro(&mut self, name: Symbol, extension: SyntaxExtensionKind) {
        self.tell(|observer| observer.registered(name, &extension));
        self.inner.register_builtin_macro(name, extension);
    }

    // The rest goes to the resolver as it is.

    fn next_node_id(&mut self) -> NodeId {
        self.inner.next_node_id()
    }

    fn invocation_parent(&self, id: LocalExpnId) -> LocalDefId {
        self.inner.invocation_parent(id)
    }

    fn resolve_dollar_crates(&self) {
        self.inner.resolve_dollar_crates();
    }

    fn record_macro_rule_usage(&mut self, id: NodeId, rule: usize) {
        self.inner.record_macro_rule_usage(id, rule);
    }

    fn check_unused_macros(&mut self) {
        self.inner.check_unused_macros();
    }

    fn has_derive_copy(&self, expansion: LocalExpnId) -> bool {
        self.inner.has_derive_copy(expansion)
    }

    fn has_derive_ord(&self, expansion: LocalExpnId) -> bool {
        self.inner.has_derive_ord(expansion)
    }

    fn take_derive_resolutions(&mut self, expansion: LocalExpnId) -> Option<Vec<DeriveResolution>> {
        self.inner.take_derive_resolutions(expansion)
    }

    fn get_proc_macro_quoted_span(&self, krate: CrateNum, id: usize) -> Span {
        self.inner.get_proc_macro_quoted_span(krate, id)
    }

    fn declare_proc_macro(&mut self, id: NodeId) {
        self.inner.declare_proc_macro(id);
    }

    fn append_stripped_cfg_item(&mut self, parent: NodeId, name: Ident, cfg: rustc_attr_ir::CfgEntry, span: Span) {
        self.inner.append_stripped_cfg_item(parent, name, cfg, span);
    }

    fn registered_attr_tools(&self) -> &RegisteredTools {
        self.inner.registered_attr_tools()
    }

    fn registered_lint_tools(&self) -> &RegisteredTools {
        self.inner.registered_lint_tools()
    }

    fn register_glob_delegation(&mut self, id: LocalExpnId) {
        self.inner.register_glob_delegation(id);
    }

    fn glob_delegation_suffixes(
        &self,
        of_trait: DefId,
        of_impl: LocalDefId,
        star: Span,
    ) -> Result<Vec<(Ident, Option<Ident>)>, Indeterminate> {
        self.inner.glob_delegation_suffixes(of_trait, of_impl, star)
    }

    fn insert_impl_trait_name(&mut self, id: NodeId, name: Symbol) {
        self.inner.insert_impl_trait_name(id, name);
    }

    fn mark_scope_with_compile_error(&mut self, parent: NodeId) {
        self.inner.mark_scope_with_compile_error(parent);
    }
}
