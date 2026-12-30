//! What the crate's `macro_rules!` macros expand to, call by call, in rustc and in Scalpel (`SCL.03`).
//!
//! rustc keeps the tokens that a macro makes to itself. So this module takes the place of the driver around rustc's
//! expander, which is small and made of public parts (`configure_and_expand` in `rustc_interface/src/passes.rs` at
//! 6f5af70d5, MIT or Apache-2.0), and stands between the expander and the resolver. Whenever a macro is resolved, the
//! expander gets a [`Recorder`] in its place. This one has a second macro with the same rules, but with
//! `__capture! { number { … } }` around what each rule makes. Read as an item, that is a call whose input is what the rule
//! made, token by token with places and hygiene, because rustc itself does not look into the input of a call.

use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use rustc_ast::token::{Delimiter, IdentKind, LitKind, Token, TokenKind};
use rustc_ast::tokenstream::{DelimSpacing, DelimSpan, Spacing, TokenStream, TokenTree};
use rustc_ast::visit::{self, Visitor};
use rustc_ast::{self as ast, NodeId};
use rustc_data_structures::fx::FxHashMap;
use rustc_data_structures::steal::Steal;
use rustc_data_structures::sync::WorkerLocal;
use rustc_errors::BufferedEarlyLint;
use rustc_expand::base::{
    DeriveResolution, ExpandResult, ExtCtxt, Indeterminate, LintStoreExpand, MacroExpanderResult, ResolverExpand,
    SyntaxExtension, SyntaxExtensionKind, TTMacroExpander,
};
use rustc_expand::expand::{AstFragment, ExpansionConfig, Invocation};
use rustc_hir::def::MacroKinds;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId};
use rustc_lint::{EarlyCheckNode, LintStore};
use rustc_lint_defs::RegisteredTools;
use rustc_metadata::creader::{CStore, LoadedMacro};
use rustc_middle::middle::resolve::{ResolverAstLowering, ResolverGlobalCtxt};
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;
use rustc_resolve::Resolver;
use rustc_session::Session;
use rustc_span::hygiene::{AstPass, LocalExpnId};
use rustc_span::{DUMMY_SP, Ident, Span, Symbol, sym};
use rustc_structures::CrateType;

pub fn install(providers: &mut Providers) {
    providers.queries.resolver_for_lowering_raw = resolver_for_lowering;
}

/// What was seen of the crate so far.
static SEEN: Mutex<Option<Seen>> = Mutex::new(None);

#[derive(Default)]
struct Seen {
    calls: u64,
    failed: u64,
    unknown: FxHashMap<&'static str, u64>,
    spent: Duration,
    tokens: [u64; 2],
}

fn with_seen<T>(part: impl FnOnce(&mut Seen) -> T) -> T {
    part(SEEN.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert_default())
}

/// What the file says about the crate: numbers on the first line, then a line for each finding.
pub fn text(crate_name: &str) -> String {
    with_seen(|seen| {
        let mut text = format!(
            "{crate_name}\tcalls {}\tfailed {}\ttokens in {}\ttokens out {}\tns {}",
            seen.calls,
            seen.failed,
            seen.tokens[0],
            seen.tokens[1],
            seen.spent.as_nanos(),
        );
        for (why, count) in &seen.unknown {
            text += &format!("\tunknown: {why} {count}");
        }
        text + "\n"
    })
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
    let mut resolver = Resolver::new(tcx, &attributes, krate.spans.inner_span, krate.spans.inject_use_span, &arenas);
    let krate = expand(tcx, krate, &attributes, &mut resolver);
    tcx.untracked().freeze_cstore();
    let outputs = resolver.into_outputs();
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
    resolver: &mut Resolver<'_, 'tcx>,
) -> ast::Crate {
    let (sess, features) = (tcx.sess, tcx.features());
    let lints = rustc_lint::unerased_lint_store(sess);
    let crate_name = tcx.crate_name(LOCAL_CRATE);
    let node = EarlyCheckNode::CrateRoot(&krate, attributes);
    rustc_lint::check_ast_node(sess, features, true, lints, tcx.registered_lint_tools(()), None, node);
    rustc_builtin_macros::register_builtin_macros(resolver);
    let imports =
        rustc_builtin_macros::standard_library_imports::inject(&mut krate, attributes, resolver, sess, features);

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
    let mut watcher = Watcher { tcx, inner: resolver, local: FxHashMap::default(), recorders: FxHashMap::default() };
    let mut ecx = ExtCtxt::new(sess, config, &mut watcher, Some(&lints));
    ecx.num_standard_library_imports = imports;
    krate = ecx.monotonic_expander().expand_crate(krate);
    if ecx.nb_macro_errors > 0 || ecx.reduced_recursion_limit.is_some() {
        sess.dcx().abort_if_errors();
    }
    sess.psess.buffered_lints.with_lock(|lints: &mut Option<Vec<BufferedEarlyLint>>| {
        lints.as_mut().expect("they are taken later").append(&mut ecx.buffered_early_lint);
    });
    ecx.resolver.check_unused_macros();

    rustc_builtin_macros::test_harness::inject(&mut krate, sess, features, resolver);
    let has_macros = rustc_ast_passes::ast_validation::check_crate(
        sess,
        features,
        &krate,
        tcx.is_sdylib_interface_build(),
        resolver.lint_buffer(),
    );
    let is_macro_crate = tcx.crate_types().contains(&CrateType::ProcMacro);
    rustc_builtin_macros::proc_macro_harness::inject(
        &mut krate,
        sess,
        features,
        resolver,
        is_macro_crate,
        has_macros,
        sess.is_test_crate(),
        sess.dcx(),
    );
    resolver.resolve_crate(&krate);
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
struct Watcher<'r, 'ra, 'tcx> {
    tcx: TyCtxt<'tcx>,
    inner: &'r mut Resolver<'ra, 'tcx>,
    /// The macros defined in this crate, by the place of the definition. `None` if two of them share it: a macro can make
    /// more than one with a repetition.
    local: FxHashMap<(Span, Symbol), Option<ast::MacroDef>>,
    /// By the address of the extension that they stand for, which they keep alive.
    recorders: FxHashMap<usize, Option<Arc<SyntaxExtension>>>,
}

/// Collects the definitions of macros in a piece of a crate.
struct Finder<'w> {
    found: &'w mut FxHashMap<(Span, Symbol), Option<ast::MacroDef>>,
}

impl<'ast> Visitor<'ast> for Finder<'_> {
    fn visit_item(&mut self, item: &'ast ast::Item) {
        if let ast::ItemKind::MacroDef(name, definition) = &item.kind {
            let key = (item.span, name.name);
            let is_new = !self.found.contains_key(&key);
            self.found.insert(key, is_new.then(|| definition.clone()));
        }
        visit::walk_item(self, item);
    }
}

impl Watcher<'_, '_, '_> {
    fn find_definitions(&mut self, walk: impl FnOnce(&mut Finder<'_>)) {
        walk(&mut Finder { found: &mut self.local });
    }

    /// What the expander is to use instead of this macro, if it has rules.
    fn recorder(&mut self, original: Arc<SyntaxExtension>, def: Option<DefId>) -> Arc<SyntaxExtension> {
        let key = Arc::as_ptr(&original) as usize;
        if let Some(known) = self.recorders.get(&key) {
            return known.clone().unwrap_or(original);
        }
        let made = self.make_recorder(&original, def);
        if let Err(why) = &made
            && !why.is_empty()
        {
            with_seen(|seen| *seen.unknown.entry(why).or_default() += 1);
        }
        let recorder = made.ok().map(Arc::new);
        self.recorders.insert(key, recorder.clone());
        recorder.unwrap_or(original)
    }

    fn make_recorder(
        &self,
        original: &Arc<SyntaxExtension>,
        def: Option<DefId>,
    ) -> Result<SyntaxExtension, &'static str> {
        let SyntaxExtensionKind::MacroRules(rules) = &original.kind else { return Err("") };
        if rules.kinds() != MacroKinds::BANG {
            return Err("rules for attributes");
        }
        let def = def.ok_or("without a definition")?;
        let (name, definition, attributes) = if def.is_local() {
            let name = self.tcx.item_name(def);
            let found = self.local.get(&(original.span, name)).ok_or("definition not seen")?;
            let definition = found.clone().ok_or("definitions at one place")?;
            (Ident::new(name, DUMMY_SP), definition, Vec::new())
        } else {
            match CStore::from_tcx(self.tcx).load_macro_untracked(self.tcx, def) {
                LoadedMacro::MacroDef { def, ident, attrs, .. } => (ident, def, attrs),
                LoadedMacro::ProcMacro(_) => return Err("no rules"),
            }
        };
        let capture = rustc_expand::compile_declarative_macro(
            self.tcx.sess,
            self.tcx.features(),
            &capturing(&definition),
            name,
            &attributes,
            original.span,
            ast::DUMMY_NODE_ID,
            original.edition,
        );
        let SyntaxExtensionKind::MacroRules(_) = capture.kind else { return Err("not taken again") };
        let recorder = Recorder { original: original.clone(), capture };
        Ok(SyntaxExtension {
            kind: SyntaxExtensionKind::AstBang(Arc::new(recorder)),
            span: original.span,
            allow_internal_unstable: original.allow_internal_unstable.clone(),
            stability: original.stability,
            deprecation: original.deprecation,
            helper_attrs: original.helper_attrs.clone(),
            edition: original.edition,
            builtin_name: original.builtin_name,
            allow_internal_unsafe: original.allow_internal_unsafe,
            local_inner_macros: original.local_inner_macros,
            collapse_debuginfo: original.collapse_debuginfo,
            diagnostic_opaque: original.diagnostic_opaque,
        })
    }
}

/// The same rules, with `__capture! { number { … } }` around what each of them makes.
fn capturing(definition: &ast::MacroDef) -> ast::MacroDef {
    let mut trees: Vec<TokenTree> = Vec::new();
    let mut rules = 0;
    for tree in definition.body.tokens.iter() {
        let is_made = matches!(trees.last(), Some(TokenTree::Token(token, _)) if token.kind == TokenKind::FatArrow);
        let TokenTree::Delimited(place, ..) = tree else {
            trees.push(tree.clone());
            continue;
        };
        if !is_made {
            trees.push(tree.clone());
            continue;
        }
        let span = place.open;
        let one = |kind| TokenTree::Token(Token::new(kind, span), Spacing::Alone);
        let group = |trees| {
            let (place, spacing) = (DelimSpan::from_single(span), DelimSpacing::new(Spacing::Alone, Spacing::Alone));
            TokenTree::Delimited(place, spacing, Delimiter::Brace, TokenStream::new(trees))
        };
        let number = TokenKind::lit(LitKind::Integer, sym::integer(rules), None);
        rules += 1;
        let name = TokenKind::Ident(Symbol::intern("__capture"), IdentKind::Normal);
        let input = group(vec![one(number), tree.clone()]);
        trees.push(group(vec![one(name), one(TokenKind::Bang), input]));
    }
    let mut definition = definition.clone();
    definition.body.tokens = TokenStream::new(trees);
    definition
}

/// Stands in for one macro.
struct Recorder {
    original: Arc<SyntaxExtension>,
    capture: SyntaxExtension,
}

/// What a rule made of a call.
struct Made {
    rule: usize,
    tokens: TokenStream,
}

impl Recorder {
    fn capture(&self, ecx: &mut ExtCtxt<'_>, span: Span, input: TokenStream) -> Option<Made> {
        let expander = self.capture.kind.as_ast_bang().expect("it was made with such rules");
        let ExpandResult::Ready(result) = expander.expand(ecx, span, input) else { return None };
        let items = result.make_items()?;
        let [item] = &items[..] else { return None };
        let ast::ItemKind::MacCall(call) = &item.kind else { return None };
        let mut trees = call.args.tokens.iter();
        let (Some(TokenTree::Token(number, _)), Some(TokenTree::Delimited(_, _, _, tokens))) =
            (trees.next(), trees.next())
        else {
            return None;
        };
        let TokenKind::Literal(number) = number.kind else { return None };
        Some(Made { rule: number.symbol.as_str().parse().ok()?, tokens: tokens.clone() })
    }
}

impl TTMacroExpander for Recorder {
    fn expand<'cx, 'a: 'cx>(
        &'a self,
        ecx: &'cx mut ExtCtxt<'_>,
        span: Span,
        input: TokenStream,
    ) -> MacroExpanderResult<'cx> {
        let made = self.capture(ecx, span, input.clone());
        let expander = self.original.kind.as_ast_bang().expect("it has such rules");
        let start = Instant::now();
        let result = expander.expand(ecx, span, input.clone());
        let spent = start.elapsed();
        with_seen(|seen| {
            seen.calls += 1;
            seen.failed += u64::from(made.is_none());
            seen.spent += spent;
            seen.tokens[0] += count(&input);
            seen.tokens[1] += made.as_ref().map_or(0, |made| count(&made.tokens));
            _ = made.as_ref().map(|made| made.rule);
        });
        result
    }
}

fn count(tokens: &TokenStream) -> u64 {
    tokens
        .iter()
        .map(|tree| match tree {
            TokenTree::Token(..) => 1,
            TokenTree::Delimited(_, _, _, inner) => 2 + count(inner),
        })
        .sum()
}

impl ResolverExpand for Watcher<'_, '_, '_> {
    fn resolve_macro_invocation(
        &mut self,
        invocation: &Invocation,
        root: LocalExpnId,
        force: bool,
    ) -> Result<Arc<SyntaxExtension>, Indeterminate> {
        let original = self.inner.resolve_macro_invocation(invocation, root, force)?;
        let def = invocation.expansion_data.id.expn_data().macro_def_id;
        Ok(self.recorder(original, def))
    }

    fn visit_ast_fragment_with_placeholders(&mut self, expansion: LocalExpnId, fragment: &AstFragment) {
        self.find_definitions(|finder| fragment.visit_with(finder));
        self.inner.visit_ast_fragment_with_placeholders(expansion, fragment);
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

    fn register_builtin_macro(&mut self, name: Symbol, extension: SyntaxExtensionKind) {
        self.inner.register_builtin_macro(name, extension);
    }

    fn expansion_for_ast_pass(
        &mut self,
        call_site: Span,
        pass: AstPass,
        features: &[Symbol],
        parent_module: Option<NodeId>,
    ) -> LocalExpnId {
        self.inner.expansion_for_ast_pass(call_site, pass, features, parent_module)
    }

    fn resolve_imports(&mut self) {
        ResolverExpand::resolve_imports(self.inner);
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

    fn resolve_derives(
        &mut self,
        expansion: LocalExpnId,
        force: bool,
        paths: &dyn Fn() -> Vec<DeriveResolution>,
    ) -> Result<(), Indeterminate> {
        self.inner.resolve_derives(expansion, force, paths)
    }

    fn take_derive_resolutions(&mut self, expansion: LocalExpnId) -> Option<Vec<DeriveResolution>> {
        self.inner.take_derive_resolutions(expansion)
    }

    fn cfg_accessible(&mut self, expansion: LocalExpnId, path: &ast::Path) -> Result<bool, Indeterminate> {
        self.inner.cfg_accessible(expansion, path)
    }

    fn macro_accessible(&mut self, expansion: LocalExpnId, path: &ast::Path) -> Result<bool, Indeterminate> {
        self.inner.macro_accessible(expansion, path)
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
