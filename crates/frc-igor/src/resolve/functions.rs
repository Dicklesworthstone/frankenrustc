//! Keeps what the functions of macro crates make, because Scalpel cannot call them yet.
//!
//! rustc parses the tokens at once and drops them. So whenever such a macro is resolved, the expander gets a stand-in, which
//! calls the function in the same way and writes down what comes back.

use rustc_ast as ast;
use rustc_ast::tokenstream::TokenStream;
use rustc_codegen_ssa::back::metadata::DefaultMetadataLoader;
use rustc_data_structures::fx::FxHashMap;
use rustc_errors::ErrorGuaranteed;
use rustc_expand::base::{
    Annotatable, AttrProcMacro, BangProcMacro, ExpandResult, ExtCtxt, MultiItemModifier, SyntaxExtension,
    SyntaxExtensionKind,
};
use rustc_expand::proc_macro::{DeriveProcMacro, expand_derive_macro};
use rustc_hir::def_id::{CrateNum, DefId};
use rustc_metadata::ProcMacroKind;
use rustc_middle::ty::TyCtxt;
use rustc_parse::parser::{AllowConstBlockItems, ForceCollect, Parser};
use rustc_span::Span;
use rustc_span::hygiene::LocalExpnId;
use std::sync::{Arc, Mutex, PoisonError};

/// What each call made. A call that failed is not there.
pub type Made = Arc<Mutex<FxHashMap<LocalExpnId, TokenStream>>>;

pub struct Functions<'tcx> {
    tcx: TyCtxt<'tcx>,
    pub made: Made,
    /// The macros and what stands in for them, by the address of the macro.
    known: FxHashMap<usize, (Arc<SyntaxExtension>, Option<Arc<SyntaxExtension>>)>,
    /// The derives of each crate with their names.
    derives: FxHashMap<CrateNum, FxHashMap<String, Arc<DeriveProcMacro>>>,
}

impl<'tcx> Functions<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Functions<'tcx> {
        Functions { tcx, made: Made::default(), known: FxHashMap::default(), derives: FxHashMap::default() }
    }

    /// What the expander is to use instead of this macro.
    pub fn stand_in(&mut self, original: Arc<SyntaxExtension>, def: Option<DefId>) -> Arc<SyntaxExtension> {
        let key = Arc::as_ptr(&original) as usize;
        if let Some((_, known)) = self.known.get(&key) {
            return known.clone().unwrap_or(original);
        }
        let made = self.make(&original, def).map(Arc::new);
        self.known.insert(key, (original.clone(), made.clone()));
        made.unwrap_or(original)
    }

    #[expect(clippy::arc_with_non_send_sync, reason = "rustc wants an `Arc` here, and expands on one thread")]
    fn make(&mut self, original: &Arc<SyntaxExtension>, def: Option<DefId>) -> Option<SyntaxExtension> {
        let made = self.made.clone();
        let kind = match &original.kind {
            SyntaxExtensionKind::Bang(_) => SyntaxExtensionKind::Bang(Arc::new(Keeper { of: original.clone(), made })),
            SyntaxExtensionKind::Attr(_) => SyntaxExtensionKind::Attr(Arc::new(Keeper { of: original.clone(), made })),
            SyntaxExtensionKind::Derive(_) => {
                let def = def.filter(|def| !def.is_local())?;
                let name = self.tcx.item_name(def);
                let of = self.derives(def.krate).get(name.as_str())?.clone();
                SyntaxExtensionKind::Derive(Arc::new(Keeper { of, made }))
            }
            _ => return None,
        };
        Some(SyntaxExtension {
            kind,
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

    fn derives(&mut self, krate: CrateNum) -> &FxHashMap<String, Arc<DeriveProcMacro>> {
        let Functions { tcx, derives, .. } = self;
        derives.entry(krate).or_insert_with(|| {
            let source = tcx.used_crate_source(krate);
            let path = source.dylib.as_ref().expect("a macro crate is a library that the compiler has loaded");
            let all = rustc_metadata::locator::get_proc_macros(path, &DefaultMetadataLoader, tcx.sess.cfg_version);
            let derives = all.expect("it was loaded before").into_iter().filter_map(|(client, kind)| match kind {
                ProcMacroKind::CustomDerive { trait_name, .. } => {
                    Some((trait_name, Arc::new(DeriveProcMacro { client })))
                }
                _ => None,
            });
            derives.collect()
        })
    }
}

struct Keeper<T> {
    of: T,
    made: Made,
}

impl<T> Keeper<T> {
    fn keep(&self, call: LocalExpnId, tokens: &TokenStream) {
        self.made.lock().unwrap_or_else(PoisonError::into_inner).insert(call, tokens.clone());
    }
}

impl BangProcMacro for Keeper<Arc<SyntaxExtension>> {
    fn expand(&self, ecx: &mut ExtCtxt<'_>, span: Span, input: TokenStream) -> Result<TokenStream, ErrorGuaranteed> {
        let SyntaxExtensionKind::Bang(original) = &self.of.kind else { unreachable!("it was made for one") };
        let call = ecx.current_expansion.id;
        let tokens = original.expand(ecx, span, input)?;
        self.keep(call, &tokens);
        Ok(tokens)
    }
}

impl AttrProcMacro for Keeper<Arc<SyntaxExtension>> {
    fn expand(
        &self,
        ecx: &mut ExtCtxt<'_>,
        span: Span,
        annotation: TokenStream,
        annotated: TokenStream,
    ) -> Result<TokenStream, ErrorGuaranteed> {
        self.expand_with_safety(ecx, ast::Safety::Default, span, annotation, annotated)
    }

    fn expand_with_safety(
        &self,
        ecx: &mut ExtCtxt<'_>,
        safety: ast::Safety,
        span: Span,
        annotation: TokenStream,
        annotated: TokenStream,
    ) -> Result<TokenStream, ErrorGuaranteed> {
        let SyntaxExtensionKind::Attr(original) = &self.of.kind else { unreachable!("it was made for one") };
        let call = ecx.current_expansion.id;
        let tokens = original.expand_with_safety(ecx, safety, span, annotation, annotated)?;
        self.keep(call, &tokens);
        Ok(tokens)
    }
}

/// After `DeriveProcMacro` in `rustc_expand/src/proc_macro.rs` at 6f5af70d5 (MIT or Apache-2.0), without its cache.
impl MultiItemModifier for Keeper<Arc<DeriveProcMacro>> {
    fn expand(
        &self,
        ecx: &mut ExtCtxt<'_>,
        span: Span,
        _: &ast::MetaItem,
        item: Annotatable,
        _: bool,
    ) -> ExpandResult<Vec<Annotatable>, Annotatable> {
        let is_statement = matches!(item, Annotatable::Stmt(_));
        let call = ecx.current_expansion.id;
        let Ok(tokens) = expand_derive_macro(call, item.to_tokens(), ecx, self.of.client) else {
            return ExpandResult::Ready(Vec::new());
        };
        self.keep(call, &tokens);
        let errors = ecx.dcx().err_count();
        let mut parser = Parser::new(&ecx.sess.psess, tokens, Some("proc-macro derive"));
        let mut items = Vec::new();
        let blocks = if is_statement { AllowConstBlockItems::No } else { AllowConstBlockItems::Yes };
        loop {
            match parser.parse_item(ForceCollect::No, blocks) {
                Ok(None) => break,
                Ok(Some(item)) if is_statement => items.push(Annotatable::Stmt(ecx.stmt_item(span, item))),
                Ok(Some(item)) => items.push(Annotatable::Item(item)),
                Err(error) => {
                    error.emit();
                    break;
                }
            }
        }
        if ecx.dcx().err_count() > errors {
            ecx.dcx().span_err(span, "proc-macro derive produced unparsable tokens");
        }
        ExpandResult::Ready(items)
    }
}
