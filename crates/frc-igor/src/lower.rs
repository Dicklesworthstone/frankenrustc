//! Turns rustc's types, constants, spans and bodies into records of the export.
//!
//! Matches name every variant. When the pin moves, whatever rustc added or renamed is a compile error here.
//!
//! Nothing in this file may start a query that could need a body. Bodies that rustc is about to consume are converted
//! inside a query of rustc's own (see `main.rs`), where a second query could wait for the first. Whatever needs one,
//! such as the path of an item, is only noted here and looked up in `collect.rs`.

use std::collections::BTreeMap;

use frc_export as x;
use frc_export::{ConstId, DefId as XDef, FileId, LinkSlot, Local as XLocal, SpanId, StrId, TyId, TySlot};
use rustc_attr_ir::LangItem;
use rustc_data_structures::fx::{FxHashMap, FxIndexSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{self, interpret};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_session::config::DebugInfo;
use rustc_span::{FileName, RemapPathScopeComponents, Span, Symbol, hygiene};

/// The tables of the file under construction, with what has been written already.
#[derive(Default)]
pub struct Tables {
    pub out: x::Builder,
    strings: FxHashMap<String, StrId>,
    symbols: FxHashMap<Symbol, StrId>,
    spans: FxHashMap<Span, SpanId>,
    files: FxHashMap<u32, FileId>,
    /// By the address of the interned type, which is stable while the compiler runs.
    types: FxHashMap<usize, TyId>,
    consts: FxHashMap<x::Const, ConstId>,
    /// Items, structs and constant memory mentioned so far. Position is identifier.
    pub defs: FxIndexSet<DefId>,
    pub adts: FxIndexSet<DefId>,
    pub allocs: FxIndexSet<interpret::AllocId>,
    pub omitted: BTreeMap<&'static str, u32>,
}

impl Tables {
    pub fn omit(&mut self, what: &'static str, places: usize) {
        if places > 0 {
            *self.omitted.entry(what).or_default() += places as u32;
        }
    }

    pub fn str(&mut self, text: &str) -> StrId {
        if let Some(&id) = self.strings.get(text) {
            return id;
        }
        let id = self.out.push_str(text);
        self.strings.insert(text.to_owned(), id);
        id
    }

    pub fn symbol(&mut self, symbol: Symbol) -> StrId {
        if let Some(&id) = self.symbols.get(&symbol) {
            return id;
        }
        let id = self.str(symbol.as_str());
        self.symbols.insert(symbol, id);
        id
    }

    fn debug(&mut self, value: impl std::fmt::Debug) -> StrId {
        self.str(&format!("{value:?}"))
    }

    pub fn def(&mut self, def: DefId) -> XDef {
        XDef(self.defs.insert_full(def).0 as u32)
    }

    pub fn alloc(&mut self, id: interpret::AllocId) -> x::AllocId {
        x::AllocId(self.allocs.insert_full(id).0 as u32)
    }

    pub fn span(&mut self, tcx: TyCtxt<'_>, span: Span) -> SpanId {
        if let Some(&id) = self.spans.get(&span) {
            return id;
        }
        // Not `data_untracked`: what is made from this export has to be made again if the place moves.
        let data = span.data();
        let call_site = (!data.ctxt.is_root()).then(|| data.ctxt.outer_expn_data().call_site);
        let call_site = call_site.filter(|outer| *outer != span).map(|outer| self.span(tcx, outer));
        // Goes outwards by one step.
        let collapsed =
            !data.ctxt.is_root() && hygiene::walk_chain_collapsed(span, data.ctxt.outer_expn_data().call_site) != span;
        let record = if span.is_dummy() {
            x::Span { file: None, start: 0, end: 0, call_site, collapsed }
        } else {
            let file = tcx.sess.source_map().lookup_source_file(data.lo);
            let id = match self.files.get(&file.start_pos.0) {
                Some(&id) => id,
                None => {
                    let name = self.debug_free(&file.name);
                    let shown = self.shown(tcx, &file.name);
                    let hash = Some(self.str(&file.src_hash.to_string()));
                    let lines = file.lines().iter().map(|start| start.0).collect();
                    let id = FileId(self.out.push(&x::File { name, shown, hash, lines }));
                    self.files.insert(file.start_pos.0, id);
                    id
                }
            };
            let from_start = |at: rustc_span::BytePos| at.0.saturating_sub(file.start_pos.0);
            x::Span { file: Some(id), start: from_start(data.lo), end: from_start(data.hi), call_site, collapsed }
        };
        let id = SpanId(self.out.push(&record));
        self.spans.insert(span, id);
        id
    }

    /// The name of a file in debug information, relative to the folder in [`x::Debug`] if the file is there.
    fn shown(&mut self, tcx: TyCtxt<'_>, name: &FileName) -> StrId {
        let FileName::Real(name) = name else {
            return self.str(&name.display(RemapPathScopeComponents::DEBUGINFO).to_string());
        };
        let folder = tcx.sess.source_map().working_dir().path(RemapPathScopeComponents::DEBUGINFO);
        let (_, name) = name.embeddable_name(RemapPathScopeComponents::DEBUGINFO);
        self.str(&name.strip_prefix(folder).unwrap_or(name).to_string_lossy())
    }

    fn debug_free(&mut self, name: &FileName) -> StrId {
        self.str(&name.prefer_local_unconditionally().to_string())
    }

    pub fn region(&mut self, region: ty::Region<'_>) -> x::Region {
        match region.kind() {
            ty::ReErased => x::Region::Erased,
            ty::ReStatic => x::Region::Static,
            ty::ReEarlyParam(param) => x::Region::Param { index: param.index, name: self.symbol(param.name) },
            ty::ReBound(depth, bound) => x::Region::Bound { depth: binder_depth(depth), var: bound.var.as_u32() },
            other @ (ty::ReLateParam(_) | ty::ReVar(_) | ty::RePlaceholder(_) | ty::ReError(_)) => {
                x::Region::Other { text: self.debug(other) }
            }
        }
    }

    pub fn args(&mut self, args: ty::GenericArgs<'_>) -> Vec<x::Arg> {
        args.iter()
            .map(|arg| match arg.kind() {
                ty::GenericArgKind::Lifetime(region) => x::Arg::Region { region: self.region(region) },
                ty::GenericArgKind::Type(ty) => x::Arg::Type { ty: self.ty(ty) },
                ty::GenericArgKind::Const(value) => x::Arg::Const { value: self.ty_const(value, None) },
            })
            .collect()
    }

    fn tys(&mut self, tys: &[Ty<'_>]) -> Vec<TyId> {
        tys.iter().map(|ty| self.ty(*ty)).collect()
    }

    pub fn ty(&mut self, ty: Ty<'_>) -> TyId {
        let address = std::ptr::from_ref(ty.kind_ref()).addr();
        if let Some(&id) = self.types.get(&address) {
            return id;
        }
        let bytes = |bits: Option<u64>| bits.map(|bits| (bits / 8) as u32);
        let record = match ty.kind() {
            ty::Bool => x::Type::Bool,
            ty::Char => x::Type::Char,
            ty::Int(int) => bytes(int.bit_width()).map_or(x::Type::Isize, |bytes| x::Type::Int { bytes }),
            ty::Uint(int) => bytes(int.bit_width()).map_or(x::Type::Usize, |bytes| x::Type::Uint { bytes }),
            ty::Float(float) => x::Type::Float { bytes: (float.bit_width() / 8) as u32 },
            ty::Adt(adt, args) => {
                self.adts.insert(adt.did());
                x::Type::Adt { def: self.def(adt.did()), args: self.args(args) }
            }
            ty::Foreign(def) => x::Type::Foreign { def: self.def(def) },
            ty::Str => x::Type::Str,
            ty::Array(of, len) => x::Type::Array { of: self.ty(of), len: self.ty_const(len, None) },
            ty::Pat(of, pattern) => x::Type::Pattern { of: self.ty(of), pattern: self.pattern(pattern) },
            ty::Slice(of) => x::Type::Slice { of: self.ty(of) },
            ty::RawPtr(to, mutability) => x::Type::RawPtr { to: self.ty(to), mutable: mutability.is_mut() },
            ty::Ref(region, to, mutability) => {
                x::Type::Ref { region: self.region(region), to: self.ty(to), mutable: mutability.is_mut() }
            }
            ty::FnDef(def, args) => x::Type::FnDef { def: self.def(def), args: self.args(args.skip_binder()) },
            ty::FnPtr(tys, header) => {
                let tys = tys.skip_binder();
                x::Type::FnPtr {
                    sig: x::Signature {
                        inputs: self.tys(tys.inputs()),
                        output: self.ty(tys.output()),
                        abi: self.str(header.abi().as_str()),
                        unsafe_: header.safety().is_unsafe(),
                        variadic: header.c_variadic(),
                    },
                }
            }
            ty::UnsafeBinder(of) => x::Type::Binder { of: self.ty(of.skip_binder()) },
            ty::Dynamic(predicates, region) => {
                x::Type::Dyn { predicates: self.predicates(predicates), region: self.region(region) }
            }
            ty::Closure(def, args) => x::Type::Closure { def: self.def(def), args: self.args(args) },
            ty::CoroutineClosure(def, args) => x::Type::CoroutineClosure { def: self.def(def), args: self.args(args) },
            ty::Coroutine(def, args) => x::Type::Coroutine { def: self.def(def), args: self.args(args) },
            ty::CoroutineWitness(def, args) => x::Type::CoroutineWitness { def: self.def(def), args: self.args(args) },
            ty::Never => x::Type::Never,
            ty::Tuple(of) => x::Type::Tuple { of: self.tys(of) },
            ty::View(adt, args, _) => {
                let text = self.debug(ty);
                self.adts.insert(adt.did());
                let of = x::Type::Adt { def: self.def(adt.did()), args: self.args(args) };
                x::Type::View { of: TyId(self.out.push(&of)), text }
            }
            ty::Alias(_, alias) => {
                let (kind, def) = match alias.kind {
                    ty::AliasTyKind::Projection { def_id } => (x::AliasKind::Projection, def_id),
                    ty::AliasTyKind::Inherent { def_id } => (x::AliasKind::Inherent, def_id),
                    ty::AliasTyKind::Opaque { def_id } => (x::AliasKind::Opaque, def_id),
                    ty::AliasTyKind::Free { def_id } => (x::AliasKind::Free, def_id),
                };
                x::Type::Alias { kind, def: self.def(def), args: self.args(alias.args) }
            }
            ty::Param(param) => x::Type::Param { index: param.index, name: self.symbol(param.name) },
            ty::Bound(depth, bound) => x::Type::Bound { depth: binder_depth(depth), var: bound.var.as_u32() },
            ty::Placeholder(_) | ty::Infer(_) | ty::Error(_) => x::Type::Other { text: self.debug(ty) },
        };
        let id = TyId(self.out.push(&record));
        self.types.insert(address, id);
        id
    }

    fn pattern(&mut self, pattern: ty::Pattern<'_>) -> x::Pattern {
        match *pattern {
            ty::PatternKind::Range { start, end } => {
                x::Pattern::Range { start: self.ty_const(start, None), end: self.ty_const(end, None) }
            }
            ty::PatternKind::Or(of) => x::Pattern::Or { of: of.iter().map(|part| self.pattern(part)).collect() },
            ty::PatternKind::NotNull => x::Pattern::NotNull,
        }
    }

    pub fn predicates(&mut self, list: &ty::List<ty::PolyExistentialPredicate<'_>>) -> Vec<x::Predicate> {
        list.iter()
            .map(|predicate| match predicate.skip_binder() {
                ty::ExistentialPredicate::Trait(of) => {
                    x::Predicate::Trait { def: self.def(of.def_id), args: self.args(of.args) }
                }
                ty::ExistentialPredicate::Projection(of) => {
                    let (ty, value) = match of.term.kind() {
                        ty::TermKind::Ty(ty) => (Some(self.ty(ty)), None),
                        ty::TermKind::Const(value) => (None, Some(self.ty_const(value, None))),
                    };
                    x::Predicate::Projection { def: self.def(of.def_id), args: self.args(of.args), ty, value }
                }
                ty::ExistentialPredicate::AutoTrait(def) => x::Predicate::Auto { def: self.def(def) },
            })
            .collect()
    }

    pub fn intern_const(&mut self, record: x::Const) -> ConstId {
        if let Some(&id) = self.consts.get(&record) {
            return id;
        }
        let id = ConstId(self.out.push(&record));
        self.consts.insert(record, id);
        id
    }

    /// A constant of the type system. `ty` is its type, where the place says so.
    pub fn ty_const(&mut self, value: ty::Const<'_>, ty: Option<Ty<'_>>) -> ConstId {
        let of = ty;
        let value = match value.kind() {
            ty::ConstKind::Param(param) => x::ConstValue::Param { index: param.index, name: self.symbol(param.name) },
            ty::ConstKind::Value(value) => {
                let ty = value.ty;
                let record = x::Const { ty: Some(self.ty(ty)), value: self.valtree(value.valtree) };
                return self.intern_const(record);
            }
            ty::ConstKind::Alias(_, alias) => {
                let def = match alias.kind {
                    ty::AliasConstKind::Projection { def_id }
                    | ty::AliasConstKind::InherentSelf { def_id }
                    | ty::AliasConstKind::InherentImpl { def_id }
                    | ty::AliasConstKind::Free { def_id }
                    | ty::AliasConstKind::Anon { def_id } => def_id,
                };
                x::ConstValue::Unevaluated { def: self.def(def), args: self.args(alias.args), promoted: None }
            }
            ty::ConstKind::Error(_) => x::ConstValue::Failed,
            other @ (ty::ConstKind::Infer(_)
            | ty::ConstKind::Bound(..)
            | ty::ConstKind::Placeholder(_)
            | ty::ConstKind::Expr(_)) => x::ConstValue::Other { text: self.debug(other) },
        };
        let ty = of.map(|ty| self.ty(ty));
        self.intern_const(x::Const { ty, value })
    }

    fn valtree(&mut self, tree: ty::ValTree<'_>) -> x::ConstValue {
        match *tree {
            ty::ValTreeKind::Leaf(int) => bits(*int),
            ty::ValTreeKind::Branch(of) => {
                x::ConstValue::Tree { of: of.iter().map(|part| self.ty_const(part, None)).collect() }
            }
        }
    }

    /// A constant as a body mentions it.
    fn mir_const(&mut self, value: mir::Const<'_>) -> ConstId {
        match value {
            mir::Const::Ty(ty, value) => self.ty_const(value, Some(ty)),
            mir::Const::Unevaluated(of, ty) => {
                let value = x::ConstValue::Unevaluated {
                    def: self.def(of.def),
                    args: self.args(of.args),
                    promoted: of.promoted.map(|promoted| promoted.as_u32()),
                };
                let ty = Some(self.ty(ty));
                self.intern_const(x::Const { ty, value })
            }
            mir::Const::Val(value, ty) => self.value(value, ty),
        }
    }

    /// An evaluated constant.
    pub fn value(&mut self, value: mir::ConstValue, ty: Ty<'_>) -> ConstId {
        let value = match value {
            mir::ConstValue::Scalar(interpret::Scalar::Int(int)) => bits(int),
            mir::ConstValue::Scalar(interpret::Scalar::Ptr(pointer, _)) => {
                let (provenance, offset) = pointer.into_raw_parts();
                x::ConstValue::Pointer { to: self.alloc(provenance.alloc_id()), offset: offset.bytes() }
            }
            mir::ConstValue::ZeroSized => x::ConstValue::ZeroSized,
            mir::ConstValue::Slice { alloc_id, meta } => x::ConstValue::Slice { to: self.alloc(alloc_id), len: meta },
            mir::ConstValue::Indirect { alloc_id, offset } => {
                x::ConstValue::Memory { at: self.alloc(alloc_id), offset: offset.bytes() }
            }
        };
        let ty = Some(self.ty(ty));
        self.intern_const(x::Const { ty, value })
    }

    pub fn code(&mut self, kind: ty::InstanceKind<'_>) -> x::Code {
        let shim = match kind {
            ty::InstanceKind::Item(def) => return x::Code::Item { def: self.def(def) },
            ty::InstanceKind::Intrinsic(def) => return x::Code::Intrinsic { def: self.def(def) },
            ty::InstanceKind::LlvmIntrinsic(def) => return x::Code::LlvmIntrinsic { def: self.def(def) },
            ty::InstanceKind::Virtual(def, index) => {
                return x::Code::Virtual { def: self.def(def), index: index as u32 };
            }
            ty::InstanceKind::Shim(shim) => shim,
        };
        match shim {
            ty::ShimKind::VTable(def) => x::Code::VtableShim { def: self.def(def) },
            ty::ShimKind::Reify(def, _) => x::Code::ReifyShim { def: self.def(def) },
            ty::ShimKind::FnPtr(def, ty) => x::Code::FnPtrShim { def: self.def(def), ty: self.ty(ty) },
            ty::ShimKind::ClosureOnce { call_once, closure, track_caller } => {
                x::Code::ClosureOnceShim { call_once: self.def(call_once), closure: self.def(closure), track_caller }
            }
            ty::ShimKind::ConstructCoroutineInClosure { coroutine_closure_def_id, receiver_by_ref } => {
                x::Code::CoroutineInClosureShim { def: self.def(coroutine_closure_def_id), by_ref: receiver_by_ref }
            }
            ty::ShimKind::ThreadLocal(def) => x::Code::ThreadLocalShim { def: self.def(def) },
            ty::ShimKind::FutureDropPoll(def, proxy, ty) => {
                x::Code::FutureDropPollShim { def: self.def(def), proxy: self.ty(proxy), ty: self.ty(ty) }
            }
            ty::ShimKind::DropGlue(def, ty) => x::Code::DropGlue { def: self.def(def), ty: ty.map(|ty| self.ty(ty)) },
            ty::ShimKind::Clone(def, ty) => x::Code::CloneShim { def: self.def(def), ty: self.ty(ty) },
            ty::ShimKind::FnAddrAsPtr(def, ty) => x::Code::FnAddrShim { def: self.def(def), ty: self.ty(ty) },
            ty::ShimKind::FnPtrFromPtr(def, ty) => x::Code::FnPtrFromPtrShim { def: self.def(def), ty: self.ty(ty) },
            ty::ShimKind::FnStaticInstance(def, ty) => {
                x::Code::FnStaticInstanceShim { def: self.def(def), ty: self.ty(ty) }
            }
            ty::ShimKind::FnStaticAsPtr(def, ty) => x::Code::FnStaticAsPtrShim { def: self.def(def), ty: self.ty(ty) },
            ty::ShimKind::AsyncDropGlueCtor(def, ty) => {
                x::Code::AsyncDropGlueCtorShim { def: self.def(def), ty: self.ty(ty) }
            }
            ty::ShimKind::AsyncDropGlue(def, ty) => x::Code::AsyncDropGlue { def: self.def(def), ty: self.ty(ty) },
        }
    }
}

pub fn binder_depth(depth: ty::BoundVarIndexKind) -> u32 {
    match depth {
        ty::BoundVarIndexKind::Bound(depth) => depth.as_u32(),
        ty::BoundVarIndexKind::Canonical => u32::MAX,
    }
}

pub fn bits(int: ty::ScalarInt) -> x::ConstValue {
    x::ConstValue::Bits { bytes: int.size().bytes() as u32, bits: int.to_bits_unchecked() }
}

/// What the slots of a body mean to rustc, for filling them in per instance.
#[derive(Default)]
pub struct Slots<'tcx> {
    pub types: Vec<Ty<'tcx>>,
    pub consts: Vec<(mir::Const<'tcx>, Span)>,
    pub links: Vec<(mir::BasicBlock, Reference<'tcx>)>,
    /// Pointers the body follows or steps along. What they point to needs a layout, but may be no type of a slot.
    pub pointers: FxIndexSet<Ty<'tcx>>,
}

/// A place where a body refers to other code, before resolution.
#[derive(Clone)]
pub enum Reference<'tcx> {
    /// The type of the called operand, and the types of the arguments for variadic callees.
    Call(Ty<'tcx>, Vec<Ty<'tcx>>),
    TailCall(Ty<'tcx>, Vec<Ty<'tcx>>),
    Drop(Ty<'tcx>),
    FnPointer(Ty<'tcx>),
    ClosurePointer(Ty<'tcx>),
    Unsize(Ty<'tcx>, Ty<'tcx>),
    Lang(LangItem),
    ThreadLocal(DefId),
    /// A function that was inlined.
    Inlined(ty::Instance<'tcx>),
}

struct Lower<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    tables: &'a mut Tables,
    body: &'a mir::Body<'tcx>,
    block: mir::BasicBlock,
    slots: Slots<'tcx>,
    links: Vec<x::LinkKind>,
    ty_slots: FxHashMap<Ty<'tcx>, TySlot>,
    const_slots: FxHashMap<mir::Const<'tcx>, x::ConstSlot>,
}

/// Converts a body. The second result says what its slots stand for.
pub fn body<'tcx>(tcx: TyCtxt<'tcx>, tables: &mut Tables, body: &mir::Body<'tcx>) -> (x::Body, Slots<'tcx>) {
    let mut lower = Lower {
        tcx,
        tables,
        body,
        block: mir::START_BLOCK,
        slots: Slots::default(),
        links: Vec::new(),
        ty_slots: FxHashMap::default(),
        const_slots: FxHashMap::default(),
    };
    let record = lower.body();
    (record, lower.slots)
}

impl<'tcx> Lower<'_, 'tcx> {
    fn body(&mut self) -> x::Body {
        let body = self.body;
        let phase = match body.phase {
            mir::MirPhase::Built | mir::MirPhase::Analysis(_) => x::Phase::Checked,
            mir::MirPhase::Runtime(mir::RuntimePhase::Initial | mir::RuntimePhase::PostCleanup) => x::Phase::Elaborated,
            mir::MirPhase::Runtime(mir::RuntimePhase::Optimized) => x::Phase::Runtime,
        };
        self.tables.omit("user type annotations", body.user_type_annotations.len());
        self.tables.omit("coverage", usize::from(body.coverage_mir_info.is_some()));
        let locals = body
            .local_decls
            .iter()
            .map(|local| x::LocalDecl {
                ty: self.ty(local.ty),
                mutable: local.mutability.is_mut(),
                span: self.span(local.source_info.span),
                scope: scope(local.source_info.scope),
            })
            .collect();
        let scopes = body
            .source_scopes
            .iter()
            .map(|data| x::ScopeData {
                span: self.span(data.span),
                parent: data.parent_scope.map(scope),
                inlined: data.inlined.map(|(callee, call)| x::Inlined {
                    def: self.tables.def(callee.def_id()),
                    call: self.span(call),
                    track_caller: callee.def.requires_caller_location(self.tcx),
                    link: (self.tcx.sess.opts.debuginfo != DebugInfo::None)
                        .then(|| self.link(x::LinkKind::Inlined, Reference::Inlined(callee))),
                }),
            })
            .collect();
        let variables = body.var_debug_info.iter().map(|variable| self.variable(variable)).collect();
        let blocks = body
            .basic_blocks
            .iter_enumerated()
            .map(|(block, data)| {
                self.block = block;
                let infos = data.statements.iter().map(|statement| statement.debuginfos.len()).sum::<usize>();
                self.tables
                    .omit("debug information of removed statements", infos + data.after_last_stmt_debuginfos.len());
                x::BlockData {
                    cleanup: data.is_cleanup,
                    statements: data.statements.iter().map(|statement| self.statement(statement)).collect(),
                    end: self.terminator(&data.terminator),
                }
            })
            .collect();
        x::Body {
            code: self.tables.code(body.source.instance),
            promoted: body.source.promoted.map(|promoted| promoted.as_u32()),
            phase,
            generic: body.is_polymorphic,
            span: self.span(body.span),
            args: body.arg_count as u32,
            spread: body.spread_arg.map(local),
            types: self.slots.types.iter().map(|ty| self.tables.ty(*ty)).collect(),
            consts: self.slots.consts.iter().map(|(value, _)| self.tables.mir_const(*value)).collect(),
            links: std::mem::take(&mut self.links),
            locals,
            scopes,
            variables,
            blocks,
        }
    }

    fn span(&mut self, span: Span) -> SpanId {
        self.tables.span(self.tcx, span)
    }

    fn ty(&mut self, ty: Ty<'tcx>) -> TySlot {
        *self.ty_slots.entry(ty).or_insert_with(|| {
            self.slots.types.push(ty);
            TySlot(self.slots.types.len() as u32 - 1)
        })
    }

    fn constant(&mut self, value: mir::Const<'tcx>, span: Span) -> x::ConstSlot {
        *self.const_slots.entry(value).or_insert_with(|| {
            self.slots.consts.push((value, span));
            x::ConstSlot(self.slots.consts.len() as u32 - 1)
        })
    }

    fn link(&mut self, kind: x::LinkKind, to: Reference<'tcx>) -> LinkSlot {
        self.slots.links.push((self.block, to));
        self.links.push(kind);
        LinkSlot(self.links.len() as u32 - 1)
    }

    fn type_of(&self, operand: &mir::Operand<'tcx>) -> Ty<'tcx> {
        operand.ty(&self.body.local_decls, self.tcx)
    }

    fn variable(&mut self, variable: &mir::VarDebugInfo<'tcx>) -> x::Variable {
        x::Variable {
            name: self.tables.symbol(variable.name),
            span: self.span(variable.source_info.span),
            scope: scope(variable.source_info.scope),
            argument: variable.argument_index.map(u32::from),
            value: match &variable.value {
                mir::VarDebugInfoContents::Place(place) => x::VariableValue::Place { place: self.place(place) },
                mir::VarDebugInfoContents::Const(value) => {
                    x::VariableValue::Const { value: self.constant(value.const_, value.span) }
                }
            },
            part: variable.composite.as_ref().map(|part| x::VariablePart {
                of: self.ty(part.ty),
                projection: part.projection.iter().map(|step| self.projection(step)).collect(),
            }),
        }
    }

    fn place(&mut self, place: &mir::Place<'tcx>) -> x::Place {
        let steps = place.iter_projections().map(|(before, step)| match step {
            mir::ProjectionElem::Deref => {
                self.slots.pointers.insert(before.ty(&self.body.local_decls, self.tcx).ty);
                x::Projection::Deref
            }
            mir::ProjectionElem::Subslice { from, to, from_end } => {
                let ty = before.ty(&self.body.local_decls, self.tcx).projection_ty(self.tcx, step).ty;
                x::Projection::Subslice { from, to, from_end, ty: self.ty(ty) }
            }
            _ => self.projection(&step),
        });
        x::Place { projection: steps.collect(), local: local(place.local) }
    }

    fn projection(&mut self, step: &mir::PlaceElem<'tcx>) -> x::Projection {
        match *step {
            mir::ProjectionElem::Deref => x::Projection::Deref,
            mir::ProjectionElem::Field(field, ty) => x::Projection::Field { index: field.as_u32(), ty: self.ty(ty) },
            mir::ProjectionElem::Index(index) => x::Projection::Index { local: local(index) },
            mir::ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                x::Projection::ConstantIndex { offset, min_length, from_end }
            }
            mir::ProjectionElem::Subslice { .. } => unreachable!("a variable is made of fields, and places are above"),
            mir::ProjectionElem::Downcast(_, variant) => x::Projection::Downcast { variant: variant.as_u32() },
            mir::ProjectionElem::OpaqueCast(ty) => x::Projection::OpaqueCast { ty: self.ty(ty) },
            mir::ProjectionElem::UnwrapUnsafeBinder(ty) => x::Projection::UnwrapBinder { ty: self.ty(ty) },
            mir::ProjectionElem::PhantomDeref => x::Projection::PhantomDeref,
            mir::ProjectionElem::Wrap(mir::PlaceWrapperTy::MaybeDangling) => x::Projection::MaybeDangling,
            mir::ProjectionElem::View(fields) => {
                x::Projection::View { fields: fields.iter().map(|field| field.as_u32()).collect() }
            }
        }
    }

    fn operand(&mut self, operand: &mir::Operand<'tcx>) -> x::Operand {
        match operand {
            mir::Operand::Copy(place) => x::Operand::Copy { place: self.place(place) },
            mir::Operand::Move(place) => x::Operand::Move { place: self.place(place) },
            mir::Operand::Constant(value) => x::Operand::Const { value: self.constant(value.const_, value.span) },
            mir::Operand::RuntimeChecks(which) => {
                // Generators need the type of this, and nothing else in a small part of a crate may have it.
                self.ty(self.tcx.types.bool);
                x::Operand::Check {
                    which: match which {
                        mir::RuntimeChecks::UbChecks => x::RuntimeCheck::UndefinedBehaviour,
                        mir::RuntimeChecks::ContractChecks => x::RuntimeCheck::Contracts,
                        mir::RuntimeChecks::OverflowChecks => x::RuntimeCheck::Overflow,
                    },
                }
            }
        }
    }

    fn statement(&mut self, statement: &mir::Statement<'tcx>) -> x::Statement {
        let kind = match &statement.kind {
            mir::StatementKind::Assign(assign) => {
                x::StatementKind::Assign { to: self.place(&assign.0), value: self.rvalue(&assign.1) }
            }
            mir::StatementKind::FakeRead(read) => x::StatementKind::FakeRead {
                cause: match read.0 {
                    mir::FakeReadCause::ForMatchGuard => x::FakeRead::MatchGuard,
                    mir::FakeReadCause::ForMatchedPlace(_) => x::FakeRead::MatchedPlace,
                    mir::FakeReadCause::ForGuardBinding => x::FakeRead::GuardBinding,
                    mir::FakeReadCause::ForLet(_) => x::FakeRead::Let,
                    mir::FakeReadCause::ForIndex => x::FakeRead::Index,
                },
                place: self.place(&read.1),
            },
            mir::StatementKind::SetDiscriminant { place, variant_index } => {
                x::StatementKind::SetDiscriminant { place: self.place(place), variant: variant_index.as_u32() }
            }
            mir::StatementKind::StorageLive(of) => x::StatementKind::StorageLive { local: local(*of) },
            mir::StatementKind::StorageDead(of) => x::StatementKind::StorageDead { local: local(*of) },
            mir::StatementKind::StorageAlloc(of) => x::StatementKind::StorageAlloc { local: local(*of) },
            mir::StatementKind::PlaceMention(place) => x::StatementKind::Mention { place: self.place(place) },
            mir::StatementKind::AscribeUserType(ascription, _) => {
                x::StatementKind::Ascribe { place: self.place(&ascription.0) }
            }
            mir::StatementKind::Coverage(_) => x::StatementKind::Coverage,
            mir::StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                mir::NonDivergingIntrinsic::Assume(value) => x::StatementKind::Assume { value: self.operand(value) },
                mir::NonDivergingIntrinsic::CopyNonOverlapping(copy) => {
                    self.slots.pointers.insert(self.type_of(&copy.src));
                    x::StatementKind::CopyNonOverlapping {
                        from: self.operand(&copy.src),
                        to: self.operand(&copy.dst),
                        count: self.operand(&copy.count),
                    }
                }
            },
            mir::StatementKind::ConstEvalCounter => x::StatementKind::ConstEvalCounter,
            mir::StatementKind::Nop => x::StatementKind::Nop,
            mir::StatementKind::BackwardIncompatibleDropHint { place, reason: _ } => {
                x::StatementKind::DropHint { place: self.place(place) }
            }
        };
        x::Statement { span: self.span(statement.source_info.span), scope: scope(statement.source_info.scope), kind }
    }

    fn rvalue(&mut self, value: &mir::Rvalue<'tcx>) -> x::Rvalue {
        match value {
            mir::Rvalue::Use(value, mir::WithRetag::Yes) => x::Rvalue::Use { value: self.operand(value) },
            mir::Rvalue::Use(value, mir::WithRetag::No) => x::Rvalue::UseWithoutRetag { value: self.operand(value) },
            mir::Rvalue::Repeat(value, count) => {
                let count = mir::Const::Ty(self.tcx.types.usize, *count);
                x::Rvalue::Repeat { value: self.operand(value), count: self.constant(count, rustc_span::DUMMY_SP) }
            }
            mir::Rvalue::Ref(_, kind, place) => x::Rvalue::Ref {
                kind: match kind {
                    mir::BorrowKind::Shared => x::Borrow::Shared,
                    mir::BorrowKind::Fake(mir::FakeBorrowKind::Shallow) => x::Borrow::FakeShallow,
                    mir::BorrowKind::Fake(mir::FakeBorrowKind::Deep) => x::Borrow::FakeDeep,
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::Default } => x::Borrow::Mut,
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::TwoPhaseBorrow } => x::Borrow::TwoPhase,
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::ClosureCapture } => x::Borrow::ClosureCapture,
                },
                place: self.place(place),
            },
            mir::Rvalue::ThreadLocalRef(def) => x::Rvalue::ThreadLocal {
                def: self.tables.def(*def),
                link: self.link(x::LinkKind::ThreadLocal, Reference::ThreadLocal(*def)),
            },
            mir::Rvalue::RawPtr(kind, place) => {
                let (mutable, for_metadata) = match kind {
                    mir::RawPtrKind::Mut => (true, false),
                    mir::RawPtrKind::Const => (false, false),
                    mir::RawPtrKind::FakeForPtrMetadata => (false, true),
                };
                x::Rvalue::RawPtr { mutable, for_metadata, place: self.place(place) }
            }
            mir::Rvalue::Cast(kind, value, to) => {
                let (kind, link) = self.cast(*kind, value, *to);
                x::Rvalue::Cast { kind, value: self.operand(value), to: self.ty(*to), link }
            }
            mir::Rvalue::BinaryOp(op, operands) => {
                if *op == mir::BinOp::Offset {
                    self.slots.pointers.insert(self.type_of(&operands.0));
                }
                x::Rvalue::Binary { op: binary(*op), a: self.operand(&operands.0), b: self.operand(&operands.1) }
            }
            mir::Rvalue::UnaryOp(op, a) => x::Rvalue::Unary {
                op: match op {
                    mir::UnOp::Not => x::Unary::Not,
                    mir::UnOp::Neg => x::Unary::Neg,
                    mir::UnOp::PtrMetadata => x::Unary::PtrMetadata,
                },
                a: self.operand(a),
            },
            mir::Rvalue::Discriminant(place) => x::Rvalue::Discriminant { place: self.place(place) },
            mir::Rvalue::Aggregate(kind, fields) => x::Rvalue::Aggregate {
                kind: self.aggregate(kind),
                fields: fields.iter().map(|field| self.operand(field)).collect(),
            },
            mir::Rvalue::CopyForDeref(place) => x::Rvalue::CopyForDeref { place: self.place(place) },
            mir::Rvalue::WrapUnsafeBinder(value, ty) => {
                x::Rvalue::WrapBinder { value: self.operand(value), ty: self.ty(*ty) }
            }
            mir::Rvalue::Reborrow(ty, mutability, place) => {
                x::Rvalue::Reborrow { ty: self.ty(*ty), mutable: mutability.is_mut(), place: self.place(place) }
            }
        }
    }

    fn cast(&mut self, kind: mir::CastKind, value: &mir::Operand<'tcx>, to: Ty<'tcx>) -> (x::Cast, Option<LinkSlot>) {
        let kind = match kind {
            mir::CastKind::PointerCoercion(coercion, _) => {
                let from = self.type_of(value);
                return match coercion {
                    PointerCoercion::ReifyFnPointer(_) => {
                        let link = self.link(x::LinkKind::FnPointer, Reference::FnPointer(from));
                        (x::Cast::ReifyFnPointer, Some(link))
                    }
                    PointerCoercion::ClosureFnPointer(_) => {
                        let link = self.link(x::LinkKind::ClosurePointer, Reference::ClosurePointer(from));
                        (x::Cast::ClosureFnPointer, Some(link))
                    }
                    PointerCoercion::Unsize => {
                        let link = self.link(x::LinkKind::Unsize, Reference::Unsize(from, to));
                        (x::Cast::Unsize, Some(link))
                    }
                    PointerCoercion::UnsafeFnPointer => (x::Cast::UnsafeFnPointer, None),
                    PointerCoercion::MutToConstPointer => (x::Cast::MutToConstPointer, None),
                    PointerCoercion::ArrayToPointer => (x::Cast::ArrayToPointer, None),
                };
            }
            mir::CastKind::PointerExposeProvenance => x::Cast::ExposeProvenance,
            mir::CastKind::PointerWithExposedProvenance => x::Cast::WithExposedProvenance,
            mir::CastKind::IntToInt => x::Cast::IntToInt,
            mir::CastKind::FloatToInt => x::Cast::FloatToInt,
            mir::CastKind::FloatToFloat => x::Cast::FloatToFloat,
            mir::CastKind::IntToFloat => x::Cast::IntToFloat,
            mir::CastKind::PtrToPtr => x::Cast::PtrToPtr,
            mir::CastKind::FnPtrToPtr => x::Cast::FnPtrToPtr,
            mir::CastKind::Transmute => x::Cast::Transmute,
            mir::CastKind::BoxDerefTransmute => x::Cast::BoxDerefTransmute,
            mir::CastKind::Subtype => x::Cast::Subtype,
        };
        (kind, None)
    }

    fn aggregate(&mut self, kind: &mir::AggregateKind<'tcx>) -> x::Aggregate {
        let tcx = self.tcx;
        match *kind {
            mir::AggregateKind::Array(of) => x::Aggregate::Array { of: self.ty(of) },
            mir::AggregateKind::Tuple => x::Aggregate::Tuple,
            mir::AggregateKind::Adt(def, variant, args, _, field) => x::Aggregate::Adt {
                ty: self.ty(Ty::new_adt(tcx, tcx.adt_def(def), args)),
                variant: variant.as_u32(),
                field: field.map(|field| field.as_u32()),
            },
            mir::AggregateKind::Closure(def, args) => {
                x::Aggregate::Closure { ty: self.ty(Ty::new_closure(tcx, def, args)) }
            }
            mir::AggregateKind::Coroutine(def, args) => {
                x::Aggregate::Coroutine { ty: self.ty(Ty::new_coroutine(tcx, def, args)) }
            }
            mir::AggregateKind::CoroutineClosure(def, args) => {
                x::Aggregate::CoroutineClosure { ty: self.ty(Ty::new_coroutine_closure(tcx, def, args)) }
            }
            mir::AggregateKind::RawPtr(to, mutability) => {
                x::Aggregate::RawPtr { to: self.ty(to), mutable: mutability.is_mut() }
            }
        }
    }

    fn unwind(&mut self, action: mir::UnwindAction) -> x::Unwind {
        match action {
            mir::UnwindAction::Continue => x::Unwind::Continue,
            mir::UnwindAction::Unreachable => x::Unwind::Unreachable,
            mir::UnwindAction::Terminate(reason) => {
                let (reason, link) = self.terminate(reason);
                x::Unwind::Terminate { reason, link }
            }
            mir::UnwindAction::Cleanup(to) => x::Unwind::Cleanup { to: block(to) },
        }
    }

    fn terminate(&mut self, reason: mir::UnwindTerminateReason) -> (x::Terminate, LinkSlot) {
        let link = self.link(x::LinkKind::Abort, Reference::Lang(reason.lang_item()));
        let reason = match reason {
            mir::UnwindTerminateReason::Abi => x::Terminate::Abi,
            mir::UnwindTerminateReason::InCleanup => x::Terminate::InCleanup,
        };
        (reason, link)
    }

    fn terminator(&mut self, terminator: &mir::Terminator<'tcx>) -> x::Terminator {
        let kind = match &terminator.kind {
            mir::TerminatorKind::Goto { target, loop_hint_attrs } => x::TerminatorKind::Goto {
                to: block(*target),
                unroll: loop_hint_attrs
                    .iter()
                    .map(|hint| match hint {
                        rustc_attr_ir::UnrollAttr::Hint => x::Unroll::Hint,
                        rustc_attr_ir::UnrollAttr::Full => x::Unroll::Full,
                        rustc_attr_ir::UnrollAttr::Never => x::Unroll::Never,
                        rustc_attr_ir::UnrollAttr::Count(times) => x::Unroll::Count { times: *times },
                    })
                    .collect(),
            },
            mir::TerminatorKind::SwitchInt { discr, targets } => x::TerminatorKind::Switch {
                on: self.operand(discr),
                values: targets.all_values().iter().map(|value| value.get()).collect(),
                targets: targets.all_targets().iter().map(|target| block(*target)).collect(),
            },
            mir::TerminatorKind::UnwindResume => x::TerminatorKind::UnwindResume,
            mir::TerminatorKind::UnwindTerminate(reason) => {
                let (reason, link) = self.terminate(*reason);
                x::TerminatorKind::UnwindTerminate { reason, link }
            }
            mir::TerminatorKind::Return => x::TerminatorKind::Return,
            mir::TerminatorKind::Unreachable => x::TerminatorKind::Unreachable,
            mir::TerminatorKind::Drop { place, target, unwind, replace, drop } => {
                let ty = place.ty(&self.body.local_decls, self.tcx).ty;
                x::TerminatorKind::Drop {
                    place: self.place(place),
                    to: block(*target),
                    unwind: self.unwind(*unwind),
                    replace: *replace,
                    coroutine_drop: drop.map(block),
                    link: self.link(x::LinkKind::Drop, Reference::Drop(ty)),
                }
            }
            mir::TerminatorKind::Call { func, args, destination, target, unwind, call_source, fn_span } => {
                let types = args.iter().map(|arg| self.type_of(&arg.node)).collect();
                x::TerminatorKind::Call {
                    func: self.operand(func),
                    args: args.iter().map(|arg| self.operand(&arg.node)).collect(),
                    result: self.place(destination),
                    to: target.map(block),
                    unwind: self.unwind(*unwind),
                    source: match call_source {
                        mir::CallSource::OverloadedOperator => x::CallSource::Operator,
                        mir::CallSource::MatchCmp => x::CallSource::MatchCompare,
                        mir::CallSource::Misc => x::CallSource::Misc,
                        mir::CallSource::Use => x::CallSource::Use,
                        mir::CallSource::Normal => x::CallSource::Normal,
                    },
                    fn_span: self.span(*fn_span),
                    link: self.link(x::LinkKind::Call, Reference::Call(self.type_of(func), types)),
                }
            }
            mir::TerminatorKind::TailCall { func, args, fn_span } => {
                let types = args.iter().map(|arg| self.type_of(&arg.node)).collect();
                x::TerminatorKind::TailCall {
                    func: self.operand(func),
                    args: args.iter().map(|arg| self.operand(&arg.node)).collect(),
                    fn_span: self.span(*fn_span),
                    link: self.link(x::LinkKind::TailCall, Reference::TailCall(self.type_of(func), types)),
                }
            }
            mir::TerminatorKind::Assert { cond, expected, msg, target, unwind } => x::TerminatorKind::Assert {
                cond: self.operand(cond),
                expected: *expected,
                why: self.assertion(msg),
                to: block(*target),
                unwind: self.unwind(*unwind),
                link: self.link(x::LinkKind::Panic, Reference::Lang(panic_function(msg))),
            },
            mir::TerminatorKind::Yield { value, resume, resume_arg, drop } => x::TerminatorKind::Yield {
                value: self.operand(value),
                resume: block(*resume),
                argument: self.place(resume_arg),
                drop: drop.map(block),
            },
            mir::TerminatorKind::CoroutineDrop => x::TerminatorKind::CoroutineDrop,
            mir::TerminatorKind::FalseEdge { real_target, imaginary_target } => {
                x::TerminatorKind::FalseEdge { real: block(*real_target), imaginary: block(*imaginary_target) }
            }
            mir::TerminatorKind::FalseUnwind { real_target, unwind } => {
                x::TerminatorKind::FalseUnwind { real: block(*real_target), unwind: self.unwind(*unwind) }
            }
            mir::TerminatorKind::InlineAsm {
                asm_macro,
                template,
                operands,
                options,
                line_spans: _,
                targets,
                unwind,
            } => x::TerminatorKind::Asm {
                naked: matches!(asm_macro, mir::InlineAsmMacro::NakedAsm),
                template: self.asm_template(template),
                operands: operands.iter().map(|operand| self.asm_operand(operand)).collect(),
                options: u32::from(options.bits()),
                targets: targets.iter().map(|target| block(*target)).collect(),
                unwind: self.unwind(*unwind),
            },
        };
        x::Terminator { span: self.span(terminator.source_info.span), scope: scope(terminator.source_info.scope), kind }
    }

    fn assertion(&mut self, why: &mir::AssertMessage<'tcx>) -> x::Assertion {
        match why {
            mir::AssertKind::BoundsCheck { len, index } => {
                x::Assertion::Bounds { len: self.operand(len), index: self.operand(index) }
            }
            mir::AssertKind::Overflow(op, a, b) => {
                x::Assertion::Overflow { op: binary(*op), a: self.operand(a), b: self.operand(b) }
            }
            mir::AssertKind::OverflowNeg(a) => x::Assertion::NegOverflow { a: self.operand(a) },
            mir::AssertKind::DivisionByZero(a) => x::Assertion::DivisionByZero { a: self.operand(a) },
            mir::AssertKind::RemainderByZero(a) => x::Assertion::RemainderByZero { a: self.operand(a) },
            mir::AssertKind::ResumedAfterReturn(kind) => {
                x::Assertion::ResumedAfterReturn { kind: self.tables.debug(kind) }
            }
            mir::AssertKind::ResumedAfterPanic(kind) => {
                x::Assertion::ResumedAfterPanic { kind: self.tables.debug(kind) }
            }
            mir::AssertKind::ResumedAfterDrop(kind) => x::Assertion::ResumedAfterDrop { kind: self.tables.debug(kind) },
            mir::AssertKind::MisalignedPointerDereference { required, found } => {
                x::Assertion::Misaligned { required: self.operand(required), found: self.operand(found) }
            }
            mir::AssertKind::NullPointerDereference => x::Assertion::NullDereference,
            mir::AssertKind::NullReferenceConstructed => x::Assertion::NullReference,
            mir::AssertKind::InvalidEnumConstruction(value) => x::Assertion::InvalidEnum { value: self.operand(value) },
        }
    }

    fn asm_template(&mut self, template: &[rustc_ast::InlineAsmTemplatePiece]) -> Vec<x::AsmPiece> {
        template
            .iter()
            .map(|piece| match piece {
                rustc_ast::InlineAsmTemplatePiece::String(text) => x::AsmPiece::Text { text: self.tables.str(text) },
                rustc_ast::InlineAsmTemplatePiece::Placeholder { operand_idx, modifier, span: _ } => {
                    x::AsmPiece::Operand { index: *operand_idx as u32, modifier: modifier.map(u32::from) }
                }
            })
            .collect()
    }

    fn asm_reg(&mut self, reg: rustc_target::asm::InlineAsmRegOrRegClass) -> x::AsmReg {
        match reg {
            rustc_target::asm::InlineAsmRegOrRegClass::Reg(reg) => {
                x::AsmReg::Fixed { name: self.tables.str(&reg.name()) }
            }
            rustc_target::asm::InlineAsmRegOrRegClass::RegClass(class) => {
                x::AsmReg::Class { name: self.tables.symbol(class.name()) }
            }
        }
    }

    fn asm_operand(&mut self, operand: &mir::InlineAsmOperand<'tcx>) -> x::AsmOperand {
        match operand {
            mir::InlineAsmOperand::In { reg, value } => {
                x::AsmOperand::In { reg: self.asm_reg(*reg), value: self.operand(value) }
            }
            mir::InlineAsmOperand::Out { reg, late, place } => x::AsmOperand::Out {
                reg: self.asm_reg(*reg),
                late: *late,
                place: place.as_ref().map(|place| self.place(place)),
            },
            mir::InlineAsmOperand::InOut { reg, late, in_value, out_place } => x::AsmOperand::InOut {
                reg: self.asm_reg(*reg),
                late: *late,
                value: self.operand(in_value),
                place: out_place.as_ref().map(|place| self.place(place)),
            },
            mir::InlineAsmOperand::Const { value } => {
                x::AsmOperand::Const { value: self.constant(value.const_, value.span) }
            }
            mir::InlineAsmOperand::SymFn { value } => x::AsmOperand::Fn {
                value: self.constant(value.const_, value.span),
                link: self.link(x::LinkKind::AsmSymbol, Reference::FnPointer(value.const_.ty())),
            },
            mir::InlineAsmOperand::SymStatic { def_id } => x::AsmOperand::Static { def: self.tables.def(*def_id) },
            mir::InlineAsmOperand::Label { target_index } => x::AsmOperand::Label { target: *target_index as u32 },
        }
    }
}

/// The function rustc's back end calls when an assertion fails.
fn panic_function(why: &mir::AssertMessage<'_>) -> LangItem {
    match why {
        mir::AssertKind::BoundsCheck { .. } => LangItem::PanicBoundsCheck,
        mir::AssertKind::MisalignedPointerDereference { .. } => LangItem::PanicMisalignedPointerDereference,
        other => other.panic_function(),
    }
}

fn local(local: mir::Local) -> XLocal {
    XLocal(local.as_u32())
}

fn block(block: mir::BasicBlock) -> x::Block {
    x::Block(block.as_u32())
}

fn scope(scope: mir::SourceScope) -> x::Scope {
    x::Scope(scope.as_u32())
}

fn binary(op: mir::BinOp) -> x::Binary {
    match op {
        mir::BinOp::Add => x::Binary::Add,
        mir::BinOp::AddUnchecked => x::Binary::AddUnchecked,
        mir::BinOp::AddWithOverflow => x::Binary::AddWithOverflow,
        mir::BinOp::Sub => x::Binary::Sub,
        mir::BinOp::SubUnchecked => x::Binary::SubUnchecked,
        mir::BinOp::SubWithOverflow => x::Binary::SubWithOverflow,
        mir::BinOp::Mul => x::Binary::Mul,
        mir::BinOp::MulUnchecked => x::Binary::MulUnchecked,
        mir::BinOp::MulWithOverflow => x::Binary::MulWithOverflow,
        mir::BinOp::Div => x::Binary::Div,
        mir::BinOp::Rem => x::Binary::Rem,
        mir::BinOp::BitXor => x::Binary::BitXor,
        mir::BinOp::BitAnd => x::Binary::BitAnd,
        mir::BinOp::BitOr => x::Binary::BitOr,
        mir::BinOp::Shl => x::Binary::Shl,
        mir::BinOp::ShlUnchecked => x::Binary::ShlUnchecked,
        mir::BinOp::Shr => x::Binary::Shr,
        mir::BinOp::ShrUnchecked => x::Binary::ShrUnchecked,
        mir::BinOp::Eq => x::Binary::Eq,
        mir::BinOp::Lt => x::Binary::Lt,
        mir::BinOp::Le => x::Binary::Le,
        mir::BinOp::Ne => x::Binary::Ne,
        mir::BinOp::Ge => x::Binary::Ge,
        mir::BinOp::Gt => x::Binary::Gt,
        mir::BinOp::Cmp => x::Binary::Cmp,
        mir::BinOp::Offset => x::Binary::Offset,
    }
}
