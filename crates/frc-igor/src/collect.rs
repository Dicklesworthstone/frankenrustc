//! What rustc's collector decided: which instances exist, what each of their calls goes to, and the layouts, calling
//! conventions and constant memory they need.
//!
//! The rules for calls, drops, pointers and vtables follow `rustc_monomorphize::collector` and `rustc_codegen_ssa` at
//! the pin. They are checked against rustc's own list: an instance that a call needs and that neither this crate nor
//! another one provides is reported under `omitted`.

use frc_export as x;
use frc_export::{AbiId, BodyId, InstId, TyId};
use rustc_abi::{self as abi, FieldIdx, Reg, RegKind, Signedness, VariantIdx};
use rustc_ast::expand::allocator::{NO_ALLOC_SHIM_IS_UNSTABLE, default_fn_name, global_fn_name};
use rustc_attr_ir::lang_items::LangItem;
use rustc_codegen_ssa::base::{allocator_kind_for_codegen, allocator_shim_contents};
use rustc_data_structures::fx::{FxHashMap, FxHashSet, FxIndexSet};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::{self, interpret};
use rustc_middle::mono::{CodegenUnit, MonoItem, Visibility};
use rustc_middle::ty::layout::{LayoutCx, TyAndLayout, ValidityRequirement};
use rustc_middle::ty::print::{with_no_trimmed_paths, with_no_visible_paths};
use rustc_middle::ty::{self, EarlyBinder, Instance, Ty, TyCtxt, TypingEnv};
use rustc_session::config::{DebugInfo, EntryFnType};
use rustc_span::{DUMMY_SP, RemapPathScopeComponents, Span, sym};
use rustc_structures::CrateType;
use rustc_symbol_mangling::mangle_internal_symbol;
use rustc_target::callconv::{ArgAbi, ArgAttributes, FnAbi, IndirectMode, PassMode};

use crate::lower::{self, Reference, Slots, Tables};

pub struct Collect<'tcx> {
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    pub tables: Tables,
    /// Position is identifier. Grows while instances are filled in.
    instances: FxIndexSet<Instance<'tcx>>,
    /// The instances rustc generates in this crate, or in this part of it.
    here: FxHashSet<Instance<'tcx>>,
    /// The only part of the crate that is wanted, if it is not all of it.
    part: Option<&'tcx CodegenUnit<'tcx>>,
    bodies: FxHashMap<ty::InstanceKind<'tcx>, usize>,
    slots: Vec<(BodyId, &'tcx mir::Body<'tcx>, Slots<'tcx>)>,
    layouts: FxIndexSet<Ty<'tcx>>,
    abis: FxHashMap<x::Abi, AbiId>,
    statics: FxIndexSet<DefId>,
    /// The spans that have a record of the place they report.
    callers: FxHashSet<Span>,
    /// The type of a location, once there is one.
    location: Option<TyId>,
}

impl<'tcx> Collect<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, tables: Tables) -> Self {
        Collect {
            tcx,
            env: TypingEnv::fully_monomorphized(),
            tables,
            instances: FxIndexSet::default(),
            here: FxHashSet::default(),
            part: None,
            bodies: FxHashMap::default(),
            slots: Vec::new(),
            layouts: FxIndexSet::default(),
            abis: FxHashMap::default(),
            statics: FxIndexSet::default(),
            callers: FxHashSet::default(),
            location: None,
        }
    }

    /// Lists the instances of this crate, or only those of a part of it. Returns the entry point of an executable, if it
    /// belongs to them.
    pub fn instances(&mut self, part: Option<&'tcx CodegenUnit<'tcx>>) -> Option<x::Entry> {
        let tcx = self.tcx;
        self.part = part;
        let units = match part {
            Some(unit) => std::slice::from_ref(unit),
            None => tcx.collect_and_partition_mono_items(()).codegen_units,
        };
        for unit in units {
            for item in unit.items().keys() {
                match *item {
                    MonoItem::Fn(instance) => {
                        self.here.insert(instance);
                    }
                    MonoItem::Static(def) => {
                        self.statics.insert(def);
                    }
                    MonoItem::GlobalAsm(_) => {}
                }
            }
        }
        for unit in units {
            let items = unit
                .items()
                .iter()
                .map(|(item, data)| x::UnitItem {
                    item: match *item {
                        MonoItem::Fn(instance) => x::Item::Fn { inst: self.inst(instance) },
                        MonoItem::Static(def) => x::Item::Static { def: self.tables.def(def) },
                        MonoItem::GlobalAsm(id) => self.global_asm(id),
                    },
                    linkage: linkage(data.linkage),
                    visibility: match data.visibility {
                        Visibility::Default => x::Visibility::Default,
                        Visibility::Hidden => x::Visibility::Hidden,
                        Visibility::Protected => x::Visibility::Protected,
                    },
                })
                .collect();
            let name = self.tables.symbol(unit.name());
            self.tables.out.push(&x::Unit { name, items });
        }
        self.entry()
    }

    /// Writes everything mentioned so far: instances, constant memory and statics.
    fn drain(&mut self) {
        // Filling an instance can name new ones, and so can the memory of constants.
        let (mut filled, mut allocs) = (0, 0);
        let mut memory = Vec::new();
        let mut done = Vec::new();
        // A static can be all there is.
        self.push_statics();
        while filled < self.instances.len() || allocs < self.tables.allocs.len() {
            while filled < self.instances.len() {
                let record = self.instance(self.instances[filled]);
                done.push(record);
                filled += 1;
            }
            while allocs < self.tables.allocs.len() {
                let record = self.memory(self.tables.allocs[allocs]);
                memory.push(record);
                allocs += 1;
            }
            // Last, because a static of this crate is constant memory as well.
            self.push_statics();
        }
        for record in &done {
            self.tables.out.push(record);
        }
        for record in &memory {
            self.tables.out.push(record);
        }
    }

    fn entry(&mut self) -> Option<x::Entry> {
        let tcx = self.tcx;
        let (main, kind) = tcx.entry_fn(())?;
        // The same choice as `maybe_create_entry_wrapper` in `rustc_codegen_ssa`: where `main` is, or in the first part if
        // `main` comes from another crate.
        let has_main = |part: &CodegenUnit<'tcx>| match main.is_local() {
            true => part.contains_item(&MonoItem::Fn(Instance::mono(tcx, main))),
            false => part.is_primary(),
        };
        if self.part.is_some_and(|part| !has_main(part)) {
            return None;
        }
        let result = tcx.fn_sig(main).instantiate_identity().skip_norm_wip().output();
        let result = tcx.erase_and_anonymize_regions(result.no_bound_vars()?);
        let main = self.inst(Instance::mono(tcx, main));
        let EntryFnType::Main { sigpipe } = kind;
        let start = tcx.lang_items().start_fn().map(|start| {
            let args = tcx.mk_args(&[result.into()]);
            self.inst(Instance::expect_resolve(tcx, self.env, start, args, DUMMY_SP))
        });
        Some(x::Entry { main, start, sigpipe: sigpipe.into() })
    }

    fn inst(&mut self, instance: Instance<'tcx>) -> InstId {
        InstId(self.instances.insert_full(instance).0 as u32)
    }

    fn ty(&mut self, ty: Ty<'tcx>) -> TyId {
        self.layouts.insert(ty);
        self.tables.ty(ty)
    }

    fn instance(&mut self, instance: Instance<'tcx>) -> x::Instance {
        let tcx = self.tcx;
        let intrinsic = matches!(instance.def, ty::InstanceKind::Intrinsic(_) | ty::InstanceKind::LlvmIntrinsic(_));
        let no_code = intrinsic || matches!(instance.def, ty::InstanceKind::Virtual(..));
        if intrinsic {
            // Many are about a type that no value here has: how large it is, for example.
            self.layouts.extend(instance.args.types());
        }
        let here = self.here.contains(&instance);
        if !here && !no_code && self.part.is_none() && tcx.should_codegen_locally(instance) {
            self.tables.omit("code of instances that a call needs and rustc did not collect", 1);
        }
        let attributes = tcx.codegen_instance_attrs(instance.def);
        let flags = attributes.flags;
        let has = |flag: CodegenFnAttrFlags| flags.intersects(flag);
        let allocator = CodegenFnAttrFlags::ALLOCATOR
            | CodegenFnAttrFlags::DEALLOCATOR
            | CodegenFnAttrFlags::REALLOCATOR
            | CodegenFnAttrFlags::ALLOCATOR_ZEROED;
        let attributes = x::Attributes {
            inline: match attributes.inline {
                rustc_attr_ir::InlineAttr::None => x::Inline::None,
                rustc_attr_ir::InlineAttr::Hint => x::Inline::Hint,
                rustc_attr_ir::InlineAttr::Always => x::Inline::Always,
                rustc_attr_ir::InlineAttr::Never => x::Inline::Never,
                rustc_attr_ir::InlineAttr::Force { .. } => x::Inline::Force,
            },
            cold: has(CodegenFnAttrFlags::COLD),
            never_unwinds: has(CodegenFnAttrFlags::NEVER_UNWIND),
            naked: has(CodegenFnAttrFlags::NAKED),
            allocator: has(allocator),
            section: attributes.link_section.map(|section| self.tables.symbol(section)),
            align: attributes.alignment.map(|align| align.bytes()),
            features: attributes.target_features.iter().map(|feature| self.tables.symbol(feature.name)).collect(),
        };
        x::Instance {
            code: self.tables.code(instance.def),
            args: self.tables.args(instance.args),
            // The name of a function of LLVM's says what it does.
            symbol: (!no_code || matches!(instance.def, ty::InstanceKind::LlvmIntrinsic(_)))
                .then(|| self.tables.str(tcx.symbol_name(instance).name)),
            behind: self.behind(instance),
            objection: self.objection(instance),
            sig: intrinsic.then(|| self.signature(instance)),
            here,
            track_caller: self.takes_location(instance),
            abi: if intrinsic { None } else { self.abi_of(instance, ty::List::empty()) },
            attributes,
            filled: here.then(|| self.fill(instance)),
        }
    }

    fn signature(&mut self, instance: Instance<'tcx>) -> x::Signature {
        let sig = self.tcx.fn_sig(instance.def_id()).instantiate(self.tcx, instance.args).skip_norm_wip();
        self.tables.signature(self.tcx.normalize_erasing_late_bound_regions(self.env, sig))
    }

    /// The function behind an intrinsic. The rule is ported from `visit_instance_use` in
    /// `compiler/rustc_monomorphize/src/collector.rs` of rustc 6f5af70d5, which is available under MIT or Apache-2.0.
    fn behind(&mut self, instance: Instance<'tcx>) -> Option<InstId> {
        let tcx = self.tcx;
        let ty::InstanceKind::Intrinsic(def) = instance.def else { return None };
        let intrinsic = tcx.intrinsic(def)?;
        if let ty::Intrinsic::Rustc(name) = intrinsic.name {
            if ValidityRequirement::from_rustc_intrinsic(name).is_some() {
                let panic = tcx.require_lang_item(LangItem::PanicNounwind, DUMMY_SP);
                return Some(self.inst(Instance::mono(tcx, panic)));
            }
            let forced = tcx.sess.opts.unstable_opts.force_intrinsic_fallback;
            if tcx.sess.replaced_rustc_intrinsics.contains(&name) && !forced {
                return None;
            }
        }
        (!intrinsic.must_be_overridden).then(|| self.inst(Instance::new_raw(def, instance.args)))
    }

    /// What an assertion about a type reports, if it does not hold. Ported from `codegen_panic_intrinsic` in
    /// `compiler/rustc_codegen_ssa/src/mir/block.rs` of rustc 6f5af70d5, which is available under MIT or Apache-2.0.
    fn objection(&mut self, instance: Instance<'tcx>) -> Option<x::ConstId> {
        let tcx = self.tcx;
        let ty::InstanceKind::Intrinsic(def) = instance.def else { return None };
        let ty::Intrinsic::Rustc(name) = tcx.intrinsic(def)?.name else { return None };
        let requirement = ValidityRequirement::from_rustc_intrinsic(name)?;
        let ty = instance.args.type_at(0);
        let holds = tcx.check_validity_requirement((requirement, self.env.as_query_input(ty)));
        if holds.expect("types have a layout when code is generated") {
            return None;
        }
        let layout = tcx.layout_of(self.env.as_query_input(ty)).expect("the check has asked for it");
        let text = with_no_visible_paths!(with_no_trimmed_paths!(if layout.is_uninhabited() {
            format!("attempted to instantiate uninhabited type `{ty}`")
        } else if requirement == ValidityRequirement::Zero {
            format!("attempted to zero-initialize type `{ty}`, which is invalid")
        } else {
            format!("attempted to leave type `{ty}` uninitialized, which is invalid")
        }));
        let alloc_id = tcx.allocate_bytes_dedup(text.as_bytes(), interpret::CTFE_ALLOC_SALT);
        let value = mir::ConstValue::Slice { alloc_id, meta: text.len() as u64 };
        // Layouts belong to types without lifetimes.
        let ty = tcx.erase_and_anonymize_regions(Ty::new_static_str(tcx));
        self.layouts.insert(ty);
        Some(self.tables.value(value, ty))
    }

    /// Exports a body in its final form, once. Returns its position in `slots`.
    pub fn body(&mut self, def: ty::InstanceKind<'tcx>) -> usize {
        if let Some(&index) = self.bodies.get(&def) {
            return index;
        }
        let body = self.tcx.instance_mir(def);
        let (mut record, slots) = lower::body(self.tcx, &mut self.tables, body);
        // The last passes leave out a body that is nothing but `unreachable`, and it still says so.
        record.phase = x::Phase::Runtime;
        let id = BodyId(self.tables.out.push(&record));
        self.slots.push((id, body, slots));
        self.bodies.insert(def, self.slots.len() - 1);
        self.slots.len() - 1
    }

    /// The slot lists of an instance: types and constants with parameters replaced, callees resolved.
    fn fill(&mut self, instance: Instance<'tcx>) -> x::Filled {
        let tcx = self.tcx;
        let index = self.body(instance.def);
        let (id, body, slots) = &mut self.slots[index];
        let (id, body, slots) = (*id, *body, std::mem::take(slots));
        let concrete = Concrete { tcx, env: self.env, instance };
        let reached = mir::traversal::mono_reachable_as_bitset(body, tcx, instance);
        self.layouts.extend(slots.pointers.iter().filter_map(|&pointer| concrete.of(pointer).builtin_deref(true)));
        let filled = x::Filled {
            body: id,
            types: slots.types.iter().map(|&ty| self.ty(concrete.of(ty))).collect(),
            consts: slots
                .consts
                .iter()
                .map(|&(value, span)| {
                    let value = concrete.of(value);
                    self.layouts.insert(value.ty());
                    match value.eval(tcx, self.env, span) {
                        Ok(evaluated) => self.tables.value(evaluated, value.ty()),
                        Err(_) => {
                            let ty = Some(self.tables.ty(value.ty()));
                            self.tables.intern_const(x::Const { ty, value: x::ConstValue::Failed })
                        }
                    }
                })
                .collect(),
            links: slots
                .links
                .iter()
                .map(|(block, to)| {
                    if !reached.contains(*block) {
                        return x::Link::Dead;
                    }
                    let link = self.resolve(concrete, to);
                    if let Reference::Call(..) | Reference::Lang(_) = to {
                        self.caller(instance, body, *block, &link);
                    }
                    link
                })
                .collect(),
            dead: body
                .basic_blocks
                .indices()
                .filter(|block| !reached.contains(*block))
                .map(|block| x::Block(block.as_u32()))
                .collect(),
        };
        self.slots[index].2 = slots;
        filled
    }

    /// Notes where the call at the end of a block comes from, if the callee asks for it and the caller does not hand on
    /// what it was told itself. Follows `get_caller_location` in rustc's back end.
    fn caller(&mut self, from: Instance<'tcx>, body: &mir::Body<'tcx>, block: mir::BasicBlock, to: &x::Link) {
        let tcx = self.tcx;
        let (x::Link::Code { inst } | x::Link::Variadic { inst, .. }) = to else { return };
        if !self.takes_location(self.instances[inst.index()]) {
            return;
        }
        let end = &body.basic_blocks[block].terminator;
        let span = match &end.kind {
            mir::TerminatorKind::Call { fn_span, .. } => *fn_span,
            _ => end.source_info.span,
        };
        let received = from.def.requires_caller_location(tcx).then_some(None);
        let at = mir::SourceInfo { span, scope: end.source_info.scope };
        let Some(span) = body.caller_location_span(at, received, tcx, Some) else { return };
        if !self.callers.insert(span) {
            return;
        }
        if self.location.is_none() {
            let passed = tcx.erase_and_anonymize_regions(tcx.caller_location_ty());
            let location = passed.builtin_deref(true).expect("a location is passed by reference");
            self.location = Some(self.ty(location));
        }
        // Ported from `span_as_caller_location` in `compiler/rustc_middle/src/mir/consts.rs` of rustc 6f5af70d5, which is
        // available under MIT or Apache-2.0.
        let outermost = span.ctxt().outer_expn().expansion_cause().unwrap_or(span);
        let place = tcx.sess.source_map().lookup_char_pos(outermost.lo());
        let file = place.file.name.display(RemapPathScopeComponents::MACRO).to_string_lossy().into_owned();
        let at =
            x::Point { file: self.tables.str(&file), line: place.line as u32, column: place.col_display as u32 + 1 };
        let record = x::Caller { span: self.tables.span(tcx, span), at };
        self.tables.out.push(&record);
    }

    fn takes_location(&self, instance: Instance<'tcx>) -> bool {
        match instance.def {
            // The intrinsic is not marked, but has nothing else to return.
            ty::InstanceKind::Intrinsic(def) => {
                let marked = CodegenFnAttrFlags::TRACK_CALLER;
                self.tcx.intrinsic(def).is_some_and(|of| of.name == ty::Intrinsic::Rustc(sym::caller_location))
                    || self.tcx.codegen_fn_attrs(def).flags.contains(marked)
            }
            def => def.requires_caller_location(self.tcx),
        }
    }

    fn resolve(&mut self, concrete: Concrete<'tcx>, to: &Reference<'tcx>) -> x::Link {
        let tcx = self.tcx;
        match to {
            Reference::Call(ty, args) => self.callee(concrete, *ty, args, false),
            Reference::TailCall(ty, args) => self.callee(concrete, *ty, args, true),
            Reference::Drop(ty) => {
                let ty = concrete.of(*ty);
                let glue = Instance::resolve_drop_glue(tcx, ty);
                if let ty::InstanceKind::Shim(ty::ShimKind::DropGlue(_, None)) = glue.def {
                    x::Link::NoDrop
                } else if ty.is_trait() {
                    // The first entry of a vtable drops the value.
                    let def = ty::InstanceKind::Virtual(glue.def_id(), 0);
                    x::Link::Code { inst: self.inst(Instance { def, args: glue.args }) }
                } else {
                    x::Link::Code { inst: self.inst(glue) }
                }
            }
            Reference::FnPointer(ty) => self.fn_pointer(concrete.of(*ty)),
            Reference::ClosurePointer(ty) => {
                let ty::Closure(def, args) = concrete.of(*ty).kind() else { unreachable!("not a closure") };
                let inst = Instance::resolve_closure(tcx, def, args, ty::ClosureKind::FnOnce);
                x::Link::Code { inst: self.inst(inst) }
            }
            Reference::Unsize(from, to) => self.unsize(concrete.of(*from), concrete.of(*to)),
            Reference::Lang(item) => {
                x::Link::Code { inst: self.inst(Instance::mono(tcx, tcx.require_lang_item(*item, DUMMY_SP))) }
            }
            Reference::Inlined(callee) => {
                let symbol = tcx.symbol_name(concrete.of(*callee)).name;
                x::Link::Name { symbol: self.tables.str(symbol) }
            }
            Reference::ThreadLocal(def) => {
                if !def.is_local() && tcx.needs_thread_local_shim(*def) {
                    let def = ty::InstanceKind::Shim(ty::ShimKind::ThreadLocal(*def));
                    x::Link::Code { inst: self.inst(Instance { def, args: ty::GenericArgs::empty() }) }
                } else {
                    self.statics.insert(*def);
                    x::Link::Static { def: self.tables.def(*def) }
                }
            }
        }
    }

    fn fn_pointer(&mut self, ty: Ty<'tcx>) -> x::Link {
        let ty::FnDef(def, args) = ty.kind() else { unreachable!("{ty} is not a function") };
        let args = args.no_bound_vars().expect("a function pointer has no open binder here");
        let inst = Instance::resolve_for_fn_ptr(self.tcx, self.env, def, args).expect("rustc resolved it before");
        x::Link::Code { inst: self.inst(inst) }
    }

    fn callee(&mut self, concrete: Concrete<'tcx>, ty: Ty<'tcx>, args: &[Ty<'tcx>], tail: bool) -> x::Link {
        let tcx = self.tcx;
        let ty = concrete.of(ty);
        let signature = ty.fn_sig(tcx);
        // Arguments beyond the declared ones only occur with variadic functions.
        let extra = if signature.c_variadic() {
            let declared = signature.inputs().skip_binder().len();
            tcx.mk_type_list_from_iter(args.iter().skip(declared).map(|&ty| concrete.of(ty)))
        } else {
            ty::List::empty()
        };
        let ty::FnDef(def, args) = ty.kind() else {
            let input = self.env.as_query_input((signature, extra));
            let abi = tcx.fn_abi_of_fn_ptr(input).expect("rustc computes this convention too");
            return x::Link::Indirect { abi: self.abi(abi) };
        };
        let args = args.no_bound_vars().expect("a call has no open binder");
        let instance = Instance::expect_resolve(tcx, self.env, def, args, DUMMY_SP);
        if let ty::InstanceKind::Shim(ty::ShimKind::DropGlue(_, None)) = instance.def {
            return x::Link::NoDrop;
        }
        if tail && instance.def.requires_caller_location(tcx) {
            return self.fn_pointer(ty);
        }
        if signature.c_variadic() {
            let abi = self.abi_of(instance, extra).expect("rustc computes this convention too");
            return x::Link::Variadic { inst: self.inst(instance), abi };
        }
        x::Link::Code { inst: self.inst(instance) }
    }

    /// What becomes of the metadata when a pointer to `from` turns into one to `to`.
    fn unsize(&mut self, from: Ty<'tcx>, to: Ty<'tcx>) -> x::Link {
        let tcx = self.tcx;
        let Some((from, to)) = self.unsized_tails(from, to) else {
            self.tables.omit("unsizing coercions of an unknown form", 1);
            return x::Link::Dead;
        };
        match (from.kind(), to.kind()) {
            (ty::Array(_, len), ty::Slice(_)) => {
                x::Link::Length { len: len.try_to_target_usize(tcx).expect("an instance has concrete lengths") }
            }
            (ty::Dynamic(old, _), ty::Dynamic(new, _)) => {
                let target = new.principal_def_id();
                if old.principal_def_id() == target || target.is_none() {
                    return x::Link::SameVtable;
                }
                match tcx.supertrait_vtable_slot((from, to)) {
                    Some(entry) => x::Link::SuperVtable { entry: entry as u32 },
                    None => x::Link::SameVtable,
                }
            }
            (_, ty::Dynamic(of, _)) => {
                let principal = of.principal().map(|of| tcx.instantiate_bound_regions_with_erased(of));
                let memory = tcx.vtable_allocation((from, principal));
                x::Link::Vtable { memory: self.tables.alloc(memory) }
            }
            _ => {
                self.tables.omit("unsizing coercions of an unknown form", 1);
                x::Link::Dead
            }
        }
    }

    fn unsized_tails(&self, from: Ty<'tcx>, to: Ty<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
        let tcx = self.tcx;
        match (from.kind(), to.kind()) {
            (ty::Pat(from, _), ty::Pat(to, _)) => self.unsized_tails(from, to),
            (ty::Ref(_, from, _) | ty::RawPtr(from, _), ty::Ref(_, to, _) | ty::RawPtr(to, _)) => {
                Some(tcx.struct_lockstep_tails_for_codegen(from, to, self.env))
            }
            (ty::Adt(def, from_args), ty::Adt(_, to_args)) => {
                // Such a struct has one field that is not zero-sized and whose type changes.
                def.non_enum_variant().fields.iter().find_map(|field| {
                    let of = |args| tcx.normalize_erasing_regions(self.env, field.ty(tcx, args));
                    let (from, to) = (of(from_args), of(to_args));
                    let sized = tcx.layout_of(self.env.as_query_input(from)).is_ok_and(|layout| !layout.is_zst());
                    if from != to && sized { self.unsized_tails(from, to) } else { None }
                })
            }
            _ => None,
        }
    }

    fn abi_of(&mut self, instance: Instance<'tcx>, extra: &'tcx ty::List<Ty<'tcx>>) -> Option<AbiId> {
        match self.tcx.fn_abi_of_instance(self.env.as_query_input((instance, extra))) {
            Ok(abi) => Some(self.abi(abi)),
            Err(_) => {
                self.tables.omit("calling conventions rustc could not compute", 1);
                None
            }
        }
    }

    fn abi(&mut self, abi: &FnAbi<'tcx, Ty<'tcx>>) -> AbiId {
        let record = x::Abi {
            convention: self.tables.str(&abi.conv.to_string()),
            args: abi.args.iter().map(|arg| self.pass(arg)).collect(),
            ret: self.pass(&abi.ret),
            variadic: abi.c_variadic,
            fixed: abi.fixed_count,
            can_unwind: abi.can_unwind,
        };
        if let Some(&id) = self.abis.get(&record) {
            return id;
        }
        let id = AbiId(self.tables.out.push(&record));
        self.abis.insert(record, id);
        id
    }

    fn pass(&mut self, arg: &ArgAbi<'tcx, Ty<'tcx>>) -> x::Pass {
        let mode = match &arg.mode {
            PassMode::Ignore => x::PassMode::Ignore,
            PassMode::Direct(a) => x::PassMode::Direct { a: attributes(a) },
            PassMode::Pair(a, b) => x::PassMode::Pair { a: attributes(a), b: attributes(b) },
            PassMode::Cast { pad_i32_count, cast } => x::PassMode::Cast {
                pad: u32::from(*pad_i32_count),
                prefix: cast.prefix.iter().map(reg).collect(),
                rest_offset: cast.rest_offset.map(|offset| offset.bytes()),
                rest: reg(&cast.rest.unit),
                total: cast.rest.total.bytes(),
                consecutive: cast.rest.is_consecutive,
            },
            PassMode::Indirect { attrs, address_space: _, mode } => x::PassMode::Indirect {
                a: attributes(attrs),
                on_stack: match mode {
                    IndirectMode::Pointer => None,
                    IndirectMode::OnStack | IndirectMode::AmdgpuKernelArg => Some(arg.layout.size.bytes()),
                },
            },
            PassMode::IndirectUnsized { attrs, meta_attrs } => {
                x::PassMode::IndirectUnsized { a: attributes(attrs), meta: attributes(meta_attrs) }
            }
        };
        x::Pass { ty: self.ty(arg.layout.ty), mode }
    }

    fn memory(&mut self, id: interpret::AllocId) -> x::Alloc {
        let tcx = self.tcx;
        match tcx.global_alloc(id) {
            interpret::GlobalAlloc::Function { instance } => x::Alloc::Function { inst: self.inst(instance) },
            interpret::GlobalAlloc::VTable(ty, predicates) => {
                let principal = predicates.principal().map(|of| tcx.instantiate_bound_regions_with_erased(of));
                let memory = tcx.vtable_allocation((ty, principal));
                x::Alloc::Vtable {
                    ty: self.ty(ty),
                    of: self.tables.predicates(predicates),
                    memory: self.tables.alloc(memory),
                }
            }
            interpret::GlobalAlloc::Static(def) => {
                self.statics.insert(def);
                x::Alloc::Static { def: self.tables.def(def) }
            }
            interpret::GlobalAlloc::TypeId { ty } => x::Alloc::TypeId { ty: self.tables.ty(ty) },
            interpret::GlobalAlloc::Memory(memory) => {
                let memory = memory.inner();
                let all = 0..memory.len();
                let holes = memory
                    .init_mask()
                    .range_as_init_chunks(interpret::alloc_range(abi::Size::ZERO, memory.size()))
                    .filter_map(|chunk| match chunk {
                        interpret::InitChunk::Init(_) => None,
                        interpret::InitChunk::Uninit(hole) => {
                            Some(x::Hole { start: hole.start.bytes(), end: hole.end.bytes() })
                        }
                    })
                    .collect();
                let pointers = memory.provenance().ptrs().iter();
                x::Alloc::Memory {
                    data: self.tables.out.push_bytes(memory.inspect_with_uninit_and_ptr_outside_interpreter(all)),
                    align: memory.align.bytes(),
                    mutable: memory.mutability.is_mut(),
                    pointers: pointers
                        .map(|(at, to)| x::Pointer { at: at.bytes(), to: self.tables.alloc(to.alloc_id()) })
                        .collect(),
                    holes,
                }
            }
        }
    }

    /// Writes the statics found since the last call.
    fn push_statics(&mut self) {
        let tcx = self.tcx;
        while self.tables.out.count::<x::Static>() < self.statics.len() as u32 {
            let def = self.statics[self.tables.out.count::<x::Static>() as usize];
            let instance = Instance::mono(tcx, def);
            let attributes = tcx.codegen_fn_attrs(def);
            let here = def.is_local()
                && !tcx.is_foreign_item(def)
                && self.part.is_none_or(|part| part.contains_item(&MonoItem::Static(def)));
            let memory = here.then(|| tcx.eval_static_initializer(def).ok()).flatten();
            let nested = matches!(tcx.def_kind(def), DefKind::Static { nested: true, .. });
            let ty = (!nested).then(|| instance.ty(tcx, self.env));
            let record = x::Static {
                def: self.tables.def(def),
                ty: ty.map(|ty| self.ty(ty)),
                symbol: self.tables.str(tcx.symbol_name(instance).name),
                memory: memory.map(|memory| self.tables.alloc(tcx.reserve_and_set_memory_alloc(memory))),
                thread_local: tcx.is_thread_local_static(def),
                mutable: tcx.is_mutable_static(def),
                section: attributes.link_section.map(|section| self.tables.symbol(section)),
                used: attributes.flags.intersects(CodegenFnAttrFlags::USED_COMPILER | CodegenFnAttrFlags::USED_LINKER),
                linkage: attributes.linkage.or(attributes.import_linkage).map(linkage),
            };
            self.tables.out.push(&record);
        }
    }

    fn global_asm(&mut self, id: rustc_hir::ItemId) -> x::Item {
        let item = self.tcx.hir_item(id);
        let rustc_hir::ItemKind::GlobalAsm { asm, .. } = item.kind else { unreachable!("not a global asm item") };
        if !crate::phases().checked {
            // Otherwise they are in the body of the item.
            self.tables.omit("operands of global_asm!", asm.operands.len());
        }
        let text: String = asm.template.iter().map(|piece| piece.to_string()).collect();
        x::Item::Asm {
            def: self.tables.def(item.owner_id.to_def_id()),
            text: self.tables.str(&text),
            options: u32::from(asm.options.bits()),
        }
    }

    /// Names the data that rustc writes into a linked output and that is not in the export.
    pub fn omit_linked_data(&mut self) {
        let types = self.tcx.crate_types();
        let session = self.tcx.sess;
        if self.tcx.needs_metadata() && types.iter().any(|kind| *kind != CrateType::Rlib) {
            self.tables.omit("the crate's metadata inside the output", 1);
        }
        let leaf = types.iter().any(|kind| !matches!(kind, CrateType::Rlib | CrateType::ProcMacro));
        if leaf && session.opts.debuginfo != DebugInfo::None && session.target.emit_debug_gdb_scripts {
            self.tables.omit("scripts for the debugger", 1);
        }
    }

    /// The functions that `rustc_codegen_ssa` adds to a linked output and that no instance stands for.
    pub fn shims(&mut self) -> Vec<x::Shim> {
        let tcx = self.tcx;
        let Some(kind) = allocator_kind_for_codegen(tcx) else { return Vec::new() };
        let mut shim = |from: &str, to: Option<String>| x::Shim {
            symbol: self.tables.str(&mangle_internal_symbol(tcx, from)),
            to: to.map(|to| self.tables.str(&mangle_internal_symbol(tcx, &to))),
        };
        let methods = allocator_shim_contents(tcx, kind);
        let methods =
            methods.iter().map(|method| shim(&global_fn_name(method.name), Some(default_fn_name(method.name))));
        let mut shims: Vec<_> = methods.collect();
        shims.push(shim(NO_ALLOC_SHIM_IS_UNSTABLE, None));
        shims
    }

    /// Writes what is only looked up at the end: layouts, structs and enums, and the names of items.
    pub fn finish(mut self) -> (Tables, Option<TyId>) {
        self.drain();
        let tcx = self.tcx;
        let cx = LayoutCx::new(tcx, self.env);
        let mut done = 0;
        while done < self.layouts.len() {
            let ty = self.layouts[done];
            done += 1;
            match tcx.layout_of(self.env.as_query_input(ty)) {
                Ok(layout) => {
                    let record = self.layout(&cx, layout);
                    self.tables.out.push(&record);
                }
                Err(_) => self.tables.omit("layouts rustc could not compute", 1),
            }
        }
        let mut done = 0;
        while done < self.tables.adts.len() {
            let record = self.adt(self.tables.adts[done]);
            self.tables.out.push(&record);
            done += 1;
        }
        let mut done = 0;
        while done < self.tables.defs.len() {
            let def = self.tables.defs[done];
            let (a, b) = tcx.def_path_hash(def).0.split();
            let record = x::Def {
                hash: u128::from(a.as_u64()) | u128::from(b.as_u64()) << 64,
                path: self.tables.str(&with_no_trimmed_paths!(tcx.def_path_str(def))),
                kind: self.tables.str(tcx.def_kind(def).descr(def)),
                local: def.is_local(),
            };
            self.tables.out.push(&record);
            done += 1;
        }
        (self.tables, self.location)
    }

    fn layout(&mut self, cx: &LayoutCx<'tcx>, layout: TyAndLayout<'tcx>) -> x::Layout {
        let variants = match &layout.variants {
            abi::Variants::Empty => x::Variants::None,
            abi::Variants::Single { index } => x::Variants::One { index: index.as_u32() },
            abi::Variants::Multiple { tag, tag_encoding, tag_field, variants } => x::Variants::Many {
                tag: scalar(*tag),
                tag_offset: layout.fields.offset(tag_field.as_usize()).bytes(),
                encoding: match tag_encoding {
                    abi::TagEncoding::Direct => x::TagEncoding::Direct,
                    abi::TagEncoding::Niche { untagged_variant, niche_variants, niche_start } => {
                        x::TagEncoding::Niche {
                            untagged: untagged_variant.as_u32(),
                            first: niche_variants.start.as_u32(),
                            last: niche_variants.last.as_u32(),
                            start: *niche_start,
                        }
                    }
                },
                all: (0..variants.len()).map(|index| self.variant(cx, layout, VariantIdx::from_usize(index))).collect(),
            },
        };
        x::Layout {
            ty: self.tables.ty(layout.ty),
            size: layout.size.bytes(),
            align: layout.align.bytes(),
            sized: layout.is_sized(),
            uninhabited: layout.is_uninhabited(),
            repr: abi_repr(layout.backend_repr),
            shape: self.shape(cx, layout),
            variants,
            niche: layout.largest_niche.map(|niche| x::Niche {
                offset: niche.offset.bytes(),
                kind: scalar_kind(niche.value),
                valid: range(niche.valid_range),
            }),
        }
    }

    fn variant(&mut self, cx: &LayoutCx<'tcx>, layout: TyAndLayout<'tcx>, index: VariantIdx) -> x::VariantLayout {
        let variant = layout.for_variant(cx, index);
        x::VariantLayout {
            size: variant.size.bytes(),
            uninhabited: variant.is_uninhabited(),
            repr: abi_repr(variant.backend_repr),
            discriminant: layout.ty.discriminant_for_variant(self.tcx, index).map(|discriminant| discriminant.val),
            fields: self.placed(cx, variant),
        }
    }

    fn placed(&mut self, cx: &LayoutCx<'tcx>, layout: TyAndLayout<'tcx>) -> Vec<x::Placed> {
        (0..layout.fields.count())
            .map(|index| x::Placed {
                offset: layout.fields.offset(index).bytes(),
                ty: self.ty(layout.field(cx, index).ty),
            })
            .collect()
    }

    fn shape(&mut self, cx: &LayoutCx<'tcx>, layout: TyAndLayout<'tcx>) -> x::Shape {
        match &layout.fields {
            abi::FieldsShape::Primitive => x::Shape::Primitive,
            abi::FieldsShape::Union(count) => {
                x::Shape::Union { fields: (0..count.get()).map(|index| self.ty(layout.field(cx, index).ty)).collect() }
            }
            abi::FieldsShape::Array { stride, count } => {
                x::Shape::Array { stride: stride.bytes(), count: *count, of: self.ty(layout.field(cx, 0).ty) }
            }
            abi::FieldsShape::Arbitrary { .. } => x::Shape::Struct { fields: self.placed(cx, layout) },
        }
    }

    fn adt(&mut self, def: DefId) -> x::Adt {
        let tcx = self.tcx;
        let adt = tcx.adt_def(def);
        let repr = adt.repr();
        let identity = ty::GenericArgs::identity_for_item(tcx, def);
        let variants = adt
            .variants()
            .iter_enumerated()
            .map(|(index, variant)| x::Variant {
                name: self.tables.symbol(variant.name),
                discriminant: if adt.is_enum() { adt.discriminant_for_variant(tcx, index).val } else { 0 },
                fields: (0..variant.fields.len())
                    .map(|field| {
                        let field = &variant.fields[FieldIdx::from_usize(field)];
                        let ty = field.ty(tcx, identity).skip_norm_wip();
                        x::Field { name: self.tables.symbol(field.name), ty: self.tables.ty(ty) }
                    })
                    .collect(),
            })
            .collect();
        x::Adt {
            def: self.tables.def(def),
            kind: match adt.adt_kind() {
                ty::AdtKind::Struct => x::AdtKind::Struct,
                ty::AdtKind::Enum => x::AdtKind::Enum,
                ty::AdtKind::Union => x::AdtKind::Union,
            },
            flags: x::AdtFlags {
                is_box: adt.is_box(),
                phantom_data: adt.is_phantom_data(),
                manually_drop: adt.is_manually_drop(),
                unsafe_cell: adt.is_unsafe_cell(),
                has_drop: adt.has_dtor(tcx),
            },
            repr: x::Repr {
                c: repr.c(),
                transparent: repr.transparent(),
                simd: repr.simd(),
                align: repr.align.map(|align| align.bytes()),
                pack: repr.pack.map(|pack| pack.bytes()),
            },
            variants,
        }
    }

    /// The bodies rustc keeps for the items of this crate, by their definition.
    pub fn local_bodies(tcx: TyCtxt<'tcx>) -> impl Iterator<Item = rustc_hir::def_id::LocalDefId> {
        tcx.mir_keys(()).iter().copied()
    }

    pub fn is_constructor(tcx: TyCtxt<'tcx>, def: rustc_hir::def_id::LocalDefId) -> bool {
        matches!(tcx.def_kind(def), DefKind::Ctor(..))
    }

    pub fn externs(&mut self) -> Vec<x::Extern> {
        let tcx = self.tcx;
        tcx.crates(())
            .iter()
            .filter(|&&krate| krate != LOCAL_CRATE)
            .map(|&krate| x::Extern {
                name: self.tables.symbol(tcx.crate_name(krate)),
                id: tcx.stable_crate_id(krate).as_u64(),
            })
            .collect()
    }
}

/// Replaces the parameters of a body by the arguments of one instance.
#[derive(Clone, Copy)]
struct Concrete<'tcx> {
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
}

impl<'tcx> Concrete<'tcx> {
    fn of<T: ty::TypeFoldable<TyCtxt<'tcx>>>(&self, value: T) -> T {
        let value = EarlyBinder::bind(self.tcx, value);
        self.instance.instantiate_mir_and_normalize_erasing_regions(self.tcx, self.env, value)
    }
}

fn linkage(linkage: rustc_attr_ir::Linkage) -> x::Linkage {
    match linkage {
        rustc_attr_ir::Linkage::External => x::Linkage::External,
        rustc_attr_ir::Linkage::AvailableExternally => x::Linkage::AvailableExternally,
        rustc_attr_ir::Linkage::LinkOnceAny => x::Linkage::LinkOnceAny,
        rustc_attr_ir::Linkage::LinkOnceODR => x::Linkage::LinkOnceOdr,
        rustc_attr_ir::Linkage::WeakAny => x::Linkage::WeakAny,
        rustc_attr_ir::Linkage::WeakODR => x::Linkage::WeakOdr,
        rustc_attr_ir::Linkage::Internal => x::Linkage::Internal,
        rustc_attr_ir::Linkage::ExternalWeak => x::Linkage::ExternalWeak,
    }
}

fn attributes(of: &ArgAttributes) -> x::PassAttributes {
    x::PassAttributes {
        flags: u32::from(of.regular.bits()),
        extend: of.arg_ext.map(|extend| match extend.signedness {
            Signedness::Unsigned => x::Extend::Zero,
            Signedness::Signed => x::Extend::Sign,
        }),
        pointee_size: of.pointee_size.bytes(),
        pointee_align: of.pointee_align.map(|align| align.bytes()),
    }
}

fn reg(of: &Reg) -> x::Reg {
    let kind = match of.kind {
        RegKind::Integer => x::RegKind::Integer,
        RegKind::Float | RegKind::PpcF128 => x::RegKind::Float,
        RegKind::Vector { .. } => x::RegKind::Vector,
    };
    x::Reg { kind, bytes: of.size.bytes() }
}

fn range(of: abi::WrappingRange) -> x::Range {
    x::Range { start: of.start, end: of.end }
}

fn scalar_kind(of: abi::Primitive) -> x::ScalarKind {
    match of {
        abi::Primitive::Bool => x::ScalarKind::Bool,
        abi::Primitive::Int(int, sign) => {
            x::ScalarKind::Int { bytes: int.size().bytes() as u32, signed: matches!(sign, Signedness::Signed) }
        }
        abi::Primitive::Float(float) => x::ScalarKind::Float { bytes: float.size().bytes() as u32 },
        abi::Primitive::Pointer(space) => x::ScalarKind::Pointer { space: space.0 },
    }
}

fn scalar(of: abi::Scalar) -> x::Scalar {
    match of {
        abi::Scalar::Initialized { value, valid_range } => {
            x::Scalar { kind: scalar_kind(value), valid: Some(range(valid_range)) }
        }
        abi::Scalar::Union { value } => x::Scalar { kind: scalar_kind(value), valid: None },
    }
}

fn abi_repr(of: abi::BackendRepr) -> x::AbiRepr {
    match of {
        abi::BackendRepr::Memory { sized: _ } => x::AbiRepr::Memory,
        abi::BackendRepr::Scalar(value) => x::AbiRepr::Scalar { value: scalar(value) },
        abi::BackendRepr::ScalarPair { a, b, b_offset } => {
            x::AbiRepr::Pair { a: scalar(a), b: scalar(b), b_offset: b_offset.bytes() }
        }
        abi::BackendRepr::SimdVector { element, count } => {
            x::AbiRepr::Vector { of: scalar(element), lanes: u64::from(count.as_u32()) }
        }
        abi::BackendRepr::SimdScalableVector { element, count, number_of_vectors } => x::AbiRepr::ScalableVector {
            of: scalar(element),
            lanes: u64::from(count.as_u32()),
            vectors: u32::from(number_of_vectors.0),
        },
    }
}
