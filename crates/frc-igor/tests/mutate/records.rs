//! An export as records that can be changed, the way back to a file, and the search for places that can be changed.

use frc_export::*;

macro_rules! tables {
    ($($field:ident: $record:ident),* $(,)?) => {
        /// The contents of an export.
        #[derive(Clone)]
        pub struct Records {
            pub crate_id: u64,
            pub strings: Vec<String>,
            pub bytes: Vec<u8>,
            $(pub $field: Vec<$record>),*
        }

        impl Records {
            pub fn read(file: &[u8]) -> Records {
                let export = Export::open(file).unwrap();
                let bytes = export.sizes().find(|(name, _)| *name == "bytes").map_or(0, |(_, len)| len as u64);
                Records {
                    crate_id: export.crate_id,
                    strings: (0..export.strings()).map(|id| export.str(StrId(id)).unwrap().to_owned()).collect(),
                    bytes: export.bytes(Bytes { start: 0, len: bytes }).unwrap().to_owned(),
                    $($field: export.all().unwrap()),*
                }
            }

            pub fn write(&self) -> Vec<u8> {
                let mut out = Builder::default();
                self.strings.iter().for_each(|text| _ = out.push_str(text));
                out.push_bytes(&self.bytes);
                $(self.$field.iter().for_each(|one| _ = out.push(one));)*
                out.finish(self.crate_id)
            }
        }
    };
}

tables! {
    metas: Meta, rejections: Rejection, files: File, spans: Span, defs: Def, types: Type, adts: Adt,
    layouts: Layout, consts: Const, allocs: Alloc, statics: Static, abis: Abi, bodies: Body, instances: Instance,
    units: Unit, callers: Caller,
}

/// A record of a table.
pub fn record(table: &'static str, index: usize) -> At {
    At::Record(table, index as u32)
}

/// A statement of a body, or its end, for the first instance that is made from the body.
#[derive(Clone, Copy, Debug)]
pub struct Site {
    pub inst: usize,
    pub body: usize,
    pub block: usize,
    pub statement: usize,
}

impl Site {
    /// As a flaw names it that only this instance has.
    pub fn one(self) -> At {
        self.at(Some(InstId(self.inst as u32)))
    }

    /// As a flaw names it that every instance has.
    pub fn all(self) -> At {
        self.at(None)
    }

    fn at(self, inst: Option<InstId>) -> At {
        let (body, block) = (BodyId(self.body as u32), Block(self.block as u32));
        At::Code { body, inst, block, statement: self.statement as u32 }
    }
}

/// An instance with its body, to look at.
#[derive(Clone, Copy)]
pub struct Seen<'f> {
    pub file: &'f Records,
    pub instance: &'f Instance,
    pub filled: &'f Filled,
    pub body: &'f Body,
}

impl<'f> Seen<'f> {
    pub fn slot(self, slot: TySlot) -> TyId {
        self.filled.types[slot.index()]
    }

    pub fn ty(self, ty: TyId) -> &'f Type {
        &self.file.types[ty.index()]
    }

    pub fn link(self, slot: LinkSlot) -> &'f Link {
        &self.filled.links[slot.index()]
    }

    /// The types that the steps to a place start from, and at the end that of the place.
    pub fn way(self, place: &Place) -> Vec<TyId> {
        let mut way = vec![self.slot(self.body.locals[place.local.index()].ty)];
        for step in &place.projection {
            let from = way[way.len() - 1];
            way.push(match step {
                Projection::Deref => match self.ty(from) {
                    Type::Ref { to, .. } | Type::RawPtr { to, .. } => *to,
                    other => panic!("no pointer: {other:?}"), // ubs:ignore - only tests use this
                },
                Projection::Index { .. } | Projection::ConstantIndex { .. } => match self.ty(from) {
                    Type::Array { of, .. } | Type::Slice { of } => *of,
                    other => panic!("no elements: {other:?}"), // ubs:ignore - only tests use this
                },
                Projection::Field { ty, .. }
                | Projection::Subslice { ty, .. }
                | Projection::OpaqueCast { ty }
                | Projection::UnwrapBinder { ty } => self.slot(*ty),
                _ => from,
            });
        }
        way
    }

    pub fn place(self, place: &Place) -> TyId {
        *self.way(place).last().unwrap()
    }

    /// The type of an operand, if it is a place or a constant.
    pub fn operand(self, operand: &Operand) -> Option<TyId> {
        match operand {
            Operand::Copy { place } | Operand::Move { place } => Some(self.place(place)),
            Operand::Const { value } => self.file.consts[self.filled.consts[value.index()].index()].ty,
            Operand::Check { .. } => None,
        }
    }
}

/// An operand that reads a place.
pub fn copy(place: &Place) -> Operand {
    Operand::Copy { place: place.clone() }
}

/// An assignment.
pub fn assign(to: &Place, value: Rvalue) -> StatementKind {
    StatementKind::Assign { to: to.clone(), value }
}

/// The place that an operand reads.
pub fn place_of(operand: &mut Operand) -> Option<&mut Place> {
    match operand {
        Operand::Copy { place } | Operand::Move { place } => Some(place),
        _ => None,
    }
}

// Searches. Each finds the place with the number `n` among those that are asked for, so that whoever counts up gets all.
impl Records {
    pub fn layout(&self, n: usize, wanted: impl Fn(&Layout, &Type) -> bool) -> Option<usize> {
        let fits = |at: &usize| wanted(&self.layouts[*at], &self.types[self.layouts[*at].ty.index()]);
        (0..self.layouts.len()).filter(fits).nth(n)
    }

    pub fn constant(&self, n: usize, wanted: impl Fn(&ConstValue, Option<&Type>) -> bool) -> Option<usize> {
        let fits = |at: &usize| {
            let Const { ty, value } = &self.consts[*at];
            wanted(value, ty.map(|ty| &self.types[ty.index()])) && ty.is_some_and(|ty| self.layout_of(ty).is_some())
        };
        (0..self.consts.len()).filter(fits).nth(n)
    }

    pub fn instance(&self, n: usize, wanted: impl Fn(&Instance) -> bool) -> Option<usize> {
        (0..self.instances.len()).filter(|at| wanted(&self.instances[*at])).nth(n)
    }

    /// The first instance of each body, with the body, in the order of the bodies.
    pub fn made(&self) -> Vec<(usize, usize)> {
        let mut first = vec![None; self.bodies.len()];
        for (inst, instance) in self.instances.iter().enumerate() {
            if let Some(filled) = &instance.filled {
                first[filled.body.index()].get_or_insert(inst);
            }
        }
        first.into_iter().enumerate().filter_map(|(body, inst)| Some((inst?, body))).collect()
    }

    /// A body with its first instance.
    pub fn body(&self, n: usize, wanted: impl Fn(Seen) -> bool) -> Option<Site> {
        let mut made = self.made().into_iter();
        let (inst, body) = made.by_ref().filter(|(inst, _)| wanted(self.seen(*inst))).nth(n)?;
        Some(Site { inst, body, block: 0, statement: 0 })
    }

    pub fn seen(&self, inst: usize) -> Seen<'_> {
        let instance = &self.instances[inst];
        let filled = instance.filled.as_ref().unwrap();
        Seen { file: self, instance, filled, body: &self.bodies[filled.body.index()] }
    }

    /// The blocks that run as far as `rustc` says, and the instance that they belong to.
    fn blocks(&self) -> impl Iterator<Item = (Site, Seen<'_>, &BlockData)> {
        self.made().into_iter().flat_map(move |(inst, body)| {
            let seen = self.seen(inst);
            let live = (0..).map(Block).zip(&seen.body.blocks).filter(|(at, _)| !seen.filled.dead.contains(at));
            live.map(move |(at, block)| (Site { inst, body, block: at.index(), statement: 0 }, seen, block))
        })
    }

    /// The end of a block.
    pub fn end(&self, n: usize, wanted: impl Fn(Seen, &BlockData, &TerminatorKind) -> bool) -> Option<Site> {
        let mut found = self.blocks().filter(|(_, seen, block)| wanted(*seen, block, &block.end.kind));
        let (site, _, block) = found.nth(n)?;
        Some(Site { statement: block.statements.len(), ..site })
    }

    pub fn statement(&self, n: usize, wanted: impl Fn(Seen, &StatementKind) -> bool) -> Option<Site> {
        let all = self.blocks().flat_map(|(site, seen, block)| {
            block.statements.iter().enumerate().map(move |(at, one)| (Site { statement: at, ..site }, seen, one))
        });
        all.filter(|(_, seen, one)| wanted(*seen, &one.kind)).map(|(site, ..)| site).nth(n)
    }

    /// An assignment, by its value and the type that the value gets.
    pub fn value(&self, n: usize, wanted: impl Fn(Seen, &Rvalue, TyId) -> bool) -> Option<Site> {
        self.statement(n, |seen, kind| match kind {
            StatementKind::Assign { to, value } => wanted(seen, value, seen.place(to)),
            _ => false,
        })
    }

    /// An assignment of what is in some place that several steps lead to, by the steps and the types that they start from.
    pub fn steps(&self, n: usize, wanted: impl Fn(Seen, &Projection, TyId) -> bool) -> Option<(Site, usize)> {
        let step_of = |seen: Seen, value: &Rvalue| match value {
            Rvalue::Use { value: Operand::Copy { place } | Operand::Move { place } } => {
                let way = seen.way(place);
                place.projection.iter().zip(way).position(|(step, from)| wanted(seen, step, from))
            }
            _ => None,
        };
        let site = self.value(n, |seen, value, _| step_of(seen, value).is_some())?;
        let StatementKind::Assign { value, .. } = self.kind(site) else { return None };
        Some((site, step_of(self.seen(site.inst), value)?))
    }

    fn kind(&self, site: Site) -> &StatementKind {
        &self.bodies[site.body].blocks[site.block].statements[site.statement].kind
    }

    pub fn end_of(&self, site: Site) -> &TerminatorKind {
        &self.bodies[site.body].blocks[site.block].end.kind
    }

    /// The value that an assignment stores.
    pub fn assignment_of(&self, site: Site) -> &Rvalue {
        match self.kind(site) {
            StatementKind::Assign { value, .. } => value,
            other => panic!("no assignment: {other:?}"), // ubs:ignore - only tests use this
        }
    }
}

// Changes.
impl Records {
    pub fn end_mut(&mut self, site: Site) -> &mut TerminatorKind {
        &mut self.bodies[site.body].blocks[site.block].end.kind
    }

    pub fn statement_mut(&mut self, site: Site) -> &mut StatementKind {
        &mut self.bodies[site.body].blocks[site.block].statements[site.statement].kind
    }

    pub fn assignment(&mut self, site: Site) -> (&mut Place, &mut Rvalue) {
        match self.statement_mut(site) {
            StatementKind::Assign { to, value } => (to, value),
            other => panic!("no assignment: {other:?}"), // ubs:ignore - only tests use this
        }
    }

    /// The steps to the place whose contents an assignment copies.
    pub fn steps_mut(&mut self, site: Site) -> &mut Vec<Projection> {
        match self.assignment(site).1 {
            Rvalue::Use { value } => &mut place_of(value).unwrap().projection,
            other => panic!("no copy: {other:?}"), // ubs:ignore - only tests use this
        }
    }

    pub fn filled(&mut self, site: Site) -> &mut Filled {
        self.instances[site.inst].filled.as_mut().unwrap()
    }

    /// Lets a slot of an instance lead to something else.
    pub fn relink(&mut self, site: Site, slot: LinkSlot, to: Link) {
        self.filled(site).links[slot.index()] = to;
    }

    /// Puts a statement before the one at this place.
    pub fn insert(&mut self, site: Site, kind: StatementKind) {
        let block = &mut self.bodies[site.body].blocks[site.block];
        let (span, scope) = (block.end.span, block.end.scope);
        block.statements.insert(site.statement, Statement { span, scope, kind });
    }

    /// The instances that are made from a body.
    fn all_of(&mut self, body: usize) -> impl Iterator<Item = &mut Filled> {
        self.instances.iter_mut().filter_map(|one| one.filled.as_mut()).filter(move |one| one.body.index() == body)
    }

    /// A new slot of a body for a type without parameters.
    pub fn slot(&mut self, body: usize, ty: TyId) -> TySlot {
        self.bodies[body].types.push(ty);
        self.all_of(body).for_each(|one| one.types.push(ty));
        TySlot(self.bodies[body].types.len() as u32 - 1)
    }

    /// A new slot of a body for a constant without parameters.
    pub fn constant_slot(&mut self, body: usize, id: ConstId) -> ConstSlot {
        self.bodies[body].consts.push(id);
        self.all_of(body).for_each(|one| one.consts.push(id));
        ConstSlot(self.bodies[body].consts.len() as u32 - 1)
    }

    /// A new slot of a body for a link, which is the same for all instances.
    pub fn link_slot(&mut self, body: usize, kind: LinkKind, to: &Link) -> LinkSlot {
        self.bodies[body].links.push(kind);
        self.all_of(body).for_each(|one| one.links.push(to.clone()));
        LinkSlot(self.bodies[body].links.len() as u32 - 1)
    }

    /// A new local without a value.
    pub fn local(&mut self, body: usize, ty: TyId) -> Place {
        let ty = self.slot(body, ty);
        let body = &mut self.bodies[body];
        let first = body.locals[0];
        body.locals.push(LocalDecl { ty, ..first });
        Place { local: Local(body.locals.len() as u32 - 1), projection: Vec::new() }
    }

    /// The convention of an instance as one that nobody else has.
    pub fn own_abi(&mut self, inst: usize) -> &mut Abi {
        let old = self.abis[self.instances[inst].abi.unwrap().index()].clone();
        self.abis.push(old);
        self.instances[inst].abi = Some(AbiId(self.abis.len() as u32 - 1));
        self.abis.last_mut().unwrap()
    }

    pub fn push_type(&mut self, ty: Type) -> TyId {
        self.types.push(ty);
        TyId(self.types.len() as u32 - 1)
    }

    pub fn push_const(&mut self, ty: Option<TyId>, value: ConstValue) -> ConstId {
        self.consts.push(Const { ty, value });
        ConstId(self.consts.len() as u32 - 1)
    }

    /// A number of a type that has a layout.
    pub fn number(&mut self, ty: TyId, bits: u128) -> ConstId {
        let bytes = self.layouts.iter().find(|one| one.ty == ty).unwrap().size as u32;
        self.push_const(Some(ty), ConstValue::Bits { bytes, bits })
    }
}

// Types to change something to. Those that an export does not have are added to it.
impl Records {
    /// The first type with a layout for which this holds.
    pub fn laid(&self, wanted: impl Fn(&Type, &Layout) -> bool) -> Option<TyId> {
        self.layouts.iter().find(|one| wanted(&self.types[one.ty.index()], one)).map(|one| one.ty)
    }

    /// Something else than a static.
    pub fn no_static(&self) -> DefId {
        let ids = (0..self.defs.len() as u32).map(DefId);
        ids.into_iter().find(|id| self.statics.iter().all(|one| one.def != *id)).expect("crates have functions")
    }

    pub fn layout_of(&self, ty: TyId) -> Option<&Layout> {
        self.layouts.iter().find(|one| one.ty == ty)
    }

    pub fn size(&self, ty: TyId) -> u64 {
        self.layout_of(ty).map_or(0, |layout| layout.size)
    }

    pub fn adt_of(&self, ty: TyId) -> Option<&Adt> {
        match &self.types[ty.index()] {
            Type::Adt { def, .. } => self.adts.iter().find(|one| one.def == *def),
            _ => None,
        }
    }

    /// A type that travels in one register: a number, or a pointer that carries nothing.
    pub fn simple(&mut self, ty: Type) -> TyId {
        if let Some(ty) = self.laid(|one, _| *one == ty) {
            return ty;
        }
        let word = self.metas[0].pointer_bytes;
        let int = |bytes: u32, signed| {
            let end = u128::MAX >> (128 - 8 * bytes);
            (bytes, ScalarKind::Int { bytes, signed }, Some(Range { start: 0, end }))
        };
        let (bytes, kind, valid) = match ty {
            Type::Bool => (1, ScalarKind::Bool, Some(Range { start: 0, end: 1 })),
            Type::Int { bytes } => int(bytes, true),
            Type::Uint { bytes } => int(bytes, false),
            Type::Isize => int(word, true),
            Type::Usize => int(word, false),
            Type::Float { bytes } => (bytes, ScalarKind::Float { bytes }, None),
            Type::Ref { .. } | Type::RawPtr { .. } | Type::FnPtr { .. } => {
                (word, ScalarKind::Pointer { space: 0 }, None)
            }
            other => panic!("{other:?} is not simple"), // ubs:ignore - only tests use this
        };
        let ty = self.push_type(ty);
        let size = bytes.into();
        self.layouts.push(Layout {
            ty,
            size,
            align: size,
            sized: true,
            uninhabited: false,
            repr: AbiRepr::Scalar { value: Scalar { kind, valid } },
            shape: Shape::Primitive,
            variants: Variants::One { index: 0 },
            niche: None,
        });
        ty
    }

    pub fn u32_(&mut self) -> TyId {
        self.simple(Type::Uint { bytes: 4 })
    }

    pub fn f64_(&mut self) -> TyId {
        self.simple(Type::Float { bytes: 8 })
    }

    pub fn usize_(&mut self) -> TyId {
        self.simple(Type::Usize)
    }

    pub fn bool_(&mut self) -> TyId {
        self.simple(Type::Bool)
    }

    /// `*mut` or `*const` to something that the pointer carries nothing for.
    pub fn raw(&mut self, to: TyId, mutable: bool) -> TyId {
        self.simple(Type::RawPtr { to, mutable })
    }

    pub fn reference(&mut self, to: TyId, mutable: bool) -> TyId {
        self.simple(Type::Ref { region: Region::Erased, to, mutable })
    }

    /// Another number than this type.
    pub fn other(&mut self, than: TyId) -> TyId {
        if self.types[than.index()] == (Type::Uint { bytes: 4 }) {
            self.simple(Type::Uint { bytes: 1 })
        } else {
            self.u32_()
        }
    }

    /// A type that only a caller could know, so that it has no layout.
    pub fn unknown(&mut self) -> TyId {
        self.push_type(Type::Param { index: 999, name: StrId(0) })
    }

    pub fn array(&mut self, of: TyId, count: u64) -> TyId {
        let usize_ = self.usize_();
        let len = self.number(usize_, count.into());
        let element = self.layout_of(of).unwrap().clone();
        let ty = self.push_type(Type::Array { of, len });
        self.layouts.push(Layout {
            ty,
            size: element.size * count,
            repr: AbiRepr::Memory,
            shape: Shape::Array { stride: element.size, count, of },
            variants: Variants::One { index: 0 },
            niche: None,
            ..element
        });
        ty
    }

    /// A type that travels in memory.
    pub fn large(&mut self) -> TyId {
        let u32_ = self.u32_();
        self.array(u32_, 9)
    }

    /// A function that cannot be called, because every compiler has the code of it. Nothing for a crate without functions.
    pub fn built_in(&mut self) -> Option<InstId> {
        let found = self.instances.iter().position(|one| one.symbol.is_none() && one.abi.is_none());
        if found.is_none() {
            let abi = self.abis.first()?.convention;
            let sig = Signature { inputs: Vec::new(), output: self.u32_(), abi, unsafe_: false, variadic: false };
            let mut new = self.instances.first()?.clone();
            (new.code, new.symbol, new.abi) = (Code::Intrinsic { def: new.code.def() }, None, None);
            (new.here, new.filled, new.sig) = (false, None, Some(sig));
            self.instances.push(new);
        }
        Some(InstId(found.unwrap_or(self.instances.len() - 1) as u32))
    }
}

const PLAIN: PassAttributes = PassAttributes { flags: 0, extend: None, pointee_size: 0, pointee_align: None };

/// How something travels in one register.
pub fn direct(ty: TyId) -> Pass {
    Pass { ty, mode: PassMode::Direct { a: PLAIN } }
}

/// How something travels in memory of the caller.
pub fn indirect(ty: TyId, on_stack: Option<u64>) -> Pass {
    Pass { ty, mode: PassMode::Indirect { a: PLAIN, on_stack } }
}
