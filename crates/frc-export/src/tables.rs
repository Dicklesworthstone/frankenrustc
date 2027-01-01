//! What everybody who makes code from an export asks for all the time, decoded once.

use std::collections::HashMap;

use crate::check::{Checker, Flaw, Found};
use crate::{Abi, Adt, Alloc, Body, BodyId, Const, DefId, Export, Fault, InstId, Instance, Layout, Meta, Phase};
use crate::{StrId, TyId, Type};

/// The tables that a number of the export leads into. Threads can share them.
pub struct Tables<'a> {
    pub export: Export<'a>,
    pub meta: Meta,
    pub types: Vec<Type>,
    /// One for each type.
    layouts: Vec<Option<Layout>>,
    adts: HashMap<DefId, Adt>,
    pub consts: Vec<Const>,
    pub allocs: Vec<Alloc>,
    pub abis: Vec<Abi>,
    pub instances: Vec<Instance>,
}

impl<'a> Tables<'a> {
    /// Takes an export whose references lead somewhere, which [`Export::check`] shows.
    pub fn new(export: Export<'a>) -> Result<Self, Fault> {
        let types: Vec<Type> = export.all()?;
        let mut layouts = Vec::new();
        layouts.resize_with(types.len(), || None);
        for layout in export.table::<Layout>().iter() {
            let layout = layout?;
            let at = layout.ty.index();
            layouts[at] = Some(layout);
        }
        Ok(Tables {
            meta: export.meta()?,
            types,
            layouts,
            adts: export.table::<Adt>().iter().map(|adt| adt.map(|adt| (adt.def, adt))).collect::<Result<_, _>>()?,
            consts: export.all()?,
            allocs: export.all()?,
            abis: export.all()?,
            instances: export.all()?,
            export,
        })
    }

    /// Takes an export from a file, if it keeps to every [`Rule`](crate::Rule). Also says how much there was to check.
    pub fn checked(export: Export<'a>) -> Result<(Self, Found), Flaw> {
        Tables::checked_by(export, |checker| checker.all())
    }

    /// The same, for callers that have several threads for the bodies.
    pub fn checked_by<R>(
        export: Export<'a>,
        bodies: impl FnOnce(&Checker<'_, 'a>) -> Result<R, Flaw>,
    ) -> Result<(Self, R), Flaw> {
        export.check()?;
        let tables = Tables::new(export)?;
        let found = bodies(&Checker::new(&tables)?)?;
        Ok((tables, found))
    }

    /// A body, if it is in its final form. Nothing keeps it: bodies are the largest part of an export, and most of them are
    /// wanted once or never.
    pub fn body(&self, id: BodyId) -> Result<Option<Body>, Fault> {
        let body = self.export.table::<Body>().get(id.0)?;
        Ok((body.phase == Phase::Runtime).then_some(body))
    }

    /// The instances that this crate has the code of.
    pub fn here(&self) -> impl Iterator<Item = InstId> {
        (0..).map(InstId).zip(&self.instances).filter(|(_, instance)| instance.filled.is_some()).map(|(id, _)| id)
    }

    pub fn str(&self, id: StrId) -> &'a str {
        self.export.str(id).unwrap_or("")
    }

    /// The name of a function or a static for the linker. A mark at the start only tells LLVM that the name is complete.
    pub fn symbol(&self, id: StrId) -> &'a str {
        let name = self.str(id);
        name.strip_prefix('\u{1}').unwrap_or(name)
    }

    pub fn layout(&self, ty: TyId) -> Option<&Layout> {
        self.layouts[ty.index()].as_ref()
    }

    /// What a struct, enum or union was declared with.
    pub fn adt(&self, def: DefId) -> Option<&Adt> {
        self.adts.get(&def)
    }

    /// The alignment that no field of a `repr(packed)` struct exceeds.
    pub fn pack(&self, ty: TyId) -> Option<u64> {
        match &self.types[ty.index()] {
            Type::Adt { def, .. } => self.adt(*def).and_then(|adt| adt.repr.pack),
            _ => None,
        }
    }

    /// The discriminant that a variant was declared with, if the type has such a variant.
    pub fn declared(&self, ty: TyId, variant: u32) -> Option<u128> {
        match &self.types[ty.index()] {
            Type::Adt { def, .. } => self.adt(*def)?.variants.get(variant as usize).map(|one| one.discriminant),
            _ => None,
        }
    }

    /// What a reference or raw pointer points to.
    pub fn pointee(&self, ty: TyId) -> Option<TyId> {
        match self.types[ty.index()] {
            Type::Ref { to, .. } | Type::RawPtr { to, .. } => Some(to),
            _ => None,
        }
    }

    /// Whether a panic unwinds. Otherwise it ends the program.
    pub fn unwinds(&self) -> bool {
        self.meta.personality.is_some()
    }
}
