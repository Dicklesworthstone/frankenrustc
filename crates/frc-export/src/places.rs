//! Whether an export says where everything is that its instances touch.
//!
//! [`Export::check`] shows that references lead somewhere. This check shows that they suffice: it follows every place in
//! every instance from the type of its local, step by step, and finds each field in the layout of the type before it.
//! Whatever is loaded, stored, copied or stepped over must have a layout as well, and every call that hands on a location
//! must have a [`Caller`].

use std::any::Any;
use std::collections::{HashMap, HashSet};

use crate::*;

/// Follows all places that can be reached. Returns how many there are, or the first that leads nowhere.
pub fn check(x: &Export<'_>) -> Result<usize, String> {
    let fault = |fault: Fault| fault.to_string();
    let mut types = Types { types: Vec::new(), consts: Vec::new(), layouts: HashMap::new() };
    for ty in x.table::<Type>().iter() {
        types.types.push(ty.map_err(fault)?);
    }
    for value in x.table::<Const>().iter() {
        types.consts.push(value.map_err(fault)?.ty);
    }
    for layout in x.table::<Layout>().iter() {
        let layout = layout.map_err(fault)?;
        types.layouts.insert(layout.ty, layout);
    }
    let mut callers = HashSet::new();
    for caller in x.table::<Caller>().iter() {
        callers.insert(caller.map_err(fault)?.span);
    }
    if !callers.is_empty() {
        types.layout(x.meta().map_err(fault)?.location.ok_or("callers, but no type for their locations")?)?;
    }
    let mut instances = Vec::new();
    for instance in x.table::<Instance>().iter() {
        instances.push(instance.map_err(fault)?);
    }
    let mut found = 0;
    for (id, instance) in (0..).zip(&instances) {
        let Some(filled) = &instance.filled else { continue };
        let body = x.table::<Body>().get(filled.body.0).map_err(fault)?;
        let here = Here { types: &types, body: &body, filled };
        let (mut wrong, mut unknown) = (None, None);
        let mut see = |part: &dyn Part| {
            let part = part as &dyn Any;
            let result = if let Some(place) = part.downcast_ref::<Place>() {
                found += 1;
                here.place(place).map(|_| ()).map_err(|why| format!("{place:?}: {why}"))
            } else if let Some(operand @ Operand::Const { .. }) = part.downcast_ref::<Operand>() {
                here.operand(operand).map(|_| ()).map_err(|why| format!("{operand:?}: {why}"))
            } else if let Some(Rvalue::Binary { op: Binary::Offset, a, .. }) = part.downcast_ref::<Rvalue>() {
                here.behind(a).map_err(|why| format!("offset from {a:?}: {why}"))
            } else if let Some(StatementKind::CopyNonOverlapping { from, .. }) = part.downcast_ref::<StatementKind>() {
                here.behind(from).map_err(|why| format!("copy from {from:?}: {why}"))
            } else {
                return;
            };
            if let Err(why) = result {
                wrong.get_or_insert(why);
            }
        };
        body.variables.visit(&mut see);
        for (number, block) in (0..).zip(&body.blocks) {
            if !filled.dead.contains(&Block(number)) {
                block.visit(&mut see);
                let (link, span) = match &block.end.kind {
                    TerminatorKind::Call { link, fn_span, .. } => (link, *fn_span),
                    TerminatorKind::Assert { link, .. } => (link, block.end.span),
                    _ => continue,
                };
                let hands_on = match filled.links.get(link.index()) {
                    Some(Link::Code { inst } | Link::Variadic { inst, .. }) => {
                        instances.get(inst.index()).is_some_and(|callee| callee.track_caller)
                    }
                    _ => false,
                };
                let span = body.caller(instance.track_caller, span, block.end.scope).filter(|_| hands_on);
                if let Some(span) = span.filter(|span| !callers.contains(span)) {
                    unknown.get_or_insert(format!(
                        "the call in block {number} hands on a location, but {span:?} has none"
                    ));
                }
            }
        }
        if let Some(why) = wrong.or(unknown) {
            return Err(format!("{}: {why}", text::instance(x, InstId(id)).map_err(fault)?));
        }
    }
    Ok(found)
}

struct Types {
    types: Vec<Type>,
    consts: Vec<Option<TyId>>,
    layouts: HashMap<TyId, Layout>,
}

impl Types {
    fn layout(&self, ty: TyId) -> Result<&Layout, String> {
        self.layouts.get(&ty).ok_or_else(|| format!("{ty:?} has no layout"))
    }

    fn pointee(&self, ty: TyId) -> Result<TyId, String> {
        match self.types.get(ty.index()) {
            Some(Type::Ref { to, .. } | Type::RawPtr { to, .. }) => Ok(*to),
            other => Err(format!("{ty:?} is no pointer but {other:?}")),
        }
    }

    /// The types of the fields that have an offset, in one variant or outside of all. Nothing for a variant that no
    /// value can have.
    fn fields(&self, ty: TyId, variant: Option<u32>) -> Result<Option<Vec<TyId>>, String> {
        let layout = self.layout(ty)?;
        let placed = |fields: &[Placed]| Some(fields.iter().map(|field| field.ty).collect());
        match (variant, &layout.variants) {
            (Some(at), Variants::Many { all, .. }) => match all.get(at as usize) {
                Some(variant) => Ok(placed(&variant.fields)),
                None => Err(format!("{ty:?} has no variant {at}")),
            },
            (Some(_), Variants::None) => Ok(None),
            (Some(at), Variants::One { index }) if at != *index => Ok(None),
            _ => match &layout.shape {
                Shape::Struct { fields } => Ok(placed(fields)),
                Shape::Union { fields } => Ok(Some(fields.clone())),
                other => Err(format!("{ty:?} has no fields but is {other:?}")),
            },
        }
    }
}

/// One instance.
struct Here<'a> {
    types: &'a Types,
    body: &'a Body,
    filled: &'a Filled,
}

impl Here<'_> {
    fn slot(&self, slot: TySlot) -> Result<TyId, String> {
        self.filled.types.get(slot.index()).copied().ok_or_else(|| format!("no {slot:?}"))
    }

    /// The type of the elements of an array or a slice, and how many there are.
    fn elements(&self, ty: TyId) -> Result<(TyId, u64), String> {
        match &self.types.layout(ty)?.shape {
            Shape::Array { of, count, .. } => Ok((*of, *count)),
            other => Err(format!("{ty:?} has no elements but is {other:?}")),
        }
    }

    /// The type of a place, if every step on the way to it has a layout.
    fn place(&self, place: &Place) -> Result<TyId, String> {
        let local = self.body.locals.get(place.local.index()).ok_or("no such local")?;
        let mut ty = self.slot(local.ty)?;
        let mut variant = None;
        for step in &place.projection {
            let within = variant.take();
            ty = match step {
                Projection::Deref => self.types.pointee(ty)?,
                Projection::Field { index, ty: declared } => {
                    let declared = self.slot(*declared)?;
                    if let Some(fields) = self.types.fields(ty, within)? {
                        match fields.get(*index as usize) {
                            Some(found) if *found == declared => {}
                            Some(found) => return Err(format!("field {index} is {found:?}, not {declared:?}")),
                            None => return Err(format!("{ty:?} has {} fields, but no number {index}", fields.len())),
                        }
                    }
                    declared
                }
                Projection::Index { .. } | Projection::ConstantIndex { .. } => self.elements(ty)?.0,
                Projection::Subslice { from, to, from_end, ty: declared } => {
                    let declared = self.slot(*declared)?;
                    let ((of, count), (part_of, part)) = (self.elements(ty)?, self.elements(declared)?);
                    // The length of a slice is not known here, and its part is a slice as well.
                    let fits =
                        if *from_end { ty == declared } else { count >= *to && to.checked_sub(*from) == Some(part) };
                    if of != part_of || !fits {
                        return Err(format!("elements {from} to {to} of {ty:?} are not {declared:?}"));
                    }
                    declared
                }
                Projection::Downcast { variant: to } => {
                    variant = Some(*to);
                    ty
                }
                Projection::UnwrapBinder { ty } | Projection::OpaqueCast { ty } => self.slot(*ty)?,
                step => return Err(format!("{step:?} has no meaning in a runtime body")),
            };
        }
        self.types.layout(ty)?;
        Ok(ty)
    }

    fn operand(&self, operand: &Operand) -> Result<Option<TyId>, String> {
        match operand {
            Operand::Copy { place } | Operand::Move { place } => self.place(place).map(Some),
            Operand::Const { value } => {
                let value = self.filled.consts.get(value.index()).ok_or("no such constant slot")?;
                let ty = self.types.consts.get(value.index()).ok_or("no such constant")?;
                ty.map(|ty| self.types.layout(ty).map(|_| ty)).transpose()
            }
            Operand::Check { .. } => Ok(None),
        }
    }

    /// Requires the layout of what an operand points to.
    fn behind(&self, pointer: &Operand) -> Result<(), String> {
        let ty = self.operand(pointer)?.ok_or("not a pointer")?;
        self.types.layout(self.types.pointee(ty)?).map(|_| ())
    }
}
