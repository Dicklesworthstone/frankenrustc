//! Faults in the tables of an export: everything that is not in a body.

use frc_export::*;

use crate::Fault;
use crate::records::{Records, direct, indirect, record};

/// Whether a type is declared with fields, and how they lie is up to `rustc`.
fn is_struct(layout: &Layout, ty: &Type) -> bool {
    matches!(ty, Type::Adt { .. } | Type::Tuple { .. }) && matches!(layout.shape, Shape::Struct { .. })
}

fn fields(layout: &mut Layout) -> &mut Vec<Placed> {
    match &mut layout.shape {
        Shape::Struct { fields } => fields,
        other => panic!("no fields: {other:?}"), // ubs:ignore - only tests use this
    }
}

/// Whether it is a closure that has captured one thing. Nobody has declared what the type of that is.
pub fn only_holds_one(layout: &Layout, ty: &Type) -> bool {
    let holds_one = matches!(&layout.shape, Shape::Struct { fields } if fields.len() == 1);
    holds_one && layout.size > 0 && matches!(ty, Type::Closure { .. })
}

/// A layout that is in no other one. If it has a fault, the others are still good.
fn nobodys_part(f: &Records, n: usize, wanted: impl Fn(&Layout, &Type) -> bool) -> Option<usize> {
    let is_in = |ty: TyId, other: &Layout| {
        other.ty != ty
            && match &other.shape {
                Shape::Primitive => false,
                Shape::Struct { fields } => fields.iter().any(|field| field.ty == ty),
                Shape::Union { fields } => fields.contains(&ty),
                Shape::Array { of, .. } => *of == ty,
            }
    };
    let in_a_variant = |ty: TyId, other: &Layout| match &other.variants {
        Variants::Many { all, .. } => all.iter().flat_map(|one| &one.fields).any(|field| field.ty == ty),
        _ => false,
    };
    let is_free = |ty| !f.layouts.iter().any(|other| is_in(ty, other) || in_a_variant(ty, other));
    (0..).map_while(|n| f.layout(n, &wanted)).filter(|at| is_free(f.layouts[*at].ty)).nth(n)
}

fn is_many(layout: &Layout) -> bool {
    matches!(layout.variants, Variants::Many { .. })
}

/// Memory that holds a list of functions: the number of the list, and that of the memory.
fn functions(f: &Records, n: usize) -> Option<(usize, usize)> {
    let lists = f.allocs.iter().enumerate().filter_map(|(at, one)| match one {
        Alloc::Vtable { ty, memory, .. } if f.layout_of(*ty).is_some() => Some((at, memory.index())),
        _ => None,
    });
    lists.into_iter().nth(n)
}

fn memory(f: &mut Records, at: usize) -> (&mut Bytes, &mut u64, &mut Vec<Pointer>, &mut Vec<Hole>) {
    match &mut f.allocs[at] {
        Alloc::Memory { data, align, pointers, holes, .. } => (data, align, pointers, holes),
        other => panic!("no memory: {other:?}"), // ubs:ignore - only tests use this
    }
}

fn plain_memory(f: &Records, n: usize, wanted: impl Fn(&Bytes, &[Pointer]) -> bool) -> Option<usize> {
    let fits = |one: &Alloc| matches!(one, Alloc::Memory { data, pointers, .. } if wanted(data, pointers.as_slice()));
    (0..f.allocs.len()).filter(|at| fits(&f.allocs[*at])).nth(n)
}

/// A function of this crate with arguments that is no method of an object.
fn function(f: &Records, n: usize) -> Option<usize> {
    f.instance(n, |one| {
        one.here && !one.track_caller && one.abi.is_some_and(|abi| !f.abis[abi.index()].args.is_empty())
    })
}

/// An item of a unit that is a function: the numbers of both, and of the function.
fn unit_item(f: &Records, n: usize) -> Option<(usize, usize, InstId)> {
    let all = f.units.iter().enumerate().flat_map(|(unit, one)| {
        one.items.iter().enumerate().filter_map(move |(at, item)| match item.item {
            Item::Fn { inst } => Some((unit, at, inst)),
            _ => None,
        })
    });
    all.into_iter().nth(n)
}

/// One way for each rule's conditions to be broken. The order is that in which the checker asks for them.
#[rustfmt::skip]
pub const FAULTS: &[Fault] = &[
    // ------------------------------------------------------------ the form
    Fault(Rule::Form, "there is not exactly one crate record", |f, n| {
        let other = f.metas.get(n)?.clone();
        f.metas.push(other);
        Some(At::File)
    }),
    Fault(Rule::Form, "refers to Ty", |f, n| {
        let (at, limit) = (f.instance(n, |one| one.filled.is_some())?, f.types.len() as u32);
        *f.instances[at].filled.as_mut()?.types.last_mut()? = TyId(limit);
        Some(At::File)
    }),
    Fault(Rule::Form, "refers to Block", |f, n| {
        let site = f.end(n, |_, _, end| matches!(end, TerminatorKind::Goto { .. }))?;
        let limit = f.bodies[site.body].blocks.len() as u32;
        *f.end_mut(site) = TerminatorKind::Goto { to: Block(limit), unroll: Vec::new() };
        Some(At::File)
    }),
    Fault(Rule::Form, "refers to Local", |f, n| {
        let site = f.body(n, |_| true)?;
        f.insert(site, StatementKind::StorageLive { local: Local(u32::MAX) });
        Some(At::File)
    }),
    Fault(Rule::Form, "refers to TySlot", |f, n| {
        let site = f.body(n, |_| true)?;
        f.bodies[site.body].locals[0].ty = TySlot(10_000_000);
        Some(At::File)
    }),
    Fault(Rule::Form, "contains itself", |f, n| {
        let at = (0..f.types.len()).filter(|at| matches!(f.types[*at], Type::Tuple { .. })).nth(n)?;
        f.types[at] = Type::Tuple { of: vec![TyId(at as u32)] };
        Some(At::File)
    }),
    Fault(Rule::Form, "leads outwards to", |f, n| {
        let id = SpanId(n as u32);
        f.spans.get_mut(n)?.call_site = Some(id);
        Some(At::File)
    }),
    Fault(Rule::Form, "leads outwards to", |f, n| {
        let site = f.body(n, |_| true)?;
        f.bodies[site.body].scopes[0].parent = Some(Scope(0));
        Some(At::File)
    }),
    Fault(Rule::Form, "number of slots", |f, n| {
        let at = f.instance(n, |one| one.filled.is_some())?;
        f.instances[at].filled.as_mut()?.links.push(Link::Dead);
        Some(At::File)
    }),
    Fault(Rule::Form, "dead block", |f, n| {
        let at = f.instance(n, |one| one.filled.is_some())?;
        f.instances[at].filled.as_mut()?.dead.push(Block(1_000_000));
        Some(At::File)
    }),
    Fault(Rule::Form, "the data ends early", |f, n| {
        let at = plain_memory(f, n, |_, _| true)?;
        memory(f, at).0.len = 1 << 40;
        Some(At::File)
    }),

    // ------------------------------------------------------------ one of each
    Fault(Rule::Single, "a second layout of", |f, n| {
        let other = f.layouts.get(n)?.clone();
        f.layouts.push(other);
        Some(record("Layout", f.layouts.len() - 1))
    }),
    Fault(Rule::Single, "a second record of", |f, n| {
        let other = f.adts.get(n)?.clone();
        f.adts.push(other);
        Some(record("Adt", f.adts.len() - 1))
    }),
    Fault(Rule::Single, "a second record of", |f, n| {
        let other = f.statics.get(n)?.clone();
        f.statics.push(other);
        Some(record("Static", f.statics.len() - 1))
    }),
    Fault(Rule::Single, "a second place for", |f, n| {
        let other = f.callers.get(n)?.clone();
        f.callers.push(other);
        Some(record("Caller", f.callers.len() - 1))
    }),
    Fault(Rule::Single, "a second function with the symbol", |f, n| {
        let other = f.instances[f.instance(n, |one| one.here)?].clone();
        f.instances.push(other);
        Some(record("Instance", f.instances.len() - 1))
    }),

    // ------------------------------------------------------------ the crate
    Fault(Rule::Instance, "code of a crate that `rustc` rejects", |f, n| {
        f.metas.get_mut(n)?.verdict = Verdict::Rejected;
        Some(record("Meta", 0))
    }),
    Fault(Rule::Layout, "pointers of", |f, n| {
        f.metas.get_mut(n)?.pointer_bytes = 3;
        Some(record("Meta", 0))
    }),
    Fault(Rule::Layout, "is no place in the source", |f, n| {
        let bool_ = f.bool_();
        f.metas.get_mut(n)?.location.replace(bool_)?;
        Some(record("Meta", 0))
    }),
    Fault(Rule::Call, "places to report, but no type for them", |f, n| {
        f.metas.get_mut(n)?.location.take()?;
        f.callers.first().map(|_| record("Meta", 0))
    }),
    Fault(Rule::Instance, "the program begins with", |f, n| {
        let inst = f.built_in()?;
        f.metas.get_mut(n)?.entry.as_mut()?.main = inst;
        Some(record("Meta", 0))
    }),

    // ------------------------------------------------------------ layouts
    Fault(Rule::Layout, "an alignment of", |f, n| {
        f.layouts.get_mut(n)?.align = 3;
        Some(record("Layout", n))
    }),
    Fault(Rule::Layout, "bytes with an alignment of", |f, n| {
        let at = f.layout(n, |one, _| one.align > 1)?;
        f.layouts[at].size += 1;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "does not exist", |f, n| {
        let at = f.layout(n, |one, _| matches!(one.repr, AbiRepr::Scalar { .. }))?;
        let kind = ScalarKind::Int { bytes: 3, signed: false };
        f.layouts[at].repr = AbiRepr::Scalar { value: Scalar { kind, valid: None } };
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "does not exist", |f, n| {
        let at = f.layout(n, |one, _| matches!(one.repr, AbiRepr::Scalar { .. }))?;
        let kind = ScalarKind::Float { bytes: 1 };
        f.layouts[at].repr = AbiRepr::Scalar { value: Scalar { kind, valid: None } };
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "do not fit into", |f, n| {
        let at = f.layout(n, |one, _| one.size < 16 && matches!(one.repr, AbiRepr::Scalar { .. }))?;
        let AbiRepr::Scalar { value } = &mut f.layouts[at].repr else { return None };
        value.valid = Some(Range { start: 0, end: u128::MAX });
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "stands for", |f, n| {
        let at = f.layout(n, |one, _| one.size > 1 && matches!(one.repr, AbiRepr::Scalar { .. }))?;
        f.layouts[at].repr = AbiRepr::Scalar { value: Scalar { kind: ScalarKind::Bool, valid: None } };
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "the other at", |f, n| {
        let at = f.layout(n, |one, _| matches!(one.repr, AbiRepr::Pair { .. }))?;
        let AbiRepr::Pair { b_offset, .. } = &mut f.layouts[at].repr else { return None };
        *b_offset = if n % 2 == 0 { 0 } else { u64::MAX - 7 };
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "lanes of", |f, n| {
        let at = f.layout(n, |one, _| matches!(one.repr, AbiRepr::Vector { .. }))?;
        let AbiRepr::Vector { lanes, .. } = &mut f.layouts[at].repr else { return None };
        *lanes = if n % 2 == 0 { 0 } else { *lanes + 1 };
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "are no halves of a pointer", |f, n| {
        let is_wide = |one: &Layout, ty: &Type| {
            matches!(ty, Type::Ref { .. } | Type::RawPtr { .. }) && matches!(one.shape, Shape::Struct { .. })
        };
        let at = f.layout(n, is_wide)?;
        fields(&mut f.layouts[at])[1].offset = 0;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "ends behind", |f, n| {
        let at = f.layout(n, |one, ty| is_struct(one, ty) && one.size > 0)?;
        let size = f.layouts[at].size;
        let field = fields(&mut f.layouts[at]).iter().position(|_| true)?;
        fields(&mut f.layouts[at])[field].offset = size + 1;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "is not aligned", |f, n| {
        let at = f.layout(n, |one, ty| {
            let Shape::Struct { fields } = &one.shape else { return false };
            let last = fields.iter().any(|field| f.layout_of(field.ty).is_some_and(|of| of.align > 1 && of.size < one.size));
            let is_packed = f.adt_of(one.ty).is_some_and(|adt| adt.repr.pack.is_some());
            last && is_struct(one, ty) && one.size > 8 && !is_packed
        })?;
        let field = (0..fields(&mut f.layouts[at]).len()).find(|field| {
            let ty = fields(&mut f.layouts[at].clone())[*field].ty;
            f.layout_of(ty).is_some_and(|of| of.align > 1)
        })?;
        fields(&mut f.layouts[at])[field].offset = 1;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "has no size and is not the last one", |f, n| {
        let at = f.layout(n, |one, ty| {
            is_struct(one, ty) && !one.sized && matches!(&one.shape, Shape::Struct { fields } if fields.len() > 1)
        })?;
        fields(&mut f.layouts[at]).reverse();
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "is no memory and has no size", |f, n| {
        // Half of them are wide pointers, and some of these name themselves as their first field.
        let at = nobodys_part(f, n / 2, |one, ty| {
            let is_wide = matches!(one.shape, Shape::Struct { .. });
            let is_pointer = matches!(ty, Type::Ref { .. } | Type::RawPtr { .. } | Type::Pattern { .. });
            if n % 2 == 0 { is_wide && is_pointer } else { matches!(one.repr, AbiRepr::Scalar { .. }) }
        })?;
        f.layouts[at].sized = false;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "and its last field has a size", |f, n| {
        let at = nobodys_part(f, n, |one, ty| {
            let is_open = one.sized == (n % 2 == 0);
            is_open && is_struct(one, ty) && matches!(one.repr, AbiRepr::Memory)
        })?;
        f.layouts[at].sized ^= true;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "two fields have a byte in common", |f, n| {
        let at = f.layout(n, |one, ty| {
            let Shape::Struct { fields } = &one.shape else { return false };
            is_struct(one, ty) && fields.iter().filter(|field| f.size(field.ty) > 0).count() > 1
        })?;
        fields(&mut f.layouts[at]).iter_mut().for_each(|field| field.offset = 0);
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "apart, in", |f, n| {
        let at = f.layout(n, |one, ty| one.size > 0 && matches!(ty, Type::Array { .. }))?;
        let Shape::Array { count, .. } = &mut f.layouts[at].shape else { return None };
        *count += 1;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "no variant, but there can be values", |f, n| {
        let at = f.layout(n, |one, _| !one.uninhabited)?;
        f.layouts[at].variants = Variants::None;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "a tag at", |f, n| {
        let at = f.layout(n, |one, _| is_many(one))?;
        let size = f.layouts[at].size;
        let Variants::Many { tag_offset, .. } = &mut f.layouts[at].variants else { return None };
        *tag_offset = size;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "variants", |f, n| {
        let is_niche = |one: &Layout, _: &Type| {
            matches!(one.variants, Variants::Many { encoding: TagEncoding::Niche { .. }, .. })
        };
        let at = f.layout(n, is_niche)?;
        let Variants::Many { encoding: TagEncoding::Niche { last, .. }, all, .. } = &mut f.layouts[at].variants else {
            return None;
        };
        *last = all.len() as u32;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "bytes of", |f, n| {
        let at = f.layout(n, |one, _| is_many(one))?;
        let size = f.layouts[at].size;
        let Variants::Many { all, .. } = &mut f.layouts[at].variants else { return None };
        all[0].size = size + 1;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "is where the tag is", |f, n| {
        let first = |one: &Layout| {
            let Variants::Many { encoding: TagEncoding::Direct, all, .. } = &one.variants else { return None };
            let all = all.iter().filter(|one| !one.uninhabited).flat_map(|one| &one.fields);
            all.into_iter().find(|field| f.size(field.ty) > 0).map(|field| field.offset)
        };
        let at = f.layout(n, |one, _| first(one).is_some())?;
        let to = first(&f.layouts[at])?;
        let Variants::Many { tag_offset, .. } = &mut f.layouts[at].variants else { return None };
        *tag_offset = to;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "no value of the tag stands for", |f, n| {
        let is_one = |one: &Layout| {
            let Variants::Many { encoding: TagEncoding::Niche { untagged, first, last, .. }, all, .. } = &one.variants
            else {
                return false;
            };
            first < last && first != untagged && !all[*first as usize].uninhabited
        };
        let at = f.layout(n, |one, _| is_one(one))?;
        let Variants::Many { encoding: TagEncoding::Niche { first, .. }, .. } = &mut f.layouts[at].variants else {
            return None;
        };
        *first += 1;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "a niche at", |f, n| {
        let at = f.layout(n, |one, _| one.niche.is_some())?;
        let size = f.layouts[at].size;
        f.layouts[at].niche.as_mut()?.offset = size;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "has the layout of something else", |f, n| {
        let is_number = |ty: &Type| matches!(ty, Type::Int { .. } | Type::Uint { .. } | Type::Usize | Type::Isize);
        let at = f.layout(n, |_, ty| is_number(ty))?;
        let AbiRepr::Scalar { value: Scalar { kind: ScalarKind::Int { signed, .. }, .. } } = &mut f.layouts[at].repr
        else {
            return None;
        };
        *signed = !*signed;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "has the layout of something else", |f, n| {
        let at = f.layout(n, |_, ty| matches!(ty, Type::Bool | Type::Char))?;
        let AbiRepr::Scalar { value } = &mut f.layouts[at].repr else { return None };
        value.valid = Some(Range { start: 0, end: 77 });
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "has the layout of something else", |f, n| {
        // `[T; 4]` with the layout of `[T; 5]`.
        let at = f.layout(n, |_, ty| matches!(ty, Type::Array { .. }))?;
        let Shape::Array { count, .. } = f.layouts[at].shape else { return None };
        let usize_ = f.usize_();
        let len = f.number(usize_, u128::from(count) + 1);
        let ty = f.layouts[at].ty;
        let Type::Array { len: old, .. } = &mut f.types[ty.index()] else { return None };
        *old = len;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "has the layout of something else", |f, n| {
        // Two fields of a tuple change places, but not in the type.
        let at = f.layout(n, |one, ty| match (&one.shape, ty) {
            (Shape::Struct { fields }, Type::Tuple { .. }) => fields.len() > 1 && fields[0].ty != fields[1].ty,
            _ => false,
        })?;
        fields(&mut f.layouts[at]).swap(0, 1);
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "has the layout of something else", |f, n| {
        // `&[T]` with a list of functions beside the address, or `&dyn T` with a length.
        let at = f.layout(n, |one, ty| {
            matches!((one.repr, ty), (AbiRepr::Pair { .. }, Type::Ref { .. } | Type::RawPtr { .. }))
        })?;
        let word = f.metas[0].pointer_bytes;
        let AbiRepr::Pair { b, .. } = &mut f.layouts[at].repr else { return None };
        *b = match b.kind {
            ScalarKind::Int { .. } => Scalar { kind: ScalarKind::Pointer { space: 0 }, valid: None },
            _ => Scalar { kind: ScalarKind::Int { bytes: word, signed: false }, valid: None },
        };
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "has the layout of something else", |f, n| {
        let at = f.layout(n, |_, ty| matches!(ty, Type::Slice { .. } | Type::Str))?;
        f.layouts[at].sized = true;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "nobody says what", |f, n| {
        let def = f.adts.get(n)?.def;
        let at = f.layout(0, |_, ty| matches!(ty, Type::Adt { def: one, .. } if *one == def))?;
        f.adts.remove(n);
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "was declared in another way", |f, n| {
        let def = f.adts.iter().filter(|one| one.variants.iter().any(|one| !one.fields.is_empty())).nth(n)?.def;
        let at = f.layout(0, |one, ty| {
            matches!(ty, Type::Adt { def: one, .. } if *one == def) && !matches!(one.variants, Variants::None)
        })?;
        let adt = f.adts.iter_mut().find(|one| one.def == def)?;
        adt.variants.iter_mut().for_each(|one| _ = one.fields.pop());
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "was declared in another way", |f, n| {
        // The same number of fields, but one has another type.
        let bool_ = f.bool_();
        let is_other = |f: &Records, field: &Field| f.types[field.ty.index()] != Type::Bool;
        let is_one = |f: &Records, one: &Adt| one.variants.first().is_some_and(|one| one.fields.iter().any(|field| is_other(f, field)));
        let def = f.adts.iter().filter(|one| is_one(f, one)).nth(n)?.def;
        let at = f.layout(0, |one, ty| {
            matches!(ty, Type::Adt { def: one, .. } if *one == def) && !matches!(one.variants, Variants::None)
        })?;
        let of = f.adts.iter().position(|one| one.def == def)?;
        let field = f.adts[of].variants[0].fields.iter().position(|field| is_other(f, field))?;
        f.adts[of].variants[0].fields[field].ty = bool_;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "contains itself", |f, n| {
        let at = f.layout(n, only_holds_one)?;
        fields(&mut f.layouts[at])[0].ty = f.layouts[at].ty;
        Some(record("Layout", at))
    }),
    Fault(Rule::Layout, "contains itself", |f, n| {
        // Two closures, each of which holds the other.
        let all: Vec<_> = (0..).map_while(|n| f.layout(n, only_holds_one)).collect();
        let same = |one: &Layout, other: &Layout| (one.size, one.align) == (other.size, other.align);
        let mut pairs = all.iter().enumerate().filter_map(|(n, one)| {
            let other = all[n + 1..].iter().find(|other| same(&f.layouts[*one], &f.layouts[**other]))?;
            Some((*one, *other))
        });
        let (one, other) = pairs.nth(n)?;
        let (a, b) = (f.layouts[one].ty, f.layouts[other].ty);
        fields(&mut f.layouts[one])[0].ty = b;
        fields(&mut f.layouts[other])[0].ty = a;
        Some(record("Layout", if a.0 < b.0 { one } else { other }))
    }),

    // ------------------------------------------------------------ constant memory
    Fault(Rule::Memory, "an alignment of", |f, n| {
        let at = plain_memory(f, n, |_, _| true)?;
        *memory(f, at).1 = 24;
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "a pointer at", |f, n| {
        let at = plain_memory(f, n, |_, pointers| !pointers.is_empty())?;
        let (data, _, pointers, _) = memory(f, at);
        pointers.last_mut()?.at = data.len - 7;
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "a pointer at", |f, n| {
        let at = plain_memory(f, n, |_, pointers| pointers.len() > 1)?;
        memory(f, at).2.swap(0, 1);
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "no value from", |f, n| {
        let at = plain_memory(f, n, |_, _| true)?;
        let (data, _, _, holes) = memory(f, at);
        let hole = if n % 2 == 0 { Hole { start: data.len, end: data.len } } else { Hole { start: 0, end: data.len + 1 } };
        holes.push(hole);
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "are not in memory", |f, n| {
        let (at, _) = functions(f, n)?;
        let Alloc::Vtable { memory, .. } = &mut f.allocs[at] else { return None };
        *memory = AllocId(at as u32);
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "are no list of functions", |f, n| {
        let (at, list) = functions(f, n)?;
        *memory(f, list).1 = 1;
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "for size and alignment", |f, n| {
        let (at, list) = functions(f, n)?;
        let word = u64::from(f.metas[0].pointer_bytes);
        let size = memory(f, list).0.start + word * (1 + n as u64 % 2);
        f.bytes[size as usize] ^= 1;
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "in a list", |f, n| {
        // The list of a type that has something to drop.
        let (at, list) = (0..).map_while(|n| functions(f, n)).filter(|(_, list)| {
            matches!(&f.allocs[*list], Alloc::Memory { pointers, .. } if pointers.first().is_some_and(|one| one.at == 0))
        }).nth(n)?;
        memory(f, list).2[0].at = 4;
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "a pointer instead of the size or the alignment", |f, n| {
        let (at, list) = functions(f, n)?;
        let word = u64::from(f.metas[0].pointer_bytes);
        let to = AllocId(list as u32);
        let pointers = memory(f, list).2;
        let place = pointers.iter().position(|one| one.at > word).unwrap_or(pointers.len());
        pointers.insert(place, Pointer { at: word, to });
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "which has no symbol", |f, n| {
        let inst = f.built_in()?;
        let at = (0..f.allocs.len()).filter(|at| matches!(f.allocs[*at], Alloc::Function { .. })).nth(n)?;
        f.allocs[at] = Alloc::Function { inst };
        Some(record("Alloc", at))
    }),
    Fault(Rule::Memory, "which is no static", |f, n| {
        let at = (0..f.allocs.len()).filter(|at| matches!(f.allocs[*at], Alloc::Static { .. })).nth(n)?;
        f.allocs[at] = Alloc::Static { def: f.no_static() };
        Some(record("Alloc", at))
    }),

    // ------------------------------------------------------------ constants
    Fault(Rule::Constant, "a number for", |f, n| {
        let at = f.constant(n, |value, _| matches!(value, ConstValue::Bits { .. }))?;
        let large = f.large();
        f.consts[at].ty = Some(large);
        Some(record("Const", at))
    }),
    Fault(Rule::Constant, "bytes for", |f, n| {
        let at = f.constant(n, |value, ty| {
            matches!(value, ConstValue::Bits { .. }) && !matches!(ty, Some(Type::Ref { .. }))
        })?;
        let ConstValue::Bits { bytes, .. } = &mut f.consts[at].value else { return None };
        *bytes += 1;
        Some(record("Const", at))
    }),
    Fault(Rule::Constant, "does not fit into", |f, n| {
        let at = f.constant(n, |value, _| matches!(value, ConstValue::Bits { bytes: 1..16, .. }))?;
        let ConstValue::Bits { bytes, bits } = &mut f.consts[at].value else { return None };
        *bits |= 1 << (8 * *bytes);
        Some(record("Const", at))
    }),
    Fault(Rule::Constant, "the address of", |f, n| {
        let at = f.constant(n, |value, _| matches!(value, ConstValue::Pointer { .. }))?;
        let ty = f.u32_();
        f.consts[at].ty = Some(ty);
        Some(record("Const", at))
    }),
    Fault(Rule::Constant, "nothing for", |f, n| {
        let at = f.constant(n, |value, _| matches!(value, ConstValue::ZeroSized))?;
        let ty = f.u32_();
        f.consts[at].ty = Some(ty);
        Some(record("Const", at))
    }),
    Fault(Rule::Constant, "a slice for", |f, n| {
        let at = f.constant(n, |value, _| matches!(value, ConstValue::Slice { .. }))?;
        let ty = f.u32_();
        f.consts[at].ty = Some(ty);
        Some(record("Const", at))
    }),
    Fault(Rule::Constant, "elements for", |f, n| {
        let at = f.constant(n, |value, _| matches!(value, ConstValue::Slice { .. }))?;
        let ConstValue::Slice { len, .. } = &mut f.consts[at].value else { return None };
        *len = if n % 2 == 0 { *len + 1 } else { u64::MAX };
        Some(record("Const", at))
    }),
    Fault(Rule::Constant, "on for", |f, n| {
        let at = f.constant(n, |value, _| matches!(value, ConstValue::Memory { .. }))?;
        let ConstValue::Memory { offset, .. } = &mut f.consts[at].value else { return None };
        *offset += if n % 2 == 0 { 1 } else { u64::MAX };
        Some(record("Const", at))
    }),

    // ------------------------------------------------------------ statics
    Fault(Rule::Static, "no symbol", |f, n| {
        f.strings.push(String::new());
        f.statics.get_mut(n)?.symbol = StrId(f.strings.len() as u32 - 1);
        Some(record("Static", n))
    }),
    Fault(Rule::Static, "is not memory", |f, n| {
        let at = (0..f.statics.len()).filter(|at| f.statics[*at].memory.is_some()).nth(n)?;
        let other = f.allocs.iter().position(|one| matches!(one, Alloc::Function { .. }))?;
        f.statics[at].memory = Some(AllocId(other as u32));
        Some(record("Static", at))
    }),
    Fault(Rule::Static, "has no layout", |f, n| {
        let at = (0..f.statics.len()).filter(|at| f.statics[*at].memory.is_some()).nth(n)?;
        f.statics[at].ty = Some(f.unknown());
        Some(record("Static", at))
    }),
    Fault(Rule::Static, "aligned to", |f, n| {
        let at = (0..f.statics.len()).filter(|at| f.statics[*at].memory.is_some()).nth(n)?;
        let old = f.statics[at].ty?;
        f.statics[at].ty = Some(if f.size(old) == 4 { f.large() } else { f.u32_() });
        Some(record("Static", at))
    }),

    // ------------------------------------------------------------ conventions
    Fault(Rule::Convention, "arguments are fixed", |f, n| {
        let abi = f.abis.get_mut(n)?;
        abi.fixed = abi.args.len() as u32 + 1;
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "has no layout", |f, n| {
        let ty = f.unknown();
        f.abis.get_mut(n)?.ret.ty = ty;
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "does not travel as Ignore", |f, n| {
        let ret = direct(f.u32_());
        f.abis.get_mut(n)?.ret = Pass { mode: PassMode::Ignore, ..ret };
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "does not travel as Direct", |f, n| {
        let ret = direct(f.large());
        f.abis.get_mut(n)?.ret = ret;
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "does not travel as Direct", |f, n| {
        // Only the first argument can be the address of an object whose functions are known.
        let objects = f.laid(|ty, one| {
            matches!(ty, Type::Ref { .. })
                && matches!(one.repr, AbiRepr::Pair { b: Scalar { kind: ScalarKind::Pointer { .. }, .. }, .. })
        })?;
        f.abis.get_mut(n)?.args.extend([direct(objects), direct(objects)]);
        let at = f.abis[n].args.len() as u32;
        f.abis[n].fixed = at;
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "does not travel as Direct", |f, n| {
        // The same for a result, also if there is no argument.
        let pair = f.laid(|_, one| matches!(one.repr, AbiRepr::Pair { .. }))?;
        let abi = f.abis.get_mut(n)?;
        (abi.args, abi.fixed, abi.ret) = (Vec::new(), 0, direct(pair));
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "an alignment of", |f, n| {
        let Pass { ty, mode: PassMode::Direct { a } } = direct(f.u32_()) else { return None };
        let odd = PassAttributes { pointee_align: Some([0, 3, 1 << 30][n % 3]), ..a };
        f.abis.get_mut(n)?.args.push(Pass { ty, mode: PassMode::Direct { a: odd } });
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "an alignment of", |f, n| {
        let pair = f.laid(|_, one| matches!(one.repr, AbiRepr::Pair { .. }))?;
        let PassMode::Direct { a } = direct(pair).mode else { return None };
        let b = PassAttributes { pointee_align: Some(5), ..a };
        f.abis.get_mut(n)?.args.push(Pass { ty: pair, mode: PassMode::Pair { a, b } });
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "does not travel as Pair", |f, n| {
        let Pass { ty, mode: PassMode::Direct { a } } = direct(f.u32_()) else { return None };
        f.abis.get_mut(n)?.ret = Pass { ty, mode: PassMode::Pair { a, b: a } };
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "does not travel as Cast", |f, n| {
        // Not all of it, more than there is, or nothing.
        let byte = f.simple(Type::Uint { bytes: 1 });
        let ty = f.array(byte, 12);
        let total = [8, 40, 0][n % 3];
        let rest = Reg { kind: RegKind::Integer, bytes: 8 };
        let mode = PassMode::Cast { pad: 0, prefix: Vec::new(), rest_offset: None, rest, total, consecutive: false };
        f.abis.get_mut(n)?.ret = Pass { ty, mode };
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "does not travel as Indirect", |f, n| {
        let ty = f.large();
        let size = f.size(ty);
        f.abis.get_mut(n)?.args.push(indirect(ty, Some(size + 8)));
        Some(record("Abi", n))
    }),
    Fault(Rule::Convention, "does not travel as IndirectUnsized", |f, n| {
        let Pass { ty, mode: PassMode::Direct { a } } = direct(f.u32_()) else { return None };
        f.abis.get_mut(n)?.args.push(Pass { ty, mode: PassMode::IndirectUnsized { a, meta: a } });
        Some(record("Abi", n))
    }),

    // ------------------------------------------------------------ units
    Fault(Rule::Unit, "is not of this crate", |f, n| {
        let (unit, at, _) = unit_item(f, n)?;
        let other = InstId(f.instance(0, |one| !one.here)? as u32);
        f.units[unit].items[at].item = Item::Fn { inst: other };
        Some(record("Unit", unit))
    }),
    Fault(Rule::Unit, "has no memory in this crate", |f, n| {
        let ((unit, at, _), def) = (unit_item(f, n)?, f.no_static());
        f.units[unit].items[at].item = Item::Static { def };
        Some(record("Unit", unit))
    }),
    Fault(Rule::Unit, "is there twice", |f, n| {
        let (unit, at, _) = unit_item(f, n)?;
        let other = f.units[unit].items[at].clone();
        f.units[unit].items.push(other);
        Some(record("Unit", unit))
    }),
    Fault(Rule::Unit, "no codegen unit has this function", |f, n| {
        let (.., inst) = unit_item(f, n)?;
        let is_it = |one: &UnitItem| matches!(one.item, Item::Fn { inst: one } if one == inst);
        f.units.iter_mut().for_each(|unit| unit.items.retain(|one| !is_it(one)));
        Some(record("Instance", inst.index()))
    }),

    // ------------------------------------------------------------ instances
    Fault(Rule::Instance, "what it is made of and whether it is here do not agree", |f, n| {
        let at = f.instance(n, |one| one.here)?;
        f.instances[at].filled = None;
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "the compiler has the code of it", |f, n| {
        let at = f.instance(n, |one| one.here)?;
        let def = f.instances[at].code.def();
        f.instances[at].code = if n % 2 == 0 { Code::Intrinsic { def } } else { Code::Virtual { def, index: 3 } };
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "intrinsics say what they take, and nothing else does", |f, n| {
        let sig = f.instances.iter().find_map(|one| one.sig.clone())?;
        let at = f.instance(n, |_| true)?;
        f.instances[at].sig = if f.instances[at].sig.is_some() { None } else { Some(sig) };
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "an alignment of", |f, n| {
        f.instances.get_mut(n)?.attributes.align = Some(24);
        Some(record("Instance", n))
    }),
    Fault(Rule::Instance, "no symbol, or no convention", |f, n| {
        let at = f.instance(n, |one| one.here)?;
        f.instances[at].abi = None;
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "no symbol", |f, n| {
        let at = f.instance(n, |one| {
            let has_none = matches!(one.code, Code::Intrinsic { .. } | Code::LlvmIntrinsic { .. } | Code::Virtual { .. });
            !one.here && !has_none
        })?;
        f.instances[at].symbol = None;
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "no function is behind it", |f, n| {
        let (at, behind) = (f.instance(n, |one| one.here)?, f.instance(0, |one| one.here)?);
        f.instances[at].behind = Some(InstId(behind as u32));
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "no function is behind it", |f, n| {
        let at = f.instance(n, |one| one.behind.is_some())?;
        f.instances[at].behind = Some(f.built_in()?);
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "is in the form", |f, n| {
        let site = f.body(n, |_| true)?;
        f.bodies[site.body].phase = if n % 2 == 0 { Phase::Checked } else { Phase::Elaborated };
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Instance, "arguments and a result in", |f, n| {
        let site = f.body(n, |_| true)?;
        let body = &mut f.bodies[site.body];
        body.args = body.locals.len() as u32;
        Some(site.all())
    }),
    Fault(Rule::Instance, "holds the last arguments, but is not the last one", |f, n| {
        let site = f.body(n, |_| true)?;
        f.bodies[site.body].spread = Some(Local(0));
        Some(site.all())
    }),
    Fault(Rule::Instance, "a part of a body, and not a whole one", |f, n| {
        let site = f.body(n, |_| true)?;
        f.bodies[site.body].promoted = Some(0);
        Some(site.all())
    }),
    Fault(Rule::Instance, "the body belongs to", |f, n| {
        let site = f.body(n, |_| true)?;
        let def = f.instances.iter().map(|one| one.code.def()).find(|def| *def != f.bodies[site.body].code.def())?;
        f.bodies[site.body].code = Code::Item { def };
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Instance, "is not what becomes of TyId", |f, n| {
        let site = f.body(n, |s| matches!(s.ty(s.body.types[0]), Type::Param { .. } | Type::Adt { .. }))?;
        let old = f.seen(site.inst).filled.types[0];
        let new = f.other(old);
        f.filled(site).types[0] = new;
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Instance, "is not what becomes of ConstId", |f, n| {
        let is_number = |f: &Records, id: &ConstId| matches!(f.consts[id.index()].value, ConstValue::Bits { .. });
        let site = f.body(n, |s| s.body.consts.iter().any(|id| is_number(f, id)))?;
        let slot = f.bodies[site.body].consts.iter().position(|id| is_number(f, id))?;
        let old = f.consts[f.bodies[site.body].consts[slot].index()].clone();
        let ConstValue::Bits { bytes, bits } = old.value else { return None };
        let new = f.push_const(old.ty, ConstValue::Bits { bytes, bits: bits ^ 1 });
        f.filled(site).consts[slot] = new;
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Instance, "is not what becomes of ConstId", |f, n| {
        // The same number of another type.
        let is_number = |f: &Records, id: &ConstId| matches!(f.consts[id.index()].value, ConstValue::Bits { bytes: 8, .. });
        let site = f.body(n, |s| s.body.consts.iter().any(|id| is_number(f, id)))?;
        let slot = f.bodies[site.body].consts.iter().position(|id| is_number(f, id))?;
        let old = f.consts[f.bodies[site.body].consts[slot].index()].clone();
        let (float, number) = (f.f64_(), f.usize_());
        let ty = if old.ty == Some(float) { number } else { float };
        let new = f.push_const(Some(ty), old.value);
        f.filled(site).consts[slot] = new;
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Link, "is no name", |f, n| {
        let inlined = |s: &Body| s.scopes.iter().find_map(|one| one.inlined?.link);
        let site = f.body(n, |s| inlined(s.body).is_some())?;
        let slot = inlined(&f.bodies[site.body])?;
        f.relink(site, slot, Link::Dead);
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Instance, "has no layout", |f, n| {
        let (site, ty) = (f.body(n, |_| true)?, f.unknown());
        f.local(site.body, ty);
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Instance, "the result has no size", |f, n| {
        let (site, ty) = (f.body(n, |_| true)?, f.laid(|_, one| !one.sized)?);
        let slot = f.slot(site.body, ty);
        f.bodies[site.body].locals[0].ty = slot;
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Instance, "more arguments than the convention", |f, n| {
        let at = function(f, n)?;
        f.own_abi(at).args.pop();
        let abi = f.own_abi(at);
        abi.fixed = abi.fixed.min(abi.args.len() as u32);
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "travels as", |f, n| {
        let at = function(f, n)?;
        let old = f.own_abi(at).args[0].ty;
        let new = direct(f.other(old));
        f.own_abi(at).args[0] = new;
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "travels as", |f, n| {
        let at = f.instance(n, |one| one.here)?;
        let old = f.own_abi(at).ret.ty;
        let new = direct(f.other(old));
        f.own_abi(at).ret = new;
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "a convention for methods of objects", |f, n| {
        let at = function(f, n)?;
        let objects = f.laid(|ty, one| {
            matches!(ty, Type::Ref { .. })
                && matches!(one.repr, AbiRepr::Pair { b: Scalar { kind: ScalarKind::Pointer { .. }, .. }, .. })
        })?;
        f.own_abi(at).args[0] = direct(objects);
        Some(record("Instance", at))
    }),
    Fault(Rule::Instance, "holds several arguments", |f, n| {
        let is_tuple = |f: &Records, ty: TyId| matches!(f.types[ty.index()], Type::Tuple { .. });
        let site = f.body(n, |s| {
            s.body.args > 0 && s.body.spread.is_none() && !is_tuple(f, s.slot(s.body.locals[s.body.args as usize].ty))
        })?;
        let last = Local(f.bodies[site.body].args);
        f.bodies[site.body].spread = Some(last);
        Some(record("Instance", site.inst))
    }),
    Fault(Rule::Instance, "fewer arguments than the convention", |f, n| {
        let at = f.instance(n, |one| one.here && !one.track_caller)?;
        let more = direct(f.u32_());
        f.own_abi(at).args.push(more);
        Some(record("Instance", at))
    }),
    Fault(Rule::Call, "the last argument is not the place of the call", |f, n| {
        let at = f.instance(n, |one| one.here && one.track_caller)?;
        let other = direct(f.u32_());
        *f.own_abi(at).args.last_mut()? = other;
        Some(record("Instance", at))
    }),
];
