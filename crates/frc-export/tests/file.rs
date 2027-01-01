//! A small export written by hand: what goes in comes out, and a damaged file is an error, never a panic.
//!
//! Real exports are tested where they are made, in `frc-igor/tests/agree.rs`, and every rule for what a file says in
//! `frc-igor/tests/mutate`.

use frc_export::file::VERSION;
use frc_export::*;

const HEADER: usize = 64;

/// The function `fn first(pair: &(u32, u8)) -> u32 { pair.0 }` with everything it needs.
struct Sample {
    meta: Meta,
    def: Def,
    types: Vec<Type>,
    layouts: Vec<Layout>,
    abi: Abi,
    body: Body,
    instance: Instance,
    unit: Unit,
}

const U32: TyId = TyId(0);
const U8: TyId = TyId(1);
const PAIR: TyId = TyId(2);
const POINTER: TyId = TyId(3);

fn sample() -> (Sample, Builder) {
    let mut out = Builder::default();
    let name = out.push_str("first");
    let symbol = out.push_str("_RNvCs1_4main5first");
    let kind = out.push_str("function");
    let other = out.push_str("außen");
    let meta = Meta {
        rustc: other,
        commit: other,
        crate_name: name,
        crate_types: vec![kind],
        target: other,
        pointer_bytes: 8,
        opt_level: other,
        panic: other,
        debug_assertions: true,
        overflow_checks: false,
        personality: Some(other),
        debug: Some(Debug { folder: other, source: name }),
        verdict: Verdict::Accepted,
        built: 1,
        promoted: 0,
        externs: vec![Extern { name: other, id: u64::MAX - 1 }],
        entry: None,
        shims: vec![Shim { symbol: name, to: Some(other) }],
        location: None,
        omitted: Vec::new(),
    };
    let int = |bytes: u32| Scalar {
        kind: ScalarKind::Int { bytes, signed: false },
        valid: Some(Range { start: 0, end: u128::MAX >> (128 - 8 * bytes) }),
    };
    let layout = |ty, size, align, repr, shape| Layout {
        ty,
        size,
        align,
        sized: true,
        uninhabited: false,
        repr,
        shape,
        variants: Variants::One { index: 0 },
        niche: None,
    };
    let pointer =
        Scalar { kind: ScalarKind::Pointer { space: 0 }, valid: Some(Range { start: 1, end: u64::MAX.into() }) };
    let pair = Shape::Struct { fields: vec![Placed { offset: 0, ty: U32 }, Placed { offset: 4, ty: U8 }] };
    let place =
        Place { local: Local(1), projection: vec![Projection::Deref, Projection::Field { index: 0, ty: TySlot(0) }] };
    let (span, scope) = (SpanId(0), Scope(0));
    let plain = PassAttributes { flags: 0, extend: None, pointee_size: 0, pointee_align: None };
    let direct = |ty| Pass { ty, mode: PassMode::Direct { a: plain } };
    let body = Body {
        code: Code::Item { def: DefId(0) },
        promoted: None,
        phase: Phase::Runtime,
        generic: false,
        span,
        args: 1,
        spread: None,
        types: vec![U32, POINTER],
        consts: Vec::new(),
        links: Vec::new(),
        locals: [TySlot(0), TySlot(1)].map(|ty| LocalDecl { ty, mutable: false, span, scope }).to_vec(),
        scopes: vec![ScopeData { span, parent: None, inlined: None }],
        variables: Vec::new(),
        blocks: vec![BlockData {
            cleanup: false,
            statements: vec![Statement {
                span,
                scope,
                kind: StatementKind::Assign {
                    to: Place { local: Local(0), projection: Vec::new() },
                    value: Rvalue::Use { value: Operand::Copy { place } },
                },
            }],
            end: Terminator { span, scope, kind: TerminatorKind::Return },
        }],
    };
    let sample = Sample {
        meta,
        def: Def { hash: u128::MAX / 3, path: name, kind, local: true },
        types: vec![
            Type::Uint { bytes: 4 },
            Type::Uint { bytes: 1 },
            Type::Tuple { of: vec![U32, U8] },
            Type::Ref { region: Region::Erased, to: PAIR, mutable: false },
        ],
        layouts: vec![
            layout(U32, 4, 4, AbiRepr::Scalar { value: int(4) }, Shape::Primitive),
            layout(U8, 1, 1, AbiRepr::Scalar { value: int(1) }, Shape::Primitive),
            layout(PAIR, 8, 4, AbiRepr::Pair { a: int(4), b: int(1), b_offset: 4 }, pair),
            layout(POINTER, 8, 8, AbiRepr::Scalar { value: pointer }, Shape::Primitive),
        ],
        abi: Abi {
            convention: other,
            args: vec![direct(POINTER)],
            ret: direct(U32),
            variadic: false,
            fixed: 1,
            can_unwind: false,
        },
        instance: Instance {
            code: Code::Item { def: DefId(0) },
            args: Vec::new(),
            symbol: Some(symbol),
            behind: None,
            objection: None,
            sig: None,
            here: true,
            track_caller: false,
            abi: Some(AbiId(0)),
            attributes: Attributes {
                inline: Inline::None,
                cold: false,
                never_unwinds: true,
                naked: false,
                allocator: false,
                section: None,
                align: None,
                features: vec![other],
            },
            filled: Some(Filled {
                body: BodyId(0),
                types: body.types.clone(),
                consts: Vec::new(),
                links: Vec::new(),
                dead: Vec::new(),
            }),
        },
        body,
        unit: Unit {
            name,
            items: vec![UnitItem {
                item: Item::Fn { inst: InstId(0) },
                linkage: Linkage::External,
                visibility: Visibility::Default,
            }],
        },
    };
    (sample, out)
}

fn write((sample, mut out): (Sample, Builder)) -> Vec<u8> {
    out.push(&sample.meta);
    out.push(&Span { file: None, start: 3, end: 40, call_site: None, collapsed: false });
    out.push(&sample.def);
    sample.types.iter().for_each(|ty| _ = out.push(ty));
    sample.layouts.iter().for_each(|layout| _ = out.push(layout));
    out.push(&sample.abi);
    out.push(&sample.body);
    out.push(&sample.instance);
    out.push(&sample.unit);
    out.finish(0x0123_4567_89ab_cdef)
}

/// Everything a reader can do with a file. Returns how much is in it, or why it is refused.
fn read(file: &[u8]) -> Result<Found, String> {
    let export = Export::open(file).map_err(|fault| fault.to_string())?;
    let checked = Tables::checked(export).map(|(_, found)| found).map_err(|flaw| flaw.to_string());
    for id in 0..export.table::<Body>().len() {
        _ = text::Printer::generic(export, BodyId(id)).and_then(|printer| printer.print());
    }
    for id in 0..export.table::<Instance>().len() {
        _ = text::Printer::instance(export, InstId(id)).and_then(|printer| printer.map(|it| it.print()).transpose());
        _ = text::instance(&export, InstId(id));
    }
    checked
}

#[test]
fn what_goes_in_comes_out() {
    let file = write(sample());
    let (sample, _) = sample();
    let export = Export::open(&file).unwrap();
    assert_eq!(export.crate_id, 0x0123_4567_89ab_cdef);
    assert_eq!(export.meta().unwrap(), sample.meta);
    assert_eq!(export.table::<Def>().get(0).unwrap(), sample.def);
    assert_eq!(export.table::<Type>().iter().map(Result::unwrap).collect::<Vec<_>>(), sample.types);
    assert_eq!(export.table::<Layout>().iter().map(Result::unwrap).collect::<Vec<_>>(), sample.layouts);
    assert_eq!(export.table::<Body>().get(0).unwrap(), sample.body);
    assert_eq!(export.table::<Instance>().get(0).unwrap(), sample.instance);
    assert_eq!(export.table::<Unit>().get(0).unwrap(), sample.unit);
    assert_eq!(export.str(sample.meta.target).unwrap(), "außen");
    // The result of the function, and the field behind the pointer.
    assert_eq!(read(&file), Ok(Found { instances: 1, places: 2 }));
    let text = text::Printer::instance(export, InstId(0)).unwrap().unwrap().print().unwrap();
    assert!(text.contains("_0 = copy ((*_1).0: u32);"), "{text}");
}

/// Changes the sample, writes it and returns why it is refused.
fn refused(change: impl FnOnce(&mut Sample)) -> String {
    let (mut sample, out) = sample();
    change(&mut sample);
    read(&write((sample, out))).expect_err("the change went unnoticed")
}

#[test]
fn references_must_lead_somewhere() {
    let refused = |change: fn(&mut Sample)| refused(change).strip_suffix(" (rule Form)").map(str::to_owned);
    let because = |why: &str| Some(why.to_owned());
    let ty = refused(|s| s.types[2] = Type::Tuple { of: vec![TyId(4)] });
    assert_eq!(ty, because("Type 2 refers to Ty 4, but there are 4"));
    let slot = refused(|s| s.body.locals[1].ty = TySlot(2));
    assert_eq!(slot, because("Body 0 refers to TySlot 2, but there are 2"));
    assert_eq!(refused(|s| s.def.path = StrId(4)), because("Def 0 refers to Str 4, but there are 4"));
    let slots = refused(|s| _ = s.instance.filled.as_mut().unwrap().types.pop());
    assert_eq!(slots, because("number of slots 1 is out of range, there are 2"));
}

#[test]
fn layouts_must_explain_the_places() {
    // `layouts[2]` is that of the tuple, which only the pointer mentions.
    let gone = refused(|s| _ = s.layouts.remove(2));
    assert!(gone.starts_with("Body 0 for Instance 0, block 0, statement 0: "), "{gone}");
    assert!(gone.contains("has no layout") && gone.ends_with("(rule Place)"), "{gone}");
    let empty = refused(|s| s.layouts[2].shape = Shape::Struct { fields: Vec::new() });
    assert!(empty.starts_with("Layout 2: ") && empty.ends_with("(rule Layout)"), "{empty}");
    let swapped = refused(|s| {
        s.types[2] = Type::Tuple { of: vec![U8, U32] };
        let (a, b) = (s.layouts[1].repr, s.layouts[0].repr);
        let (AbiRepr::Scalar { value: a }, AbiRepr::Scalar { value: b }) = (a, b) else {
            panic!("numbers are scalars")
        };
        s.layouts[2].repr = AbiRepr::Pair { a, b, b_offset: 4 };
        s.layouts[2].shape =
            Shape::Struct { fields: vec![Placed { offset: 0, ty: U8 }, Placed { offset: 4, ty: U32 }] };
    });
    assert!(swapped.starts_with("Body 0 for Instance 0, block 0, statement 0: field 0 of "), "{swapped}");
    assert!(swapped.ends_with("(rule Place)"), "{swapped}");
}

/// Gives the body another local, and returns two statements: `_2 = copy (*_1).0` and `_0 = copy _2`.
fn with_a_local(s: &mut Sample) -> [Statement; 2] {
    s.body.locals.push(s.body.locals[0]);
    let first = s.body.blocks[0].statements[0].clone();
    let StatementKind::Assign { to, value } = first.kind.clone() else { panic!("the sample is an assignment") };
    let local = Place { local: Local(2), projection: Vec::new() };
    let uses = Rvalue::Use { value: Operand::Copy { place: local.clone() } };
    [(local, value), (to, uses)]
        .map(|(to, value)| Statement { kind: StatementKind::Assign { to, value }, ..first.clone() })
}

/// Two ways lead to the last block, which uses what both of them have to make.
fn with_two_ways(s: &mut Sample, both_make_it: bool) {
    let [makes, uses] = with_a_local(s);
    let last = s.body.blocks[0].end.clone();
    let StatementKind::Assign { value: Rvalue::Use { value: on }, .. } = makes.kind.clone() else {
        panic!("the sample uses a value");
    };
    let block = |statements: &[&Statement], kind| BlockData {
        cleanup: false,
        statements: statements.iter().copied().cloned().collect(),
        end: Terminator { kind, ..last.clone() },
    };
    let goto = || TerminatorKind::Goto { to: Block(3), unroll: Vec::new() };
    let other = if both_make_it { vec![&makes] } else { Vec::new() };
    s.body.blocks = vec![
        block(&[], TerminatorKind::Switch { on, values: vec![1], targets: vec![Block(1), Block(2)] }),
        block(&[&makes], goto()),
        block(&other, goto()),
        block(&[&uses], TerminatorKind::Return),
    ];
}

#[test]
fn a_use_before_the_definition_is_refused_with_the_place() {
    let accepted = |change: fn(&mut Sample)| {
        let (mut sample, out) = sample();
        change(&mut sample);
        read(&write((sample, out)))
    };
    // The same statements in the right order, and both ways with a value, are good: so it is the order that counts.
    assert!(accepted(|s| s.body.blocks[0].statements = with_a_local(s).to_vec()).is_ok());
    assert!(accepted(|s| with_two_ways(s, true)).is_ok());
    let why = "local 2 is used, but not every way here gives it a value (rule Defined)";
    let too_late = refused(|s| {
        let [makes, uses] = with_a_local(s);
        s.body.blocks[0].statements = vec![uses, makes];
    });
    assert_eq!(too_late, format!("Body 0 for Instance 0, block 0, statement 0: {why}"));
    let on_one_way = refused(|s| with_two_ways(s, false));
    assert_eq!(on_one_way, format!("Body 0 for Instance 0, block 3, statement 0: {why}"));
}

/// Without the type `bool` nobody can say what such a check gives.
#[test]
fn a_check_needs_the_type_of_its_result() {
    let why = refused(|s| {
        if let StatementKind::Assign { value, .. } = &mut s.body.blocks[0].statements[0].kind {
            *value = Rvalue::Use { value: Operand::Check { which: RuntimeCheck::Overflow } };
        }
    });
    assert!(why.ends_with("a check in a crate without the type of its result (rule Operation)"), "{why}");
}

/// What everybody who makes code asks for.
#[test]
fn tables_answer_from_the_records() {
    const ENUM: TyId = TyId(4);
    let (mut sample, mut out) = sample();
    let marked = out.push_str("\u{1}memcpy");
    sample.body.phase = Phase::Checked;
    sample.types.push(Type::Adt { def: DefId(0), args: Vec::new() });
    let variant = |discriminant| Variant { name: marked, discriminant, fields: Vec::new() };
    let no = AdtFlags { is_box: false, phantom_data: false, manually_drop: false, unsafe_cell: false, has_drop: false };
    out.push(&Adt {
        def: DefId(0),
        kind: AdtKind::Enum,
        flags: no,
        repr: Repr { c: false, transparent: false, simd: false, align: None, pack: Some(2) },
        variants: vec![variant(5), variant(u128::MAX)],
    });
    let file = write((sample, out));
    let tables = Tables::new(Export::open(&file).unwrap()).unwrap();
    assert_eq!(tables.body(BodyId(0)), Ok(None), "nobody makes code from an early form");
    assert_eq!((tables.str(marked), tables.symbol(marked)), ("\u{1}memcpy", "memcpy"));
    let declared = [0, 1, 2].map(|variant| tables.declared(ENUM, variant));
    assert_eq!(declared, [Some(5), Some(u128::MAX), None]);
    assert_eq!((tables.declared(PAIR, 0), tables.pack(ENUM), tables.pack(PAIR)), (None, Some(2), None));
    assert_eq!((tables.pointee(POINTER), tables.pointee(PAIR)), (Some(PAIR), None));
}

/// Two constants are the same if nothing tells them apart, also through what they point to.
#[test]
fn equal_constants_are_one() {
    let mut out = Builder::default();
    let [seven, eight, address] = [&[7, 0, 0, 0], &[8, 0, 0, 0], &[0; 8][..]].map(|bytes| out.push_bytes(bytes));
    let seven_again = out.push_bytes(&[7, 0, 0, 0]);
    let memory = |data, to: &[u32]| {
        let pointers = to.iter().map(|&to| Pointer { at: 0, to: AllocId(to) }).collect();
        Alloc::Memory { data, align: 4, mutable: false, pointers, holes: Vec::new() }
    };
    let change = |mut alloc: Alloc, change: fn(&mut u64, &mut bool, &mut Vec<Hole>)| {
        if let Alloc::Memory { align, mutable, holes, .. } = &mut alloc {
            change(align, mutable, holes);
        }
        alloc
    };
    let allocs = [
        memory(seven, &[]),
        memory(seven_again, &[]),
        memory(eight, &[]),
        change(memory(seven, &[]), |align, _, _| *align = 8),
        change(memory(seven, &[]), |_, _, holes| holes.push(Hole { start: 1, end: 4 })),
        change(memory(seven, &[]), |_, mutable, _| *mutable = true),
        change(memory(seven, &[]), |_, mutable, _| *mutable = true),
        // Pointers: to equal ones, to another one, and to those that can change.
        memory(address, &[0]),
        memory(address, &[1]),
        memory(address, &[2]),
        memory(address, &[5]),
        memory(address, &[6]),
        // To functions and statics.
        Alloc::Function { inst: InstId(3) },
        Alloc::Function { inst: InstId(3) },
        Alloc::Static { def: DefId(3) },
        memory(address, &[12]),
        memory(address, &[13]),
        memory(address, &[14]),
        // A list of functions counts as its memory, and the number of a type is no address.
        Alloc::Vtable { ty: U8, of: Vec::new(), memory: AllocId(1) },
        memory(address, &[18]),
        Alloc::TypeId { ty: U8 },
        memory(address, &[20]),
        memory(address, &[]),
        // Pointers to equal ones again, two steps away, and one to itself, which only a damaged file has.
        memory(address, &[7]),
        memory(address, &[8]),
        memory(address, &[25]),
    ];
    let file = out.finish(0);
    let export = Export::open(&file).unwrap();
    let expected =
        [0, 0, 2, 3, 4, 5, 6, 7, 7, 9, 10, 11, 12, 13, 14, 15, 15, 17, 18, 7, 20, 21, 21, 23, 23, 25].map(AllocId);
    let ask = |order: &mut dyn Iterator<Item = u32>| {
        let mut equal = Equal::new(&export, &allocs);
        let mut found = vec![AllocId(u32::MAX); allocs.len()];
        order.for_each(|id| found[id as usize] = equal.find(AllocId(id)));
        // Asking again changes nothing.
        (0..allocs.len()).for_each(|id| assert_eq!(equal.find(AllocId(id as u32)), found[id]));
        found
    };
    let count = allocs.len() as u32;
    assert_eq!(ask(&mut (0..count)), expected);
    // In the other order others stand for the rest, but the same ones are equal.
    let found = ask(&mut (0..count).rev());
    for (one, other) in (0..allocs.len()).flat_map(|one| (0..one).map(move |other| (one, other))) {
        assert_eq!(found[one] == found[other], expected[one] == expected[other], "{one} and {other}");
    }
}

#[test]
fn headers_are_checked() {
    let file = write(sample());
    let with = |at: usize, byte: u8| {
        let mut file = file.clone();
        file[at] = byte;
        read(&file).unwrap_err()
    };
    assert_eq!(with(0, b'X'), "not an export file: wrong magic number");
    assert_eq!(with(4, 9), format!("export format 9, but this program reads format {VERSION}"));
    assert_eq!(with(6, 2), "not an export file: another kind of object");
    for end in 0..file.len() {
        assert!(read(&file[..end]).is_err(), "cut off after {end} of {} bytes", file.len());
    }
}

#[test]
fn damaged_files_never_panic() {
    let file = write(sample());
    let mut refused = 0;
    for at in (0..file.len()).step_by(4) {
        for value in [0, 1, 0x7fff_ffff, u32::MAX] {
            let mut file = file.clone();
            file[at..at + 4].copy_from_slice(&value.to_le_bytes());
            refused += usize::from(read(&file).is_err());
        }
    }
    // Some words are free, such as sizes and source positions. Most are not.
    assert!(refused > file.len() / 8, "only {refused} of {} changes were refused", file.len());
    assert!(file.len() > HEADER);
}
