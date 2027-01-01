//! The records of an export: everything Igor writes about a crate.
//!
//! A body is stored once, polymorphic as rustc keeps it. It names the types, constants and callees it uses through
//! numbered *slots*. An [`Instance`] supplies one list per kind of slot, with parameters replaced and traits resolved.
//! So turning an instance into code needs no trait selection, and two instances whose lists lead to the same layouts and
//! callees are visibly the same code.

use crate::wire::*;

crate::wire! {
    // ---------------------------------------------------------------- the crate

    /// One per file.
    struct Meta {
        /// `rustc`'s version line and commit.
        rustc: StrId,
        commit: StrId,
        crate_name: StrId,
        crate_types: Vec<StrId>,
        target: StrId,
        pointer_bytes: u32,
        opt_level: StrId,
        /// `unwind` or `abort`.
        panic: StrId,
        debug_assertions: bool,
        overflow_checks: bool,
        verdict: Verdict,
        /// Bodies rustc built for this crate, and what this file holds of them.
        built: u32,
        promoted: u32,
        /// Direct and indirect dependencies: name and stable crate identity.
        externs: Vec<Extern>,
        /// The function `main` of an executable, and the `lang_start` instance that calls it.
        entry: Option<Entry>,
        /// What rustc adds to a program or dynamic library beside the instances: the functions that lead to the allocator.
        shims: Vec<Shim>,
        /// `core::panic::Location`, if there are any [`Caller`]s. Its first three fields are file name, line and column.
        location: Option<TyId>,
        /// The symbol of the function that reads the tables for unwinding, if a panic unwinds.
        personality: Option<StrId>,
        /// Set if the build asks for debug information.
        debug: Option<Debug>,
        /// What rustc had and this file lacks, by name and number of places.
        omitted: Vec<Omitted>,
    }

    #[derive(Copy)]
    enum Verdict { 0 Accepted, 1 Rejected }

    /// The folder that relative names in debug information start from, and the main source file.
    #[derive(Copy)]
    struct Debug { folder: StrId, source: StrId }

    struct Extern { name: StrId, id: u64 }
    /// `start` gets `main`, both arguments of the C function `main`, and `sigpipe`: what to do about writes to closed pipes.
    struct Entry { main: InstId, start: Option<InstId>, sigpipe: u32 }
    /// A function that hands its arguments on to `to` and returns what that returns. Without `to` it only returns.
    struct Shim { symbol: StrId, to: Option<StrId> }
    struct Omitted { what: StrId, places: u32 }

    /// An error that made rustc reject the crate.
    struct Rejection {
        code: Option<StrId>,
        message: StrId,
        /// File, line and column, from 1. Absent for errors without a place.
        place: Option<Point>,
    }
    struct Point { file: StrId, line: u32, column: u32 }

    /// A source file. `lines` holds the byte offset of each line start. `shown` is its name in debug information.
    struct File { name: StrId, shown: StrId, hash: Option<StrId>, lines: Vec<u32> }

    /// A byte range in a file. `call_site` leads outwards through macro expansions. The code of a `collapsed` macro counts
    /// as code of the call site in debug information.
    #[derive(Copy)]
    struct Span { file: Option<FileId>, start: u32, end: u32, call_site: Option<SpanId>, collapsed: bool }

    /// What a panic at `span` reports as its place. [`Body::caller`] tells which span counts for a call.
    ///
    /// The file goes by the name that programs may show, and the column counts the width of characters, so neither
    /// follows from the span.
    struct Caller { span: SpanId, at: Point }

    /// An item. `hash` is rustc's definition path hash: equal across crates and runs.
    struct Def { hash: u128, path: StrId, kind: StrId, local: bool }

    // ---------------------------------------------------------------- types

    enum Type {
        0 Bool,
        1 Char,
        2 Int { bytes: u32 },
        3 Uint { bytes: u32 },
        4 Float { bytes: u32 },
        /// `isize` and `usize` differ from the sized integers.
        5 Isize,
        6 Usize,
        7 Str,
        8 Never,
        9 Adt { def: DefId, args: Vec<Arg> },
        10 Foreign { def: DefId },
        11 Array { of: TyId, len: ConstId },
        12 Slice { of: TyId },
        13 Tuple { of: Vec<TyId> },
        14 RawPtr { to: TyId, mutable: bool },
        15 Ref { region: Region, to: TyId, mutable: bool },
        16 FnDef { def: DefId, args: Vec<Arg> },
        17 FnPtr { sig: Signature },
        18 Dyn { predicates: Vec<Predicate>, region: Region },
        19 Closure { def: DefId, args: Vec<Arg> },
        20 Coroutine { def: DefId, args: Vec<Arg> },
        21 CoroutineClosure { def: DefId, args: Vec<Arg> },
        22 CoroutineWitness { def: DefId, args: Vec<Arg> },
        23 Param { index: u32, name: StrId },
        24 Alias { kind: AliasKind, def: DefId, args: Vec<Arg> },
        25 Pattern { of: TyId, pattern: Pattern },
        26 Binder { of: TyId },
        27 Bound { depth: u32, var: u32 },
        28 View { of: TyId, text: StrId },
        /// A type that only occurs inside the type checker.
        29 Other { text: StrId },
    }

    #[derive(Copy)]
    enum AliasKind { 0 Projection, 1 Inherent, 2 Opaque, 3 Free }

    enum Arg { 0 Region { region: Region }, 1 Type { ty: TyId }, 2 Const { value: ConstId } }

    enum Region {
        0 Erased,
        1 Static,
        2 Param { index: u32, name: StrId },
        3 Bound { depth: u32, var: u32 },
        4 Other { text: StrId },
    }

    struct Signature { inputs: Vec<TyId>, output: TyId, abi: StrId, unsafe_: bool, variadic: bool }

    enum Predicate {
        0 Trait { def: DefId, args: Vec<Arg> },
        1 Projection { def: DefId, args: Vec<Arg>, ty: Option<TyId>, value: Option<ConstId> },
        2 Auto { def: DefId },
    }

    enum Pattern { 0 Range { start: ConstId, end: ConstId }, 1 Or { of: Vec<Pattern> }, 2 NotNull }

    /// A struct, enum or union. Field types are generic: they mention the parameters of `def`.
    struct Adt { def: DefId, kind: AdtKind, flags: AdtFlags, repr: Repr, variants: Vec<Variant> }
    #[derive(Copy)]
    enum AdtKind { 0 Struct, 1 Enum, 2 Union }
    #[derive(Copy)]
    struct AdtFlags {
        is_box: bool, phantom_data: bool, manually_drop: bool, unsafe_cell: bool, has_drop: bool,
    }
    #[derive(Copy)]
    struct Repr { c: bool, transparent: bool, simd: bool, align: Option<u64>, pack: Option<u64> }
    struct Variant { name: StrId, discriminant: u128, fields: Vec<Field> }
    struct Field { name: StrId, ty: TyId }

    // ---------------------------------------------------------------- layouts

    /// Size and shape of a type without parameters.
    struct Layout {
        ty: TyId,
        size: u64,
        align: u64,
        /// `false` for `str`, slices and trait objects: `size` is then the size of the fixed part.
        sized: bool,
        uninhabited: bool,
        repr: AbiRepr,
        shape: Shape,
        variants: Variants,
        niche: Option<Niche>,
    }

    /// How a value travels in registers.
    #[derive(Copy)]
    enum AbiRepr {
        0 Memory,
        1 Scalar { value: Scalar },
        2 Pair { a: Scalar, b: Scalar, b_offset: u64 },
        3 Vector { of: Scalar, lanes: u64 },
        4 ScalableVector { of: Scalar, lanes: u64, vectors: u32 },
    }

    /// `valid` is an inclusive range that may wrap around. Without it the value may be uninitialized.
    #[derive(Copy)]
    struct Scalar { kind: ScalarKind, valid: Option<Range> }
    #[derive(Copy)]
    enum ScalarKind {
        0 Bool,
        1 Int { bytes: u32, signed: bool },
        2 Float { bytes: u32 },
        3 Pointer { space: u32 },
    }
    #[derive(Copy)]
    struct Range { start: u128, end: u128 }
    #[derive(Copy)]
    struct Niche { offset: u64, kind: ScalarKind, valid: Range }

    enum Shape {
        0 Primitive,
        1 Union { fields: Vec<TyId> },
        2 Array { stride: u64, count: u64, of: TyId },
        /// With several variants, only what all of them share: the tag, and before it the captured variables of a
        /// coroutine.
        3 Struct { fields: Vec<Placed> },
    }
    /// A field in declaration order, with its offset.
    #[derive(Copy)]
    struct Placed { offset: u64, ty: TyId }

    /// Generic code can also name a variant that is not listed here, such as `Err` of `Result<T, !>`. No value of it can
    /// exist, so its fields have no place, and code that touches them never runs.
    enum Variants {
        0 None,
        1 One { index: u32 },
        2 Many { tag: Scalar, tag_offset: u64, encoding: TagEncoding, all: Vec<VariantLayout> },
    }
    #[derive(Copy)]
    enum TagEncoding {
        /// The tag holds the discriminant.
        0 Direct,
        /// Every value of the tag outside the niche means `untagged`. Variant `first + n` is stored as `start + n`.
        1 Niche { untagged: u32, first: u32, last: u32, start: u128 },
    }
    struct VariantLayout {
        size: u64, uninhabited: bool, repr: AbiRepr, discriminant: Option<u128>, fields: Vec<Placed>,
    }

    // ---------------------------------------------------------------- constants

    struct Const { ty: Option<TyId>, value: ConstValue }

    enum ConstValue {
        0 Param { index: u32, name: StrId },
        /// A constant item, inline constant or promoted value, not evaluated.
        1 Unevaluated { def: DefId, args: Vec<Arg>, promoted: Option<u32> },
        /// An integer, `bool`, `char` or float, as its bits.
        2 Bits { bytes: u32, bits: u128 },
        3 Pointer { to: AllocId, offset: u64 },
        4 ZeroSized,
        /// A reference to a slice or string: address and length.
        5 Slice { to: AllocId, len: u64 },
        /// A value stored in memory.
        6 Memory { at: AllocId, offset: u64 },
        /// A structured constant of the type system.
        7 Tree { of: Vec<ConstId> },
        /// Evaluation failed. rustc reports it if the place is reached.
        8 Failed,
        9 Other { text: StrId },
    }

    enum Alloc {
        /// `data` indexes the byte section. The bytes at a pointer hold the offset into its target.
        0 Memory {
            data: Bytes, align: u64, mutable: bool, pointers: Vec<Pointer>,
            /// Byte ranges without a value.
            holes: Vec<Hole>,
        },
        1 Function { inst: InstId },
        2 Vtable { ty: TyId, of: Vec<Predicate>, memory: AllocId },
        3 Static { def: DefId },
        4 TypeId { ty: TyId },
    }
    #[derive(Copy)]
    struct Bytes { start: u64, len: u64 }
    #[derive(Copy)]
    struct Pointer { at: u64, to: AllocId }
    #[derive(Copy)]
    struct Hole { start: u64, end: u64 }

    struct Static {
        def: DefId,
        /// Absent for the unnamed statics that evaluating another static creates.
        ty: Option<TyId>,
        symbol: StrId,
        /// Its initial memory, if this crate defines it.
        memory: Option<AllocId>,
        thread_local: bool,
        mutable: bool,
        section: Option<StrId>,
        /// Kept even if nothing refers to it.
        used: bool,
        linkage: Option<Linkage>,
    }

    // ---------------------------------------------------------------- instances

    /// What a piece of code is, before its generic arguments.
    enum Code {
        0 Item { def: DefId },
        1 Intrinsic { def: DefId },
        2 LlvmIntrinsic { def: DefId },
        /// A call through entry `index` of the vtable in the first argument.
        3 Virtual { def: DefId, index: u32 },
        4 VtableShim { def: DefId },
        5 ReifyShim { def: DefId },
        6 FnPtrShim { def: DefId, ty: TyId },
        7 ClosureOnceShim { call_once: DefId, closure: DefId, track_caller: bool },
        8 CoroutineInClosureShim { def: DefId, by_ref: bool },
        9 ThreadLocalShim { def: DefId },
        10 FutureDropPollShim { def: DefId, proxy: TyId, ty: TyId },
        /// Without a type there is nothing to drop.
        11 DropGlue { def: DefId, ty: Option<TyId> },
        12 CloneShim { def: DefId, ty: TyId },
        13 FnAddrShim { def: DefId, ty: TyId },
        14 FnPtrFromPtrShim { def: DefId, ty: TyId },
        15 FnStaticInstanceShim { def: DefId, ty: TyId },
        16 FnStaticAsPtrShim { def: DefId, ty: TyId },
        17 AsyncDropGlueCtorShim { def: DefId, ty: TyId },
        18 AsyncDropGlue { def: DefId, ty: TyId },
    }

    struct Instance {
        code: Code,
        args: Vec<Arg>,
        /// Absent for intrinsics and virtual calls. The name of an [LLVM intrinsic](Code::LlvmIntrinsic) says what it does.
        symbol: Option<StrId>,
        /// For an intrinsic: the Rust function to call if the back end does not know it, or the one that reports a
        /// failed `assert_inhabited` and the like. Absent if the back end has to know the intrinsic.
        behind: Option<InstId>,
        /// For `assert_inhabited` and the like, if the type does not hold what they assert: the text to report. Absent if
        /// it does, and then there is nothing to do.
        objection: Option<ConstId>,
        /// What an intrinsic takes and gives, with these arguments. Everything else has a convention that says it.
        sig: Option<Signature>,
        /// Whether rustc generates code for it in this crate. Otherwise the symbol comes from elsewhere.
        ///
        /// rustc generates more than anything calls: the drop glue for the type of each static, and for trait objects,
        /// which are dropped through their vtable.
        here: bool,
        /// Takes a hidden last argument: the caller's location. So do all functions a failed assertion calls.
        track_caller: bool,
        abi: Option<AbiId>,
        attributes: Attributes,
        /// Present exactly if `here`.
        filled: Option<Filled>,
    }

    /// The slot lists of an instance, parallel to those of its body.
    struct Filled {
        body: BodyId,
        types: Vec<TyId>,
        consts: Vec<ConstId>,
        links: Vec<Link>,
        /// Blocks that no execution of this instance reaches, because a constant decides a branch. Their slots may
        /// hold constants that failed.
        dead: Vec<Block>,
    }

    /// What a [`LinkKind`] refers to in one instance.
    enum Link {
        /// The block is dead, so rustc never resolved it.
        0 Dead,
        1 Code { inst: InstId },
        /// A call to a variadic function, with the convention for the arguments of this call.
        2 Variadic { inst: InstId, abi: AbiId },
        /// A call through a function pointer.
        3 Indirect { abi: AbiId },
        /// Dropping this type does nothing.
        4 NoDrop,
        5 Vtable { memory: AllocId },
        6 Length { len: u64 },
        /// Upcast between trait objects: the vtable stays the same, or is read from an entry of the present one.
        7 SameVtable,
        8 SuperVtable { entry: u32 },
        9 Static { def: DefId },
        /// The symbol of a function that was inlined.
        10 Name { symbol: StrId },
    }

    #[derive(Copy)]
    enum LinkKind {
        0 Call,
        1 TailCall,
        2 Drop,
        3 FnPointer,
        4 ClosurePointer,
        5 Unsize,
        /// The panic function of a failed assertion.
        6 Panic,
        /// The function called when unwinding is not allowed to continue.
        7 Abort,
        8 ThreadLocal,
        9 AsmSymbol,
        /// Only for debug information.
        10 Inlined,
    }

    struct Attributes {
        inline: Inline,
        cold: bool,
        never_unwinds: bool,
        naked: bool,
        /// Allocator functions may be removed together with what they allocate.
        allocator: bool,
        section: Option<StrId>,
        align: Option<u64>,
        features: Vec<StrId>,
    }
    #[derive(Copy)]
    enum Inline { 0 None, 1 Hint, 2 Always, 3 Never, 4 Force }

    /// How arguments and result travel.
    struct Abi {
        convention: StrId, args: Vec<Pass>, ret: Pass, variadic: bool, fixed: u32, can_unwind: bool,
    }
    struct Pass { ty: TyId, mode: PassMode }
    enum PassMode {
        0 Ignore,
        1 Direct { a: PassAttributes },
        2 Pair { a: PassAttributes, b: PassAttributes },
        3 Cast { pad: u32, prefix: Vec<Reg>, rest_offset: Option<u64>, rest: Reg, total: u64, consecutive: bool },
        4 Indirect { a: PassAttributes, on_stack: Option<u64> },
        5 IndirectUnsized { a: PassAttributes, meta: PassAttributes },
    }
    #[derive(Copy)]
    struct PassAttributes { flags: u32, extend: Option<Extend>, pointee_size: u64, pointee_align: Option<u64> }
    #[derive(Copy)]
    enum Extend { 0 Zero, 1 Sign }
    #[derive(Copy)]
    struct Reg { kind: RegKind, bytes: u64 }
    #[derive(Copy)]
    enum RegKind { 0 Integer, 1 Float, 2 Vector }

    // ---------------------------------------------------------------- what to generate

    /// A codegen unit of rustc's partition.
    struct Unit { name: StrId, items: Vec<UnitItem> }
    struct UnitItem { item: Item, linkage: Linkage, visibility: Visibility }
    enum Item { 0 Fn { inst: InstId }, 1 Static { def: DefId }, 2 Asm { def: DefId, text: StrId, options: u32 } }
    #[derive(Copy)]
    enum Linkage {
        0 External, 1 AvailableExternally, 2 LinkOnceAny, 3 LinkOnceOdr, 4 WeakAny, 5 WeakOdr, 6 Internal,
        7 ExternalWeak,
    }
    #[derive(Copy)]
    enum Visibility { 0 Default, 1 Hidden, 2 Protected }

    // ---------------------------------------------------------------- bodies

    struct Body {
        code: Code,
        /// Set for a constant that rustc lifted out of `code`.
        promoted: Option<u32>,
        phase: Phase,
        /// Whether any slot mentions a parameter.
        generic: bool,
        span: SpanId,
        args: u32,
        /// The last argument is a tuple that callers pass as separate arguments.
        spread: Option<Local>,
        types: Vec<TyId>,
        consts: Vec<ConstId>,
        links: Vec<LinkKind>,
        locals: Vec<LocalDecl>,
        scopes: Vec<ScopeData>,
        variables: Vec<Variable>,
        blocks: Vec<BlockData>,
    }

    #[derive(Copy)]
    enum Phase {
        /// After borrow checking, before drop elaboration. Has false edges and fake borrows.
        0 Checked,
        /// After drop elaboration.
        1 Elaborated,
        /// What rustc's back end receives.
        2 Runtime,
    }

    #[derive(Copy)]
    struct LocalDecl { ty: TySlot, mutable: bool, span: SpanId, scope: Scope }
    /// `inlined` names the function an inlined scope came from and where it was called.
    #[derive(Copy)]
    struct ScopeData { span: SpanId, parent: Option<Scope>, inlined: Option<Inlined> }
    #[derive(Copy)]
    struct Inlined { def: DefId, call: SpanId, track_caller: bool, link: Option<LinkSlot> }
    /// A variable of the source program, for debug information.
    struct Variable {
        name: StrId, span: SpanId, scope: Scope, argument: Option<u32>, value: VariableValue,
        /// Set if `value` is only this part of the variable, whose type is `of`.
        part: Option<VariablePart>,
    }
    struct VariablePart { of: TySlot, projection: Vec<Projection> }
    enum VariableValue { 0 Place { place: Place }, 1 Const { value: ConstSlot } }

    struct BlockData { cleanup: bool, statements: Vec<Statement>, end: Terminator }
    struct Statement { span: SpanId, scope: Scope, kind: StatementKind }

    enum StatementKind {
        0 Assign { to: Place, value: Rvalue },
        1 FakeRead { cause: FakeRead, place: Place },
        2 SetDiscriminant { place: Place, variant: u32 },
        3 StorageLive { local: Local },
        4 StorageDead { local: Local },
        5 StorageAlloc { local: Local },
        6 Mention { place: Place },
        7 Ascribe { place: Place },
        8 Coverage,
        9 Assume { value: Operand },
        10 CopyNonOverlapping { from: Operand, to: Operand, count: Operand },
        11 ConstEvalCounter,
        12 Nop,
        13 DropHint { place: Place },
    }
    #[derive(Copy)]
    enum FakeRead { 0 MatchGuard, 1 MatchedPlace, 2 GuardBinding, 3 Let, 4 Index }

    struct Place { local: Local, projection: Vec<Projection> }
    enum Projection {
        0 Deref,
        1 Field { index: u32, ty: TySlot },
        2 Index { local: Local },
        3 ConstantIndex { offset: u64, min_length: u64, from_end: bool },
        /// `ty` is the type of the part. For an array it is a shorter one, for a slice the same.
        4 Subslice { from: u64, to: u64, from_end: bool, ty: TySlot },
        5 Downcast { variant: u32 },
        6 OpaqueCast { ty: TySlot },
        7 UnwrapBinder { ty: TySlot },
        8 PhantomDeref,
        9 MaybeDangling,
        10 View { fields: Vec<u32> },
    }

    enum Operand {
        0 Copy { place: Place },
        1 Move { place: Place },
        2 Const { value: ConstSlot },
        3 Check { which: RuntimeCheck },
    }
    /// `true` or `false` as the crate that generates the code is configured.
    #[derive(Copy)]
    enum RuntimeCheck { 0 UndefinedBehaviour, 1 Contracts, 2 Overflow }

    enum Rvalue {
        0 Use { value: Operand },
        1 Repeat { value: Operand, count: ConstSlot },
        2 Ref { kind: Borrow, place: Place },
        3 ThreadLocal { def: DefId, link: LinkSlot },
        4 RawPtr { mutable: bool, for_metadata: bool, place: Place },
        5 Cast { kind: Cast, value: Operand, to: TySlot, link: Option<LinkSlot> },
        6 Binary { op: Binary, a: Operand, b: Operand },
        7 Unary { op: Unary, a: Operand },
        8 Discriminant { place: Place },
        9 Aggregate { kind: Aggregate, fields: Vec<Operand> },
        10 CopyForDeref { place: Place },
        11 WrapBinder { value: Operand, ty: TySlot },
        12 Reborrow { ty: TySlot, mutable: bool, place: Place },
        /// `Use` with permission to skip the retag of references.
        13 UseWithoutRetag { value: Operand },
    }
    #[derive(Copy)]
    enum Borrow { 0 Shared, 1 FakeShallow, 2 FakeDeep, 3 Mut, 4 TwoPhase, 5 ClosureCapture }
    #[derive(Copy)]
    enum Cast {
        0 ExposeProvenance, 1 WithExposedProvenance, 2 ReifyFnPointer, 3 UnsafeFnPointer, 4 ClosureFnPointer,
        5 MutToConstPointer, 6 ArrayToPointer, 7 Unsize, 8 IntToInt, 9 FloatToInt, 10 FloatToFloat, 11 IntToFloat,
        12 PtrToPtr, 13 FnPtrToPtr, 14 Transmute, 15 BoxDerefTransmute, 16 Subtype,
    }
    #[derive(Copy)]
    enum Binary {
        0 Add, 1 AddUnchecked, 2 AddWithOverflow, 3 Sub, 4 SubUnchecked, 5 SubWithOverflow, 6 Mul, 7 MulUnchecked,
        8 MulWithOverflow, 9 Div, 10 Rem, 11 BitXor, 12 BitAnd, 13 BitOr, 14 Shl, 15 ShlUnchecked, 16 Shr,
        17 ShrUnchecked, 18 Eq, 19 Lt, 20 Le, 21 Ne, 22 Ge, 23 Gt, 24 Cmp, 25 Offset,
    }
    #[derive(Copy)]
    enum Unary { 0 Not, 1 Neg, 2 PtrMetadata }
    #[derive(Copy)]
    enum Aggregate {
        0 Array { of: TySlot },
        1 Tuple,
        /// `field` is set for unions: the one field that gets a value.
        2 Adt { ty: TySlot, variant: u32, field: Option<u32> },
        3 Closure { ty: TySlot },
        4 Coroutine { ty: TySlot },
        5 CoroutineClosure { ty: TySlot },
        6 RawPtr { to: TySlot, mutable: bool },
    }

    struct Terminator { span: SpanId, scope: Scope, kind: TerminatorKind }
    enum TerminatorKind {
        0 Goto { to: Block, unroll: Vec<Unroll> },
        /// `targets` has one entry more than `values`: where every other value goes.
        1 Switch { on: Operand, values: Vec<u128>, targets: Vec<Block> },
        2 UnwindResume,
        3 UnwindTerminate { reason: Terminate, link: LinkSlot },
        4 Return,
        5 Unreachable,
        6 Drop { place: Place, to: Block, unwind: Unwind, replace: bool, coroutine_drop: Option<Block>, link: LinkSlot },
        7 Call {
            func: Operand, args: Vec<Operand>, result: Place, to: Option<Block>, unwind: Unwind, source: CallSource,
            fn_span: SpanId, link: LinkSlot,
        },
        8 TailCall { func: Operand, args: Vec<Operand>, fn_span: SpanId, link: LinkSlot },
        9 Assert { cond: Operand, expected: bool, why: Assertion, to: Block, unwind: Unwind, link: LinkSlot },
        10 Yield { value: Operand, resume: Block, argument: Place, drop: Option<Block> },
        11 CoroutineDrop,
        12 FalseEdge { real: Block, imaginary: Block },
        13 FalseUnwind { real: Block, unwind: Unwind },
        14 Asm {
            naked: bool, template: Vec<AsmPiece>, operands: Vec<AsmOperand>, options: u32, targets: Vec<Block>,
            unwind: Unwind,
        },
    }
    #[derive(Copy)]
    enum Unroll { 0 Hint, 1 Full, 2 Never, 3 Count { times: u32 } }
    #[derive(Copy)]
    enum Unwind {
        0 Continue,
        1 Unreachable,
        2 Terminate { reason: Terminate, link: LinkSlot },
        3 Cleanup { to: Block },
    }
    #[derive(Copy)]
    enum Terminate { 0 Abi, 1 InCleanup }
    #[derive(Copy)]
    enum CallSource { 0 Operator, 1 MatchCompare, 2 Misc, 3 Use, 4 Normal }

    enum Assertion {
        0 Bounds { len: Operand, index: Operand },
        1 Overflow { op: Binary, a: Operand, b: Operand },
        2 NegOverflow { a: Operand },
        3 DivisionByZero { a: Operand },
        4 RemainderByZero { a: Operand },
        5 ResumedAfterReturn { kind: StrId },
        6 ResumedAfterPanic { kind: StrId },
        7 ResumedAfterDrop { kind: StrId },
        8 Misaligned { required: Operand, found: Operand },
        9 NullDereference,
        10 NullReference,
        11 InvalidEnum { value: Operand },
    }

    enum AsmPiece { 0 Text { text: StrId }, 1 Operand { index: u32, modifier: Option<u32> } }
    enum AsmOperand {
        0 In { reg: AsmReg, value: Operand },
        1 Out { reg: AsmReg, late: bool, place: Option<Place> },
        2 InOut { reg: AsmReg, late: bool, value: Operand, place: Option<Place> },
        3 Const { value: ConstSlot },
        4 Fn { value: ConstSlot, link: LinkSlot },
        5 Static { def: DefId },
        6 Label { target: u32 },
    }
    enum AsmReg { 0 Fixed { name: StrId }, 1 Class { name: StrId } }
}

impl Code {
    /// The item that the code belongs to.
    pub fn def(&self) -> DefId {
        match *self {
            Code::Item { def }
            | Code::Intrinsic { def }
            | Code::LlvmIntrinsic { def }
            | Code::Virtual { def, .. }
            | Code::VtableShim { def }
            | Code::ReifyShim { def }
            | Code::FnPtrShim { def, .. }
            | Code::ClosureOnceShim { call_once: def, .. }
            | Code::CoroutineInClosureShim { def, .. }
            | Code::ThreadLocalShim { def }
            | Code::FutureDropPollShim { def, .. }
            | Code::DropGlue { def, .. }
            | Code::CloneShim { def, .. }
            | Code::FnAddrShim { def, .. }
            | Code::FnPtrFromPtrShim { def, .. }
            | Code::FnStaticInstanceShim { def, .. }
            | Code::FnStaticAsPtrShim { def, .. }
            | Code::AsyncDropGlueCtorShim { def, .. }
            | Code::AsyncDropGlue { def, .. } => def,
        }
    }
}

impl Body {
    /// The span whose [`Caller`] a call hands on as its hidden argument, given the span and scope of the call. Nothing if
    /// it hands on the location that the instance received itself, which `receives` says.
    ///
    /// Ported from `Body::caller_location_span` in `compiler/rustc_middle/src/mir/mod.rs` of rustc 6f5af70d5, which is
    /// available under MIT or Apache-2.0.
    pub fn caller(&self, receives: bool, mut span: SpanId, scope: Scope) -> Option<SpanId> {
        // Inlined code reports the call it was inlined for, as far out as functions are marked `#[track_caller]`.
        let mut next = self.scopes.get(scope.index());
        // As many steps as there are scopes, in case a damaged file leads in a circle.
        for _ in &self.scopes {
            let Some(data) = next else { break };
            if let Some(inlined) = &data.inlined {
                if !inlined.track_caller {
                    return Some(span);
                }
                span = inlined.call;
            }
            next = data.parent.and_then(|parent| self.scopes.get(parent.index()));
        }
        (!receives).then_some(span)
    }
}
