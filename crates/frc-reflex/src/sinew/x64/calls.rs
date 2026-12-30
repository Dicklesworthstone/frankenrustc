//! Calls, and where arguments and results travel: as the C ABI of x86-64 says for everything but Windows. Where `rustc`
//! does something else between Rust functions, the signature already says so.

use super::*;

/// The address of a function that is not known here. No argument travels in this register.
const CALLEE: Register = 10;

/// Up to this size, a copy on the stack is written piece by piece.
const SMALL_COPY: u32 = 128;

/// What to call.
#[derive(Clone, Copy)]
enum Callee {
    Symbol(Symbol),
    /// The function whose address is in this piece.
    Piece(u32),
}

/// An argument, or a half of one.
#[derive(Clone, Copy)]
struct Sent {
    piece: u32,
    pass: Pass,
    /// The size of its type. The piece may be larger, if the argument is only the lowest part of what is in it.
    bytes: u8,
}

/// Where the pieces of arguments travel, and how many bytes of them on the stack. `frame` says how a place there is called
/// by its distance from the first one.
pub(super) fn places(params: &[(Type, Pass)], frame: impl Fn(u32) -> i32) -> Result<(Vec<Place>, u32)> {
    let mut places = Vec::with_capacity(params.len());
    let (mut ints, mut floats, mut stack) = (0, 0_u8, 0_u32);
    // How many registers of each kind arguments take.
    let count = |some: &[(Type, Pass)]| {
        let (mut ints, mut floats) = (0, 0_u8);
        for (ty, _) in some {
            shape(*ty, |class, _| match class {
                Class::General => ints += 1,
                Class::Vector => floats += 1,
            })?;
        }
        Result::Ok((ints, floats))
    };
    // Whether the argument before found registers for this one as well.
    let mut together = None;
    for (n, &(ty, pass)) in params.iter().enumerate() {
        if let Pass::Stack { size, align } = pass {
            if align > 16 {
                return Err(Skip("an argument on the stack that is aligned to more than 16 bytes"));
            }
            stack = stack.next_multiple_of(align.max(8));
            places.push(Place::Near(frame(stack)));
            // What comes next starts at a multiple of 8 by itself.
            stack = stack.checked_add(size).filter(|end| *end < 1 << 30).ok_or(FAR)?;
            continue;
        }
        let fits = match together {
            Some(fits) => fits,
            None => {
                let others = params[n..].iter().take_while(|(_, pass)| *pass == Pass::WithNext).count();
                let (more_ints, more_floats) = count(params.get(n..=n + others).unwrap_or(&params[n..]))?;
                ints + more_ints <= ARGS.len() && floats + more_floats <= FLOAT_ARGS
            }
        };
        together = (pass == Pass::WithNext).then_some(fits);
        if !fits && ty == Type::I128 {
            stack = stack.next_multiple_of(16);
        }
        let mut pieces = Vec::new();
        shape(ty, |class, bytes| pieces.push((class, bytes)))?;
        for (class, bytes) in pieces {
            let place = match class {
                Class::General if fits => {
                    ints += 1;
                    Place::Register(ARGS[ints - 1])
                }
                Class::Vector if fits => {
                    floats += 1;
                    Place::Register(32 + floats - 1)
                }
                _ => {
                    let bytes = u32::from(bytes).max(8);
                    stack = stack.next_multiple_of(bytes);
                    stack += bytes;
                    Place::Frame(frame(stack - bytes))
                }
            };
            places.push(place);
        }
    }
    Ok((places, stack))
}

/// The registers of a result.
fn result_places(ty: Type) -> Result<Vec<Register>> {
    let (mut ints, mut floats) = (0, 0);
    let mut places = Vec::new();
    shape(ty, |class, _| {
        let count = if class == Class::General { &mut ints } else { &mut floats };
        *count += 1;
        places.push(match (class, *count) {
            (Class::General, 1) => RAX,
            (Class::General, _) => RDX,
            (Class::Vector, count) => 31 + count,
        });
    })?;
    if ints > 2 || floats > 2 {
        return Err(Skip("a result in more than two registers"));
    }
    Ok(places)
}

impl Walk64<'_, '_> {
    /// A call that is an instruction of the body.
    pub(super) fn call(&mut self, inst: &Inst, result: &[u32]) -> Result {
        let [to, args, signature, _] = inst.words;
        match inst.flags.only(Flags::UNWIND) {
            Flags::LEAVES | Flags::NEVER => {}
            _ => return Err(Skip("a call whose panic does not go straight on to the caller")),
        }
        let (body, plan) = (self.body, self.plan);
        let signature = body.signature(Signature(signature));
        let mut sent = Vec::with_capacity(signature.params.len() + 1);
        for (value, &(ty, pass)) in body.list(List(args)).zip(&signature.params) {
            let bytes = ty.bytes().unwrap_or(0).min(16) as u8;
            sent.extend(plan.of(value).iter().map(|piece| Sent { piece: *piece, pass, bytes }));
        }
        let (places, stack) = places(&signature.params, |at| at as i32)?;
        let callee = match inst.op {
            Op::Call => Callee::Symbol(self.target.links.link(Link(to)).0),
            _ => Callee::Piece(self.one(to)),
        };
        // A function that takes any number of arguments wants to know how many registers for floats have one.
        let floats = places.iter().filter(|place| matches!(place, Place::Register(32..))).count();
        let floats = signature.variadic.is_some().then_some(floats);
        self.target.sent = self.target.sent.max(stack);
        self.call_with(callee, &sent, &places, floats)?;
        self.results(result, inst.ty)
    }

    /// A function of the C library that takes and gives floats of one type. It has a name for each of the two.
    pub(super) fn library(&mut self, names: [&'static str; 2], args: &[u32], result: &[u32], ty: Type) -> Result {
        let name = match ty {
            Type::F32 => names[0],
            Type::F64 => names[1],
            _ => return Err(Skip("an operation on lanes")),
        };
        let sent = |value: &u32| Sent { piece: self.one(*value), pass: Pass::Plain, bytes: 8 };
        let sent: Vec<_> = args.iter().map(sent).collect();
        let places: Vec<_> = (32..).map(Place::Register).take(args.len()).collect();
        self.call_with(Callee::Symbol(Symbol::Runtime(name)), &sent, &places, None)?;
        self.results(result, ty)
    }

    /// Brings the arguments to their places and calls. After that, only registers that a callee gives back still have
    /// what was in them.
    fn call_with(&mut self, callee: Callee, sent: &[Sent], places: &[Place], floats: Option<usize>) -> Result {
        if sent.len() != places.len() {
            return Err(Skip("a call with other arguments than its signature"));
        }
        let mut pieces: Vec<u32> = sent.iter().map(|one| one.piece).collect();
        if let Callee::Piece(piece) = callee {
            pieces.push(piece);
        }
        self.prepare(&pieces)?;
        // Those on the stack come first. They take only registers that never hold a piece.
        for (&one, &place) in sent.iter().zip(places) {
            match place {
                Place::Frame(to) => self.send(one, to)?,
                Place::Near(to) => self.briefly(|walk| walk.send_copy(one, to))?,
                Place::Register(_) | Place::Made(_) => {}
            }
        }
        self.store_all(!X64::SAVED)?;
        self.moves.clear();
        for (one, place) in sent.iter().zip(places) {
            if let Place::Register(_) = place {
                self.moves_to(&[one.piece], &[*place])?;
            }
        }
        if let Callee::Piece(piece) = callee {
            self.moves_to(&[piece], &[Place::Register(CALLEE)])?;
        }
        let mut moves = std::mem::take(&mut self.moves);
        self.go(&mut moves)?;
        self.moves = moves;
        for (one, &place) in sent.iter().zip(places) {
            if let (Pass::Zeros | Pass::Sign, Place::Register(to @ ..32)) = (one.pass, place) {
                extend(self.target.code(), gpr(to), gpr(to), one.bytes, one.pass == Pass::Sign)?;
            }
        }
        if let Some(floats) = floats {
            ok(isa::mov_r32_u32(self.target.code(), Gpr::RAX, floats as i64))?;
        }
        match callee {
            Callee::Symbol(to) => self.target.call(to)?,
            Callee::Piece(_) => ok(isa::call_r64(self.target.code(), gpr(CALLEE)))?,
        }
        self.forget(!X64::SAVED);
        self.take_back();
        Ok(())
    }

    fn results(&mut self, result: &[u32], ty: Type) -> Result {
        for (&piece, register) in result.iter().zip(result_places(ty)?) {
            if self.piece(piece).uses != 0 {
                self.claim(register)?;
                self.put(piece, register);
            }
        }
        Ok(())
    }

    /// Puts an argument on the stack, at this distance from its end.
    fn send(&mut self, Sent { piece, pass, bytes: small }: Sent, to: i32) -> Result {
        let Piece { class, bytes, .. } = *self.piece(piece);
        let is_whole = !matches!(pass, Pass::Zeros | Pass::Sign);
        let from = match self.place(piece) {
            Some(Place::Register(register)) if is_whole => register,
            _ => {
                self.bring(piece, X64::spare(class))?;
                X64::spare(class)
            }
        };
        let c = self.target.code();
        if !is_whole {
            extend(c, gpr(from), gpr(from), small, pass == Pass::Sign)?;
        }
        let to = Mem::base(Gpr::RSP, to);
        ok(match (class, bytes) {
            (Class::General, _) => isa::mov_m64_r64(c, to, gpr(from)),
            (Class::Vector, 4) => isa::movss_m32_x(c, to, xmm(from)),
            (Class::Vector, 8) => isa::movsd_m64_x(c, to, xmm(from)),
            (Class::Vector, _) => isa::movups_m128_x(c, to, xmm(from)),
        })
    }

    /// Copies what is at an address to the stack.
    fn send_copy(&mut self, Sent { piece, pass, .. }: Sent, to: i32) -> Result {
        let Pass::Stack { size, .. } = pass else { return Err(Skip("a copy without a size")) };
        let start = gpr(self.need(piece)?);
        let (from, to_part) = (|at: i32| Mem::base(start, at), |at: i32| Mem::base(Gpr::RSP, to + at));
        let through = xmm(SPARE_VECTOR);
        let whole = size & !15;
        let c = self.target.code();
        if whole > SMALL_COPY {
            // From its end to its beginning.
            ok(isa::mov_r32_u32(c, SPARE, whole.into()))?;
            let again = self.target.label();
            self.target.bind(again);
            let c = self.target.code();
            ok(isa::movups_x_m128(c, through, Mem::indexed(start, SPARE, Scale::One, -16)))?;
            ok(isa::movups_m128_x(c, Mem::indexed(Gpr::RSP, SPARE, Scale::One, to - 16), through))?;
            two(c, Two::Sub, 8, SPARE, Operand::Number(16))?;
            self.target.jump_one(Cond::NE, again)?;
        } else {
            for at in (0..whole as i32).step_by(16) {
                ok(isa::movups_x_m128(c, through, from(at)))?;
                ok(isa::movups_m128_x(c, to_part(at), through))?;
            }
        }
        // Not a byte more than there is, since nobody knows what comes behind it.
        let c = self.target.code();
        let mut at = whole as i32;
        let has = |bytes: u32| size & bytes != 0;
        if has(8) {
            ok(isa::mov_r64_m64(c, SPARE, from(at)))?;
            ok(isa::mov_m64_r64(c, to_part(at), SPARE))?;
            at += 8;
        }
        if has(4) {
            ok(isa::mov_r32_m32(c, SPARE, from(at)))?;
            ok(isa::mov_m32_r32(c, to_part(at), SPARE))?;
            at += 4;
        }
        if has(2) {
            ok(isa::movzx_r32_m16(c, SPARE, from(at)))?;
            ok(isa::mov_m16_r16(c, to_part(at), SPARE))?;
            at += 2;
        }
        if has(1) {
            ok(isa::movzx_r32_m8(c, SPARE, from(at)))?;
            ok(isa::mov_m8_r8(c, to_part(at), SPARE))?;
        }
        Ok(())
    }

    pub(super) fn give_back(&mut self, inst: &Inst) -> Result {
        let signature = self.body.signature(self.body.signature.expect("looked up for the arguments"));
        let (ty, pass) = signature.result;
        // A C function returns the address of a result in memory.
        let (value, ty) = match (inst.words[0], hidden(self.body, inst)) {
            (_, Some(address)) => (Some(address), Type::ADDRESS),
            (NONE, None) => (None, ty),
            (value, None) => (Some(Value(value)), ty),
        };
        if let Some(value) = value {
            let pieces = self.plan.of(value);
            self.prepare(pieces)?;
            self.moves.clear();
            let places: Vec<_> = result_places(ty)?.into_iter().map(Place::Register).collect();
            self.moves_to(pieces, &places)?;
            let mut moves = std::mem::take(&mut self.moves);
            self.go(&mut moves)?;
            self.moves = moves;
            if let Pass::Zeros | Pass::Sign = pass {
                extend(self.target.code(), Gpr::RAX, Gpr::RAX, ty.bytes().unwrap_or(8) as u8, pass == Pass::Sign)?;
            }
        }
        // The way out stands behind the last block that is not a cleanup.
        let next = self.body.insts.get(self.now as usize + 1);
        if self.target.cold || next.is_some_and(|next| !self.body.blocks[next.block.index()].cleanup) {
            self.target.jump(X64::way_out(self.body.blocks.len()))?;
        }
        self.take_back();
        Ok(())
    }
}
