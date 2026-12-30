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

/// Where a panic in a call goes.
#[derive(Clone, Copy)]
pub(super) enum Thrown {
    /// There is none.
    Nowhere,
    /// On to the caller.
    Out,
    /// To a cleanup of this function.
    To(Edge),
    /// To the function that ends the program.
    Stop,
    /// Nowhere else: these two are the data of a `catch`, and its handler.
    Caught([u32; 2]),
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

/// Whether a cleanup does nothing but call a function that does not come back.
fn ends_the_program(body: &Body, block: Block) -> bool {
    let mut insts = body.block(block).map(|(_, inst)| inst);
    let is_alone = |inst: &Inst| {
        inst.op == Op::Call && inst.flags.has(Flags::NO_RETURN) && body.list(List(inst.words[1])).next().is_none()
    };
    insts.next().is_some_and(is_alone) && insts.next().is_some_and(|inst| inst.op == Op::Unreachable)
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
        let thrown = self.thrown(inst)?;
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
        self.call_with(callee, &sent, &places, floats, thrown)?;
        self.results(result, inst.ty)
    }

    /// Where a panic in this call or check goes.
    pub(super) fn thrown(&self, inst: &Inst) -> Result<Thrown> {
        match inst.flags.only(Flags::UNWIND) {
            Flags::NEVER => Ok(Thrown::Nowhere),
            Flags::LEAVES => Ok(Thrown::Out),
            Flags::ABORTS => Ok(Thrown::Stop),
            _ => cold(inst).map(Thrown::To).ok_or(Skip("a panic that goes nowhere")),
        }
    }

    /// The call that began at `start` ends here. Notes where a panic in it goes, and writes the code that finds it there.
    /// Registers that a callee gives back have what was in them, and everything else is in the frame.
    pub(super) fn lands(&mut self, start: u32, thrown: Thrown) -> Result {
        let end = self.target.here();
        let pad = match thrown {
            Thrown::Nowhere => return Ok(()),
            Thrown::Out => None,
            Thrown::Stop => Some((self.target.stop(), Action::Stops)),
            Thrown::To(edge) => Some(self.pad(edge)?),
            Thrown::Caught(later) => Some((self.caught(later)?, Action::Catches)),
        };
        self.target.sites.push(Site { start, end, pad });
        Ok(())
    }

    /// The code between a panic and a cleanup.
    fn pad(&mut self, edge: Edge) -> Result<(u32, Action)> {
        let (to, args) = self.edge(edge);
        let mut moves = self.way(to, &args)?;
        // If a cleanup only ends the program, no function further up can catch the panic, so the search for one is over.
        let action = if ends_the_program(self.body, to) { Action::Stops } else { Action::Cleans };
        let known = self.target.pads[to.index()];
        if moves.is_empty() && known != UNBOUND {
            self.moves = moves;
            return Ok((known, action));
        }
        let label = self.target.label();
        if moves.is_empty() {
            self.target.pads[to.index()] = label;
        }
        let exception = self.exception()?;
        let before = std::mem::replace(&mut self.target.cold, true);
        self.target.bind(label);
        ok(isa::mov_m64_r64(self.target.code(), exception, Gpr::RAX))?;
        self.go(&mut moves)?;
        self.target.jump(to.0)?;
        self.target.cold = before;
        self.moves = moves;
        Ok((label, action))
    }

    /// Where the exception is while its cleanup runs. There is only one at a time, since no panic leaves a cleanup.
    fn exception(&mut self) -> Result<Mem> {
        if self.target.exception == 0 {
            self.target.exception = self.frame.room(8, 8)?;
        }
        Ok(Mem::base(Gpr::RBP, self.target.exception))
    }

    /// The cleanup is done, and the panic goes on to the caller.
    pub(super) fn resume(&mut self) -> Result {
        let exception = self.exception()?;
        ok(isa::mov_r64_m64(self.target.code(), gpr(ARGS[0]), exception))?;
        let start = self.target.here();
        self.target.call(Symbol::Runtime("_Unwind_Resume"))?;
        self.lands(start, Thrown::Out)?;
        ok(isa::ud2(self.target.code()))
    }

    /// Calls a function with one argument. If that panics, calls another one with this argument and the exception.
    pub(super) fn catch(&mut self, inst: &Inst, result: &[u32]) -> Result {
        let [function, data, handler, _] = inst.words.map(Value);
        let later = [self.plan.one(data), self.plan.one(handler)];
        self.hold(&later)?;
        let sent = [Sent { piece: later[0], pass: Pass::Plain, bytes: 8 }];
        let callee = Callee::Piece(self.plan.one(function));
        self.call_with(callee, &sent, &[Place::Register(ARGS[0])], None, Thrown::Caught(later))?;
        self.results(result, inst.ty)
    }

    /// Leaves 0 in the register of the result if there was no panic. After one, calls the handler and leaves 1.
    fn caught(&mut self, later: [u32; 2]) -> Result<u32> {
        let (label, done) = (self.target.label(), self.target.label());
        self.target.number(Class::General, RAX, 0)?;
        let is_cold = std::mem::replace(&mut self.target.cold, true);
        if is_cold {
            self.target.jump(done)?;
        }
        self.target.bind(label);
        ok(isa::mov_r64_r64(self.target.code(), gpr(ARGS[1]), Gpr::RAX))?;
        self.moves.clear();
        self.moves_to(&later, &[ARGS[0], CALLEE].map(Place::Register))?;
        let mut moves = std::mem::take(&mut self.moves);
        self.go(&mut moves)?;
        self.moves = moves;
        let start = self.target.here();
        ok(isa::call_r64(self.target.code(), gpr(CALLEE)))?;
        self.lands(start, Thrown::Out)?;
        self.target.number(Class::General, RAX, 1)?;
        if !is_cold {
            self.target.jump(done)?;
        }
        self.target.cold = is_cold;
        self.target.bind(done);
        Ok(label)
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
        self.call_with(Callee::Symbol(Symbol::Runtime(name)), &sent, &places, None, Thrown::Nowhere)?;
        self.results(result, ty)
    }

    /// A function of the C library that works on memory.
    pub(super) fn memory(&mut self, name: &'static str, args: [u32; 3], result: &[u32]) -> Result {
        let sent = args.map(|value| Sent { piece: self.one(value), pass: Pass::Plain, bytes: 8 });
        let places = [ARGS[0], ARGS[1], ARGS[2]].map(Place::Register);
        self.call_with(Callee::Symbol(Symbol::Runtime(name)), &sent, &places, None, Thrown::Nowhere)?;
        self.results(result, if result.is_empty() { Type::NOTHING } else { Type::I32 })
    }

    /// Brings the arguments to their places and calls. After that, only registers that a callee gives back still have
    /// what was in them.
    fn call_with(
        &mut self,
        callee: Callee,
        sent: &[Sent],
        places: &[Place],
        floats: Option<usize>,
        thrown: Thrown,
    ) -> Result {
        if sent.len() != places.len() {
            return Err(Skip("a call with other arguments than its signature"));
        }
        if let Thrown::To(edge) = thrown {
            let (_, args) = self.edge(edge);
            self.hold(&args)?;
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
        self.store_all(!X64::SAVED, self.now + 1)?;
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
        let start = self.target.here();
        match callee {
            Callee::Symbol(to) => self.target.call(to)?,
            Callee::Piece(_) => ok(isa::call_r64(self.target.code(), gpr(CALLEE)))?,
        }
        self.forget(!X64::SAVED);
        self.lands(start, thrown)?;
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
        let start = self.need(piece)?;
        let mut done = 0;
        if size > SMALL_COPY {
            // From the end of what 16 bytes divide to its beginning.
            done = size & !15;
            ok(isa::mov_r32_u32(self.target.code(), SPARE, done.into()))?;
            let again = self.target.label();
            self.target.bind(again);
            let (c, through) = (self.target.code(), xmm(SPARE_VECTOR));
            ok(isa::movups_x_m128(c, through, Mem::indexed(gpr(start), SPARE, Scale::One, -16)))?;
            ok(isa::movups_m128_x(c, Mem::indexed(Gpr::RSP, SPARE, Scale::One, to - 16), through))?;
            two(c, Two::Sub, 8, SPARE, Operand::Number(16))?;
            self.target.jump_one(Cond::NE, again)?;
        }
        // Not a byte more than there is, since nobody knows what comes behind it.
        let part = |base, offset| Reached { base: Start::Register(base), index: None, offset };
        self.copy_steps(part(Gpr::RSP.number(), to + done as i32), part(start, done as i32), size - done)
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
