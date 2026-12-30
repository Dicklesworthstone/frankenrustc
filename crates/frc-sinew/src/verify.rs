//! Checks that a body means something.
//!
//! Whoever makes a body or changes one can ask. A sound body can be printed, carried out and turned into machine code
//! without a check of any number in it. What is *not* found here: that the body means what its source says.
//!
//! A call may leave a block in the middle. So it is not enough that a definition stands in a block that every way to a
//! use goes through. It also has to stand before the instruction where that way leaves the block. Therefore dominators
//! are not blocks here but places: every block knows the last instruction that is on every way to it.

use std::fmt;

use crate::body::*;
use crate::ops::{Effect, Flags, Op, Where, Word};
use crate::types::{Kind, Scalar, Type};

/// What is wrong, and where.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Flaw {
    pub fault: Fault,
    /// The instruction, if it is about one.
    pub value: Option<Value>,
    pub block: Option<Block>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Fault {
    /// There is no block, or no signature, or the first scope is missing.
    Incomplete,
    /// A block without an instruction that ends it.
    NoEnd,
    /// An instruction that is in no block or behind the end of one. What it does would get lost.
    Lost,
    /// A block that nothing leads to. The same goes for what stands there.
    Unreached,
    /// An argument that does not stand at the beginning, or with the wrong number.
    Misplaced,
    /// Flags that the operation does not take, or that contradict each other.
    Flags,
    /// A word that should be zero.
    Stray,
    /// A number that leads nowhere.
    NoSuch(Word),
    /// An operation or a type with parameters after they have been replaced.
    Parameters,
    /// A value that is not there yet, or not on every way.
    BeforeDefinition(Value),
    /// A block that comes before one whose values it uses, or after one for unwinding although it is not. Or a variable
    /// that does not stand behind an instruction, or that comes after one further down.
    Order,
    /// A check wants to know from where the function was called, but the function does not get that.
    NotLocated,
    /// The operands or the result have other types than the operation needs, which are these.
    WrongType(&'static str),
    /// An edge with other arguments than its block takes.
    Arguments,
    /// A call or check that does not say what happens if it unwinds, or says it wrongly.
    MissingCleanup,
    /// An edge from a cleanup to other code, or to a cleanup without unwinding, or to the first block.
    WrongWay,
    /// Ends the block in a way that is wrong here: `resume` outside of a cleanup, or `return` in one.
    WrongEnd,
    /// The same number twice in a switch, or one that the value cannot have.
    Cases,
}

impl fmt::Display for Flaw {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(value) = self.value {
            write!(f, "v{}: ", value.0)?;
        } else if let Some(block) = self.block {
            write!(f, "b{}: ", block.0)?;
        }
        match &self.fault {
            Fault::Incomplete => f.write_str("the body has no block, no signature or no first scope"),
            Fault::NoEnd => f.write_str("the block has no end"),
            Fault::Lost => f.write_str("the instruction is not in a block, so it would get lost"),
            Fault::Unreached => f.write_str("nothing leads to the block"),
            Fault::Misplaced => f.write_str("an argument has to stand at the beginning, with its number"),
            Fault::Flags => f.write_str("the operation does not take these flags"),
            Fault::Stray => f.write_str("a word that means nothing here is not zero"),
            Fault::NoSuch(what) => write!(f, "there is no such {what:?}"),
            Fault::Parameters => f.write_str("types with parameters are only allowed in the state Generic"),
            Fault::BeforeDefinition(value) => write!(f, "v{} is not known on every way to here", value.0),
            Fault::Order => f.write_str("the block or the variable stands in the wrong place"),
            Fault::NotLocated => f.write_str("the function does not know from where it is called"),
            Fault::WrongType(rule) => write!(f, "wrong type: {rule}"),
            Fault::Arguments => f.write_str("the edge has other arguments than its block takes"),
            Fault::MissingCleanup => f.write_str("it has to say what happens on unwinding"),
            Fault::WrongWay => f.write_str("an edge leads into or out of a cleanup, or to the first block"),
            Fault::WrongEnd => f.write_str("the block may not end like this here"),
            Fault::Cases => f.write_str("a number stands twice in the switch, or the value cannot have it"),
        }
    }
}

type Result<T = ()> = std::result::Result<T, Fault>;

fn require(holds: bool, fault: Fault) -> Result {
    if holds { Ok(()) } else { Err(fault) }
}

/// Finds the first flaw of a body, if it has one.
pub fn verify(body: &Body) -> std::result::Result<(), Flaw> {
    let whole = |fault| Flaw { fault, value: None, block: None };
    let signature = body.signature.and_then(|signature| body.find_signature(signature));
    let first = body.scopes.first().is_some_and(|scope| scope.inside.is_none());
    let (Some(signature), true, false) = (signature, first, body.blocks.is_empty()) else {
        return Err(whole(Fault::Incomplete));
    };
    let verifier = Verifier { body, signature };
    verifier.tables().map_err(whole)?;
    verifier.blocks()?;
    for (n, inst) in body.insts.iter().enumerate() {
        let flaw = |fault| Flaw { fault, value: Some(Value(n as u32)), block: Some(inst.block) };
        verifier.words(inst).map_err(flaw)?;
    }
    let places = Places::new(body);
    for (n, data) in body.blocks.iter().enumerate() {
        let block = Block(n as u32);
        if places.order[n] == NONE {
            return Err(Flaw { fault: Fault::Unreached, value: None, block: Some(block) });
        }
        for value in (data.first..data.end).map(Value) {
            let flaw = |fault| Flaw { fault, value: Some(value), block: Some(block) };
            verifier.uses(value, &places).map_err(flaw)?;
            verifier.types(value).map_err(flaw)?;
            verifier.ways(value).map_err(flaw)?;
        }
    }
    let mut last = Value(0);
    for variable in &body.variables {
        let flaw = |fault| Flaw { fault, value: Some(variable.from), block: None };
        require(last <= variable.from, Fault::Order).map_err(flaw)?;
        verifier.variable(variable, &places).map_err(flaw)?;
        last = variable.from;
    }
    Ok(())
}

struct Verifier<'b> {
    body: &'b Body,
    signature: SignatureData,
}

/// For every block, the last instruction that is on every way to it.
struct Places {
    /// The number of a block in an order in which it comes after those that every way to it goes through. `NONE` if
    /// there is no way.
    order: Vec<u32>,
    /// The instruction where that way leaves the block before. What stands before it is known in this block.
    left_at: Vec<u32>,
    /// The blocks below this one in the tree have the numbers from `number` up to `number + size`.
    number: Vec<u32>,
    size: Vec<u32>,
    /// The blocks right below this one, by their numbers.
    below: Vec<Vec<u32>>,
}

impl Places {
    fn new(body: &Body) -> Places {
        let count = body.blocks.len();
        let mut order = vec![NONE; count];
        // Where the block can be left, and for whom.
        let mut exits: Vec<Vec<(u32, u32)>> = vec![Vec::new(); count];
        let mut ways_to: Vec<Vec<u32>> = vec![Vec::new(); count];
        for (n, data) in body.blocks.iter().enumerate() {
            for value in data.first..data.end {
                for edge in body.edges(&body.insts[value as usize]) {
                    let to = body.edge(edge).0;
                    exits[n].push((value, to.0));
                }
            }
        }
        // Depth first, without recursion, since bodies can have very many blocks.
        let mut last = Vec::with_capacity(count);
        let mut seen = vec![false; count];
        let mut stack = vec![(0, 0)];
        seen[0] = true;
        while let Some((block, next)) = stack.last_mut() {
            let from = *block;
            if let Some(&(value, to)) = exits[from].get(*next) {
                *next += 1;
                ways_to[to as usize].push(value);
                if !std::mem::replace(&mut seen[to as usize], true) {
                    stack.push((to as usize, 0));
                }
            } else {
                last.push(from);
                stack.pop();
            }
        }
        last.reverse();
        for (n, block) in last.iter().enumerate() {
            order[*block] = n as u32;
        }

        // Cooper, Harvey and Kennedy, "A Simple, Fast Dominance Algorithm", with places in the place of blocks.
        let mut left_at = vec![NONE; count];
        let block_of = |value: u32| body.insts[value as usize].block.index();
        loop {
            let mut changed = false;
            for &block in &last[1..] {
                let known = |way: &&u32| block_of(**way) == 0 || left_at[block_of(**way)] != NONE;
                let new = ways_to[block].iter().filter(known).copied().reduce(|mut one, mut other| {
                    while block_of(one) != block_of(other) {
                        // The later block is on no way to the earlier one that all of them take.
                        if order[block_of(one)] > order[block_of(other)] {
                            one = left_at[block_of(one)];
                        } else {
                            other = left_at[block_of(other)];
                        }
                    }
                    one.min(other)
                });
                let new = new.expect("one block before it comes earlier in the order");
                changed |= std::mem::replace(&mut left_at[block], new) != new;
            }
            if !changed {
                break;
            }
        }

        let mut size = vec![1; count];
        for &block in last[1..].iter().rev() {
            size[block_of(left_at[block])] += size[block];
        }
        let (mut number, mut next) = (vec![0; count], vec![1; count]);
        let mut below = vec![Vec::new(); count];
        for &block in &last[1..] {
            let above = block_of(left_at[block]);
            number[block] = next[above];
            next[above] += size[block];
            next[block] = number[block] + 1;
            below[above].push(block as u32);
        }
        Places { order, left_at, number, size, below }
    }

    /// Whether a value is known at an instruction, which nothing but the way to it decides.
    fn knows(&self, body: &Body, at: Value, value: Value) -> bool {
        let (of, here) = (body.inst(value).block.index(), body.inst(at).block.index());
        if of == here {
            return value.0 < at.0;
        }
        let number = self.number[here];
        if self.order[of] == NONE || !(self.number[of]..self.number[of] + self.size[of]).contains(&number) {
            return false;
        }
        // The way goes through one of the blocks right below, the last one whose number is not larger.
        let through = self.below[of].partition_point(|block| self.number[*block as usize] <= number) - 1;
        value.0 < self.left_at[self.below[of][through] as usize]
    }
}

impl Verifier<'_> {
    fn tables(&self) -> Result {
        let body = self.body;
        for (n, scope) in body.scopes.iter().enumerate().skip(1) {
            require(scope.inside.is_some_and(|inside| inside.index() < n), Fault::NoSuch(Word::Scope))?;
        }
        for slot in &body.slots {
            self.is_type(slot.ty)?;
            require(slot.align.is_power_of_two(), Fault::NoSuch(Word::Slot))?;
        }
        let data = &body.blocks[0];
        let params = body.insts.get(data.first as usize..data.end as usize).unwrap_or_default();
        let params = params.iter().take_while(|inst| inst.op == Op::Param).map(|inst| inst.ty);
        require(!data.cleanup, Fault::WrongWay)?;
        self.passes(&self.signature)?;
        let last = self.signature.params.last();
        require(!body.located || last == Some(&(Type::ADDRESS, Pass::Plain)), Fault::NotLocated)?;
        require(params.eq(self.signature.params.iter().map(|(ty, _)| *ty)), Fault::Arguments)
    }

    /// Whether all blocks have an end and all instructions a block, and cleanups come last.
    fn blocks(&self) -> std::result::Result<(), Flaw> {
        let body = self.body;
        let mut found = 0;
        // Where the first cleanup begins, and the last other block.
        let (mut cold, mut last) = (u32::MAX, 0);
        for (n, data) in body.blocks.iter().enumerate() {
            let block = Block(n as u32);
            let flaw = |fault, value| Flaw { fault, value, block: Some(block) };
            let Some(insts) = body.insts.get(data.first as usize..data.end as usize) else {
                return Err(flaw(Fault::NoEnd, None));
            };
            let Some((end, inside)) = insts.split_last() else { return Err(flaw(Fault::NoEnd, None)) };
            if !end.op.ends() {
                return Err(flaw(Fault::NoEnd, None));
            }
            let mut params = 0;
            for (inst, value) in insts.iter().zip(data.first..) {
                if inst.block != block {
                    return Err(flaw(Fault::Lost, Some(Value(value))));
                }
                if inst.op == Op::Param {
                    if value - data.first != params || inst.words[0] != params {
                        return Err(flaw(Fault::Misplaced, Some(Value(value))));
                    }
                    params += 1;
                }
            }
            if let Some(n) = inside.iter().position(|inst| inst.op.ends()) {
                // What stands behind it is lost.
                return Err(flaw(Fault::Lost, Some(Value(data.first + n as u32 + 1))));
            }
            found += insts.len();
            if data.cleanup {
                cold = cold.min(data.first);
            } else {
                last = last.max(data.first);
            }
        }
        if last > cold {
            return Err(Flaw { fault: Fault::Order, value: None, block: Some(body.insts[last as usize].block) });
        }
        if found != body.insts.len() {
            let inside = |value: usize, inst: &Inst| {
                let data = body.blocks.get(inst.block.index());
                data.is_some_and(|data| (data.first as usize..data.end as usize).contains(&value))
            };
            let lost = body.insts.iter().enumerate().position(|(value, inst)| !inside(value, inst));
            return Err(Flaw { fault: Fault::Lost, value: lost.map(|value| Value(value as u32)), block: None });
        }
        Ok(())
    }

    fn is_type(&self, ty: Type) -> Result {
        require(ty.is_sound(), Fault::NoSuch(Word::Type))?;
        match ty.kind() {
            Kind::Generic(_) if self.body.state == State::Concrete => Err(Fault::Parameters),
            Kind::Generic(n) => require((n as usize) < self.body.types.len(), Fault::NoSuch(Word::Type)),
            _ => Ok(()),
        }
    }

    fn is_edge(&self, edge: Edge, what: Word) -> Result {
        let found = self.body.find_edge(edge).filter(|(block, _)| block.index() < self.body.blocks.len());
        require(found.is_some(), Fault::NoSuch(what))
    }

    /// Whether every word leads to what the table says, and the flags mean something.
    fn words(&self, inst: &Inst) -> Result {
        let (body, row) = (self.body, inst.op.row());
        require(row.at == Where::Both || body.state == State::Generic, Fault::Parameters)?;
        require(row.flags.takes(inst.flags), Fault::Flags)?;
        self.is_type(inst.ty)?;
        for (what, word) in row.words.into_iter().zip(inst.words) {
            let missing = Fault::NoSuch(what);
            let index = word as usize;
            match what {
                Word::No => require(word == 0, Fault::Stray)?,
                Word::Rest | Word::Number | Word::Offset | Word::Long | Word::Bits => {}
                Word::Value => require(index < body.insts.len(), missing)?,
                Word::Maybe => require(word == NONE || index < body.insts.len(), missing)?,
                Word::List => {
                    let list = body.find_list(List(word)).ok_or(missing.clone())?;
                    require(list.iter().all(|value| (*value as usize) < body.insts.len()), missing)?;
                }
                Word::Numbers => require(body.find_list(List(word)).is_some(), missing)?,
                Word::Edge => self.is_edge(Edge(word), what)?,
                Word::Cold => require(word == NONE || self.is_edge(Edge(word), what).is_ok(), missing)?,
                Word::Cases => {
                    for (_, edge) in body.find_cases(Cases(word)).ok_or(missing)? {
                        self.is_edge(edge, what)?;
                    }
                }
                Word::Slot => require(index < body.slots.len(), missing)?,
                Word::Link => require(index < body.links.len(), missing)?,
                Word::Scope => require(index < body.scopes.len(), missing)?,
                Word::Panic => {
                    let panic = body.find_panic(Panic(word)).ok_or(missing.clone())?;
                    let links = |link: Link| link.index() < body.links.len();
                    require(links(panic.function) && panic.place.is_none_or(links), missing)?;
                    require(panic.place.is_some() || body.located, Fault::NotLocated)?;
                }
                Word::Signature => {
                    let signature = body.find_signature(Signature(word)).ok_or(missing)?;
                    self.passes(&signature)?;
                }
                Word::Range => require(word == NONE || body.find_range(Range(word)).is_some(), missing)?,
                Word::Type => self.is_type(Type::from_bits(word))?,
            }
        }
        Ok(())
    }

    /// Whether arguments and results can travel as a signature says.
    fn passes(&self, signature: &SignatureData) -> Result {
        let small = |ty: Type| ty.as_scalar().is_some_and(|of| of == Scalar::Bool || of.is_int() && of.bytes() < 8);
        let (result, pass) = signature.result;
        self.is_type(result)?;
        let returns = match pass {
            Pass::Plain => true,
            Pass::Zeros | Pass::Sign => small(result),
            Pass::Stack { .. } | Pass::Result | Pass::WithNext => false,
        };
        require(returns, Fault::WrongType("a result travels in registers"))?;
        for (n, (ty, pass)) in signature.params.iter().enumerate() {
            self.is_type(*ty)?;
            let travels = match pass {
                Pass::Plain => !ty.is_nothing() && !matches!(ty.kind(), Kind::Tuple { .. }),
                Pass::Zeros | Pass::Sign => small(*ty),
                Pass::Stack { .. } => *ty == Type::ADDRESS,
                Pass::Result => *ty == Type::ADDRESS && result.is_nothing(),
                Pass::WithNext => ty.as_scalar().is_some() && n + 1 < signature.params.len(),
            };
            require(travels, Fault::WrongType("an argument that can travel as the signature says"))?;
        }
        let named = signature.variadic.is_none_or(|named| named as usize <= signature.params.len());
        require(named, Fault::NoSuch(Word::Signature))
    }

    /// Whether the values that an instruction uses are known there, those on its edges included.
    fn uses(&self, at: Value, places: &Places) -> Result {
        let body = self.body;
        let inst = body.inst(at);
        let known = |value: Value| {
            // An argument on an edge is a number that nobody has looked at yet.
            require(value.index() < body.insts.len(), Fault::NoSuch(Word::Value))?;
            require(!self.ty(value).is_nothing(), Fault::WrongType("a value"))?;
            require(places.knows(body, at, value), Fault::BeforeDefinition(value))?;
            require(value < at, Fault::Order)
        };
        for (what, word) in inst.op.row().words.into_iter().zip(inst.words) {
            match what {
                Word::Value => known(Value(word))?,
                Word::Maybe if word != NONE => known(Value(word))?,
                Word::List => body.list(List(word)).try_for_each(known)?,
                _ => {}
            }
        }
        body.edges(inst).try_for_each(|edge| body.edge(edge).1.try_for_each(known))
    }

    /// Whether a variable is behind an instruction, and there is something at its home.
    fn variable(&self, variable: &Variable, places: &Places) -> Result {
        let (body, from) = (self.body, variable.from);
        // Nothing comes behind the end of a block.
        require(body.insts.get(from.index()).is_some_and(|inst| !inst.op.ends()), Fault::Order)?;
        let path = body.find_list(variable.path).ok_or(Fault::NoSuch(Word::Numbers))?;
        match variable.home {
            Home::Slot(slot) => {
                require(slot.index() < body.slots.len(), Fault::NoSuch(Word::Slot))?;
                require(!path.is_empty(), Fault::WrongType("where in the slot the variable is"))
            }
            Home::Value(value) => {
                require(value.index() < body.insts.len(), Fault::NoSuch(Word::Value))?;
                let ty = self.ty(value);
                let fits = if path.is_empty() { !ty.is_nothing() } else { ty == Type::ADDRESS };
                require(fits, Fault::WrongType("a value, or the address from where the path goes on"))?;
                require(value == from || places.knows(body, from, value), Fault::BeforeDefinition(value))
            }
        }
    }

    /// Whether edges fit their blocks, and unwinding goes where it may.
    fn ways(&self, at: Value) -> Result {
        let body = self.body;
        let inst = body.inst(at);
        let cleanup = body.blocks[inst.block.index()].cleanup;
        let mut cold = None;
        for (what, word) in inst.op.row().words.into_iter().zip(inst.words) {
            if what == Word::Cold {
                cold = Some(word != NONE);
            }
        }
        if let Some(has_edge) = cold {
            let says = inst.flags.only(Flags::UNWIND);
            let fits = match says {
                Flags::CLEANS => has_edge && !cleanup,
                Flags::LEAVES => !has_edge && !cleanup,
                Flags::ABORTS | Flags::NEVER => !has_edge,
                _ => false,
            };
            require(fits, Fault::MissingCleanup)?;
        }
        for edge in body.edges(inst) {
            let (to, args) = body.edge(edge);
            let target = &body.blocks[to.index()];
            require(to != Block(0) && target.cleanup == (cleanup || cold.is_some()), Fault::WrongWay)?;
            let params = body.block(to).map(|(_, inst)| inst).take_while(|inst| inst.op == Op::Param);
            require(params.map(|inst| inst.ty).eq(args.map(|value| self.ty(value))), Fault::Arguments)?;
        }
        match inst.op {
            Op::Resume => require(cleanup, Fault::WrongEnd),
            Op::Return | Op::TailCall | Op::TailCallAddress => require(!cleanup, Fault::WrongEnd),
            _ => Ok(()),
        }
    }

    fn ty(&self, value: Value) -> Type {
        self.body.inst(value).ty
    }

    /// Whether the types of the operands and of the result fit the operation.
    fn types(&self, at: Value) -> Result {
        let body = self.body;
        let inst = body.inst(at);
        let (ty, flags) = (inst.ty, inst.flags);
        let [a, b, c, d] = inst.words;
        let of = |word: u32| self.ty(Value(word));
        let need = |holds: bool, rule| require(holds, Fault::WrongType(rule));
        let none = || need(ty.is_nothing(), "no result");
        let lane = |ty: Type, fits: fn(Scalar) -> bool| ty.lane().is_some_and(fits);
        let int = |ty| lane(ty, Scalar::is_int);
        let float = |ty| lane(ty, Scalar::is_float);
        let bits = |ty| lane(ty, |of| of.is_int() || of == Scalar::Bool);
        let address = |ty| ty == Type::ADDRESS;
        let addresses = |ty| lane(ty, |of| of == Scalar::Address);
        let int_scalar = |ty: Type| ty.as_scalar().is_some_and(Scalar::is_int);
        let tuple_of = |one: Type, other: Scalar| one.as_scalar().is_some_and(|one| ty == Type::tuple(&[one, other]));
        let as_lanes = |other: Type| ty.lanes() == other.lanes();
        // Whether `other` can hold for each lane of `ty` whether it counts.
        let mask = |other: Type, ty: Type| int(other) && other.lanes().is_some() && other.lanes() == ty.lanes();
        // What a value is that can be stored, or go from block to block.
        let whole = |ty: Type| !ty.is_nothing() && !matches!(ty.kind(), Kind::Tuple { .. });
        let compared = |operand: Type| match operand.lane() {
            Some(_) if operand.lanes().is_none() => ty == Type::BOOL,
            Some(lane) => Scalar::int(lane.bytes()).is_some_and(|int| ty == operand.with_lane(int)),
            None => false,
        };

        match inst.op {
            Op::Param => need(whole(ty), "a value that is no tuple"),
            Op::Const => need(
                ty.as_scalar().is_some_and(|of| inst.bits() & !crate::body::mask(of) == 0),
                "a scalar that can have this number",
            ),
            Op::Undefined => need(whole(ty), "a value that is no tuple"),
            Op::Tuple => {
                let parts = body.list(List(a)).map(|value| self.ty(value).as_scalar()).collect::<Option<Vec<_>>>();
                let fits = parts.is_some_and(|parts| (2..=4).contains(&parts.len()) && ty == Type::tuple(&parts));
                need(fits, "a tuple of two to four scalars")
            }
            Op::Part => need(of(a).part(b) == Some(ty), "that part of a tuple"),

            Op::Slot | Op::Link | Op::ThreadLocal => need(address(ty), "an address"),
            Op::Offset => need(addresses(ty) && of(a) == ty, "addresses"),
            Op::Index => {
                need(addresses(ty) && of(a) == ty && of(b) == ty.with_lane(Scalar::I64), "an address and an i64")
            }
            Op::Distance => {
                need(address(of(a)) && address(of(b)) && ty == Type::I64, "two addresses, and as result an i64")
            }
            Op::MaskAddress => need(address(ty) && address(of(a)) && of(b) == Type::I64, "an address and an i64"),
            Op::Entry => need(address(of(a)) && (address(ty) || ty == Type::I64), "an address from an address"),
            Op::Number | Op::Expose => {
                need(addresses(of(a)) && ty == of(a).with_lane(Scalar::I64), "an i64 from an address")
            }
            Op::FromExposed => need(addresses(ty) && of(a) == ty.with_lane(Scalar::I64), "an address from an i64"),

            Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Div
            | Op::Rem
            | Op::AddLimited
            | Op::SubLimited
            | Op::MulCarryless
            | Op::Min
            | Op::Max => need(int(ty) && of(a) == ty && of(b) == ty, "integers of one type"),
            Op::And | Op::Or | Op::Xor => need(bits(ty) && of(a) == ty && of(b) == ty, "integers of one type"),
            Op::Shl | Op::Shr | Op::RotateLeft | Op::RotateRight => {
                need(int(ty) && of(a) == ty && int(of(b)) && as_lanes(of(b)), "an integer, and by how much to shift")
            }
            Op::FunnelLeft | Op::FunnelRight => need(
                int(ty) && of(a) == ty && of(b) == ty && int(of(c)) && as_lanes(of(c)),
                "two integers of one type, and by how much to shift",
            ),
            Op::Neg | Op::CountOnes | Op::LeadingZeros | Op::TrailingZeros | Op::SwapBytes | Op::ReverseBits => {
                need(int(ty) && of(a) == ty, "integers of one type")
            }
            Op::Not => need(bits(ty) && of(a) == ty, "integers of one type"),
            Op::AddOver | Op::SubOver | Op::MulOver => need(
                int(of(a)) && of(b) == of(a) && tuple_of(of(a), Scalar::Bool),
                "integers of one type, and as result a tuple with a bool",
            ),
            Op::MulWide => need(
                int_scalar(of(a))
                    && [b, c, d].into_iter().all(|other| of(other) == of(a))
                    && of(a).as_scalar().is_some_and(|half| tuple_of(of(a), half)),
                "integers of one type, and as result two of them",
            ),

            Op::Eq | Op::Ne | Op::Lt | Op::Le => need(
                lane(of(a), |of| !of.is_float()) && of(b) == of(a) && compared(of(a)),
                "integers or addresses of one type, and as result a bool or lanes of the same size",
            ),
            Op::Compare => need(
                of(a).as_scalar().is_some_and(|of| !of.is_float()) && of(b) == of(a) && ty == Type::I8,
                "scalars of one type, and as result an i8",
            ),
            Op::FloatEq | Op::FloatNe | Op::FloatLt | Op::FloatLe => need(
                float(of(a)) && of(b) == of(a) && compared(of(a)),
                "floats of one type, and as result a bool or lanes of the same size",
            ),
            Op::Select => need(
                whole(ty) && of(b) == ty && of(c) == ty && (of(a) == Type::BOOL || mask(of(a), ty)),
                "a bool or a mask, and two values of one type",
            ),

            Op::FloatAdd
            | Op::FloatSub
            | Op::FloatMul
            | Op::FloatDiv
            | Op::FloatRem
            | Op::CopySign
            | Op::FloatMin
            | Op::FloatMax
            | Op::FloatMinimum
            | Op::FloatMaximum => need(float(ty) && of(a) == ty && of(b) == ty, "floats of one type"),
            Op::FloatNeg | Op::FloatAbs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Trunc | Op::Round | Op::RoundEven => {
                need(float(ty) && of(a) == ty, "floats of one type")
            }
            Op::MulAdd | Op::MulAddRelaxed => {
                need(float(ty) && of(a) == ty && of(b) == ty && of(c) == ty, "floats of one type")
            }

            Op::Truncate => need(
                int(of(a)) && bits(ty) && as_lanes(of(a)) && (ty.bytes() < of(a).bytes() || ty == Type::BOOL),
                "an integer, and as result a smaller one or a bool",
            ),
            Op::Extend => need(
                bits(of(a)) && int(ty) && as_lanes(of(a)) && (ty.bytes() > of(a).bytes() || of(a) == Type::BOOL),
                "an integer or a bool, and as result a larger integer",
            ),
            Op::IntToFloat => need(int(of(a)) && float(ty) && as_lanes(of(a)), "a float from an integer"),
            Op::FloatToInt => need(float(of(a)) && int(ty) && as_lanes(of(a)), "an integer from a float"),
            Op::FloatToFloat => {
                need(float(of(a)) && float(ty) && as_lanes(of(a)) && ty != of(a), "a float from another float")
            }
            Op::Bits => {
                let open = |ty: Type| matches!(ty.kind(), Kind::Generic(_));
                let same = ty.bytes().is_some() && ty.bytes() == of(a).bytes();
                need(same || whole(ty) && whole(of(a)) && (open(ty) || open(of(a))), "values of one size")
            }

            Op::Load => {
                need(whole(ty) && address(of(a)), "a value from an address")?;
                need(d == NONE || ty.as_scalar().is_some(), "a scalar, if it has a range")
            }
            Op::Store => {
                need(address(of(a)) && whole(of(b)), "an address and a value")?;
                none()
            }
            Op::Copy | Op::Move => {
                need(address(of(a)) && address(of(b)) && of(c) == Type::I64, "two addresses and an i64")?;
                none()
            }
            Op::Fill => {
                need(address(of(a)) && of(b) == Type::I8 && of(c) == Type::I64, "an address, an i8 and an i64")?;
                none()
            }
            Op::CompareBytes => need(
                address(of(a)) && address(of(b)) && of(c) == Type::I64 && ty == Type::I32,
                "two addresses and an i64, and as result an i32",
            ),
            Op::Prefetch => {
                need(address(of(a)), "an address")?;
                require(b <= 2 && c <= 3, Fault::NoSuch(Word::Number))?;
                none()
            }

            Op::AtomicLoad => {
                self.order(inst, &[Flags::RELAXED, Flags::ACQUIRE, Flags::SEQUENTIAL])?;
                need(address(of(a)) && atomic(ty), "a scalar from an address")
            }
            Op::AtomicStore => {
                self.order(inst, &[Flags::RELAXED, Flags::RELEASE, Flags::SEQUENTIAL])?;
                need(address(of(a)) && atomic(of(b)), "an address and a scalar")?;
                none()
            }
            Op::AtomicSwap
            | Op::AtomicAnd
            | Op::AtomicNand
            | Op::AtomicOr
            | Op::AtomicXor
            | Op::AtomicAdd
            | Op::AtomicSub => {
                self.order(inst, ANY_ORDER)?;
                need(address(of(a)) && atomic(ty) && of(b) == ty, "an address and a scalar, and as result the same")
            }
            Op::AtomicMin | Op::AtomicMax => {
                self.order(inst, ANY_ORDER)?;
                need(
                    address(of(a)) && int_scalar(ty) && of(b) == ty,
                    "an address and an integer, and as result the same",
                )
            }
            Op::AtomicCompareSwap => {
                self.order(inst, ANY_ORDER)?;
                require(flags.only(Flags::FAILED_ORDER) != Flags::NONE, Fault::Flags)?;
                need(
                    address(of(a)) && atomic(of(b)) && of(c) == of(b) && tuple_of(of(b), Scalar::Bool),
                    "an address and two scalars, and as result a tuple with a bool",
                )
            }
            Op::Fence => {
                self.order(inst, &[Flags::ACQUIRE, Flags::RELEASE, Flags::ACQUIRE_RELEASE, Flags::SEQUENTIAL])?;
                none()
            }
            Op::Live | Op::Dead => none(),

            Op::Check => {
                need(of(a) == Type::BOOL, "a bool")?;
                none()
            }
            Op::CheckIndex => {
                need(of(a) == Type::I64 && of(b) == Type::I64, "two i64")?;
                none()
            }
            Op::CheckAligned => {
                need(address(of(a)) && of(b) == Type::I64, "an address and an i64")?;
                none()
            }
            Op::CheckAdd | Op::CheckSub | Op::CheckMul => {
                need(int_scalar(ty) && of(a) == ty && of(b) == ty, "integers of one type")
            }
            Op::CheckShl | Op::CheckShr => {
                need(int_scalar(ty) && of(a) == ty && int_scalar(of(b)), "an integer, and by how much to shift")
            }

            Op::Call | Op::TailCall => self.call(ty, inst.op, List(b), Signature(c)),
            Op::CallAddress | Op::TailCallAddress => {
                need(address(of(a)), "an address")?;
                self.call(ty, inst.op, List(b), Signature(c))
            }
            Op::Assembly | Op::Machine => Ok(()),
            Op::Catch => {
                need([a, b, c].into_iter().all(|word| address(of(word))) && ty == Type::BOOL, "addresses, and a bool")
            }

            Op::Assume => {
                need(of(a) == Type::BOOL, "a bool")?;
                none()
            }
            Op::Opaque => need(whole(ty) && of(a) == ty, "values of one type"),
            Op::Breakpoint | Op::Pause => none(),

            Op::Splat => need(
                ty.lanes().is_some() && ty.lane().is_some() && ty.lane() == of(a).as_scalar(),
                "lanes from a scalar",
            ),
            Op::Lane => need(
                of(a).lanes().is_some_and(|lanes| b < lanes) && of(a).lane() == ty.as_scalar(),
                "a lane that the vector has",
            ),
            Op::LaneAt => need(
                of(a).lanes().is_some() && of(a).lane() == ty.as_scalar() && int_scalar(of(b)),
                "a vector and the number of a lane",
            ),
            Op::SetLane => need(
                ty.lanes().is_some_and(|lanes| c < lanes) && of(a) == ty && ty.lane() == of(b).as_scalar(),
                "a lane that the vector has",
            ),
            Op::SetLaneAt => need(
                ty.lanes().is_some() && of(a) == ty && ty.lane() == of(b).as_scalar() && int_scalar(of(c)),
                "a vector, a scalar and the number of a lane",
            ),
            Op::Shuffle => {
                let numbers = body.numbers(List(c));
                let known = of(a).lanes().unwrap_or(0) * 2;
                need(
                    of(b) == of(a)
                        && ty.lane() == of(a).lane()
                        && ty.lanes() == Some(numbers.len() as u32)
                        && numbers.iter().all(|number| *number < known),
                    "two vectors of one type, and lanes that they have",
                )
            }
            Op::LaneBits => need(
                int(of(a)) && of(a).lanes().is_some_and(|lanes| has_bits(ty, lanes)),
                "a vector, and as result an integer with a bit for each lane",
            ),
            Op::LanesOfBits => need(
                int(ty) && ty.lanes().is_some_and(|lanes| has_bits(of(a), lanes)),
                "an integer with a bit for each lane of the result",
            ),
            Op::ReduceAdd
            | Op::ReduceMul
            | Op::ReduceAnd
            | Op::ReduceOr
            | Op::ReduceXor
            | Op::ReduceMin
            | Op::ReduceMax => need(
                int(of(a)) && of(a).lanes().is_some() && of(a).lane() == ty.as_scalar(),
                "a vector of integers, and as result one of them",
            ),
            Op::ReduceFloatMin | Op::ReduceFloatMax => need(
                float(of(a)) && of(a).lanes().is_some() && of(a).lane() == ty.as_scalar(),
                "a vector of floats, and as result one of them",
            ),
            Op::ReduceFloatAdd | Op::ReduceFloatMul => need(
                float(ty) && of(a) == ty && of(b).lanes().is_some() && of(b).lane() == ty.as_scalar(),
                "a float and a vector of the same",
            ),
            Op::LoadLanes => need(
                address(of(a)) && mask(of(b), ty) && of(c) == ty,
                "an address, a mask and a vector, and as result another one",
            ),
            Op::StoreLanes => {
                need(address(of(a)) && mask(of(c), of(b)), "an address, a vector and a mask")?;
                none()
            }
            Op::Gather => need(
                addresses(of(a)) && as_lanes(of(a)) && mask(of(b), ty) && of(c) == ty,
                "addresses, a mask and a vector, and as result another one",
            ),
            Op::Scatter => {
                need(
                    addresses(of(a)) && of(a).lanes() == of(b).lanes() && mask(of(c), of(b)),
                    "addresses, a vector and a mask",
                )?;
                none()
            }

            Op::Jump | Op::Resume | Op::Abort | Op::Unreachable => none(),
            Op::Branch => {
                let both = Flags::LIKELY | Flags::UNLIKELY;
                require(!flags.has(both), Fault::Flags)?;
                need(of(a) == Type::BOOL, "a bool")?;
                none()
            }
            Op::Switch => {
                need(int_scalar(of(a)), "an integer")?;
                none()?;
                let possible = of(a).as_scalar().map_or(0, crate::body::mask);
                let mut numbers: Vec<_> = body.cases(Cases(b)).map(|(number, _)| number).collect();
                let count = numbers.len();
                numbers.sort_unstable();
                numbers.dedup();
                require(numbers.len() == count && numbers.last().is_none_or(|last| *last <= possible), Fault::Cases)
            }
            Op::Return => {
                let given = if a == NONE { Type::NOTHING } else { of(a) };
                need(given == self.signature.result.0, "what the signature says")?;
                none()
            }

            Op::Known => need(whole(ty), "a value that is no tuple"),
            Op::SizeOf | Op::AlignOf | Op::OffsetOf => need(ty == Type::I64, "an i64"),
            Op::NeedsDrop => need(ty == Type::BOOL, "a bool"),
            Op::Build => need(matches!(ty.kind(), Kind::Generic(_)), "a type from the body's list"),
            Op::Field => need(matches!(of(a).kind(), Kind::Generic(_)) && whole(ty), "a type from the body's list"),
            Op::SetField => need(
                matches!(ty.kind(), Kind::Generic(_)) && of(a) == ty && whole(of(b)),
                "a type from the body's list",
            ),
            Op::Discriminant => need(matches!(of(a).kind(), Kind::Generic(_)) && int_scalar(ty), "an integer"),
            Op::SetVariant => {
                need(address(of(a)), "an address")?;
                none()
            }
            Op::FieldAddress => need(address(of(a)) && address(ty), "an address"),
            Op::ElementAddress => need(address(of(a)) && of(c) == Type::I64 && address(ty), "an address and an i64"),
            Op::Drop => {
                need(address(of(a)), "an address")?;
                none()
            }
        }
    }

    fn call(&self, ty: Type, op: Op, args: List, signature: Signature) -> Result {
        let signature = self.body.signature(signature);
        let args = self.body.list(args).map(|value| self.ty(value));
        require(
            args.eq(signature.params.iter().map(|(ty, _)| *ty)),
            Fault::WrongType("the arguments of the signature"),
        )?;
        let result = signature.result.0;
        if op.row().effect == Effect::Ends {
            require(result == self.signature.result.0, Fault::WrongType("the result of the function itself"))?;
            require(ty.is_nothing(), Fault::WrongType("no result"))
        } else {
            require(ty == result, Fault::WrongType("the result of the signature"))
        }
    }

    /// Whether an atomic operation has an order that exists for it, and no flags that are for others.
    fn order(&self, inst: &Inst, allowed: &[Flags]) -> Result {
        let has = |flag| inst.flags.has(flag);
        let exchange = inst.op == Op::AtomicCompareSwap;
        require(
            allowed.contains(&inst.flags.only(Flags::ORDER))
                && (exchange || !has(Flags::WEAK) && inst.flags.only(Flags::FAILED_ORDER) == Flags::NONE)
                && (inst.op == Op::Fence || !has(Flags::ONE_THREAD))
                && (matches!(inst.op, Op::AtomicMin | Op::AtomicMax) || !has(Flags::SIGNED)),
            Fault::Flags,
        )
    }
}

const ANY_ORDER: &[Flags] =
    &[Flags::RELAXED, Flags::ACQUIRE, Flags::RELEASE, Flags::ACQUIRE_RELEASE, Flags::SEQUENTIAL];

/// What atomic operations work on.
fn atomic(ty: Type) -> bool {
    ty.as_scalar().is_some_and(|of| of.is_int() || of == Scalar::Address)
}

fn has_bits(ty: Type, lanes: u32) -> bool {
    ty.as_scalar().is_some_and(|of| of.is_int() && of.bytes() * 8 >= u64::from(lanes))
}
