//! Inline assembly: which registers its operands get, and the code of its text.
//!
//! What a program promises about its assembly changes nothing here. The text may read and change all memory, because nothing
//! that lies in memory is in a register at the same time. It may change the flags, because the outcome of a comparison has
//! left them before. And it may put something on the stack, because nothing lies below the stack pointer.

use frc_sinew::assembly::{Assembly, Changes, Operand as Wish, Piece as Part, Register as Wanted};

use super::*;

/// [`why_not`] can say more about this.
pub(in crate::sinew) const TEXT: Skip = Skip("inline assembly");
const TOO_MANY: Skip = Skip("inline assembly that takes more registers than there are");
const UPPER: Skip = Skip("inline assembly with the second byte of a register");

/// The registers of a class, those that cost least first. `rbx` is not among them: LLVM may need it for itself, so texts
/// give it back when they use it, and expect that no operand is there. The spare ones come last.
const GENERAL: [Register; 13] = [0, 1, 2, 6, 7, 8, 9, 10, 12, 13, 14, 15, 11];
const VECTORS: [Register; 16] = [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47];

fn class(name: &str) -> Result<&'static [Register]> {
    Ok(match name {
        "reg" | "reg_byte" => &GENERAL,
        "reg_abcd" => &GENERAL[..3],
        "xmm_reg" => &VECTORS,
        "ymm_reg" | "zmm_reg" => return Err(Skip("inline assembly with vectors of more than 16 bytes")),
        _ => return Err(Skip("inline assembly with registers that nothing else here uses")),
    })
}

fn class_of(register: Register) -> Class {
    if register < 32 { Class::General } else { Class::Vector }
}

/// The register with this name. None if no value is ever there, so that it does not matter what becomes of it.
fn fixed(name: &str, is_used: bool) -> Result<Option<Register>> {
    if let Some((register, _)) = Gpr::named(name) {
        return Ok(Some(register.number()));
    }
    if let Some(whole) = ["ah", "ch", "dh", "bh"].iter().position(|upper| *upper == name) {
        return if is_used { Err(UPPER) } else { Ok(Some(whole as Register)) };
    }
    let number = |start: &str| name.strip_prefix(start).and_then(|number| number.parse::<u8>().ok());
    match (number("xmm"), number("ymm").or(number("zmm"))) {
        (Some(number @ ..16), _) => Ok(Some(32 + number)),
        (_, Some(number @ ..16)) if !is_used => Ok(Some(32 + number)),
        _ if is_used => Err(Skip("inline assembly with registers that nothing else here uses")),
        _ => Ok(None),
    }
}

/// Which registers the operands have so far.
#[derive(Clone, Copy, Default)]
struct Used {
    /// The text reads these.
    inputs: Set,
    /// It may change these before it has read everything.
    early: Set,
    late: Set,
}

impl Used {
    /// The registers in which an operand cannot be. What only goes in may be where something late comes out.
    fn never(self, wish: &Wish) -> Set {
        let Used { inputs, early, late } = self;
        match (wish.takes, wish.changes) {
            (true, Changes::Never) => inputs | early,
            (false, Changes::Late) => early | late,
            _ => inputs | early | late,
        }
    }

    fn all(self) -> Set {
        self.inputs | self.early | self.late
    }

    fn note(&mut self, wish: &Wish, register: Register) {
        self.inputs |= if wish.takes { bit(register) } else { 0 };
        match wish.changes {
            Changes::Never => {}
            Changes::Early => self.early |= bit(register),
            Changes::Late => self.late |= bit(register),
        }
    }
}

/// The register of each operand. `likes` is where the value of an operand is already, and `taken` are the registers that
/// hold something, which would have to move.
fn choose(the: &Assembly, likes: impl Fn(usize) -> Option<Register>, taken: Set) -> Result<Vec<Option<Register>>> {
    let mut all = vec![None; the.operands.len()];
    let mut used = Used::default();
    let mut rest = Vec::new();
    for (at, wish) in the.operands.iter().enumerate() {
        match &wish.register {
            Wanted::Fixed(name) => {
                all[at] = fixed(name, wish.takes || wish.gives.is_some())?;
                let Some(register) = all[at] else { continue };
                if used.never(wish) & bit(register) != 0 {
                    return Err(Skip("inline assembly whose operands are in each other's way"));
                }
                used.note(wish, register);
            }
            Wanted::Class(name) => {
                let from = class(name)?;
                rest.push((from.len(), wish.takes && wish.changes == Changes::Never, at, from));
            }
        }
    }
    // Those with the smallest choice go first, and those last that can share with another one.
    rest.sort_unstable_by_key(|&(count, shares, at, _)| (count, shares, at));
    for (_, _, at, from) in rest {
        let wish = &the.operands[at];
        let never = used.never(wish);
        let first = |set: Set| from.iter().copied().find(|register| set & bit(*register) == 0);
        let liked = likes(at).filter(|like| from.contains(like) && used.all() & bit(*like) == 0);
        // The spare registers are always free, but other operands may have to go through them.
        let taken = taken | bit(SPARE.number()) | bit(SPARE_VECTOR);
        let register = liked.or_else(|| first(used.all() | taken)).or_else(|| first(used.all()));
        let register = register.or_else(|| first(never)).ok_or(TOO_MANY)?;
        used.note(wish, register);
        all[at] = Some(register);
    }
    Ok(all)
}

/// The text with the names of the registers in it.
fn text(the: &Assembly, registers: &[Option<Register>]) -> Result<String> {
    if the.has(Assembly::ATT_SYNTAX) {
        return Err(Skip("inline assembly in AT&T's syntax"));
    }
    let mut all = String::new();
    for part in &the.text {
        let (operand, modifier) = match part {
            Part::Text(text) => {
                all.push_str(text);
                continue;
            }
            Part::Operand(operand, modifier) => (*operand as usize, *modifier),
        };
        let register = registers.get(operand).copied().flatten().ok_or(TEXT)?;
        let is_byte = matches!(&the.operands[operand].register, Wanted::Class(name) if name == "reg_byte");
        let bits = match (class_of(register), modifier) {
            (Class::General, None) if is_byte => 8,
            (Class::General, None | Some('r')) => 64,
            (Class::General, Some('e')) => 32,
            (Class::General, Some('x')) => 16,
            (Class::General, Some('l')) => 8,
            (Class::General, Some('h')) => return Err(UPPER),
            (Class::Vector, None | Some('x'..='z')) => {
                all.extend([modifier.unwrap_or('x'), 'm', 'm']);
                all.push_str(&(register - 32).to_string());
                continue;
            }
            _ => return Err(TEXT),
        };
        all.push_str(gpr(register).name(bits));
    }
    Ok(all)
}

/// Why some assembly has no code, if the reason is in its text.
pub(in crate::sinew) fn why_not(the: &Assembly) -> Option<String> {
    let text = choose(the, |_| None, 0).and_then(|registers| text(the, &registers)).ok()?;
    let wrong = isa::assemble(&mut Code::new(&[]), &text).err()?;
    Some(format!("{}: {}", TEXT.0, wrong.why))
}

impl<'l> Walk64<'_, 'l> {
    pub(super) fn assembly(&mut self, inst: &Inst) -> Result {
        let links: &'l dyn Links = self.target.links;
        let the = links.assembly(Link(inst.words[0])).ok_or(TEXT)?;
        let mut pieces = Vec::with_capacity(the.operands.len());
        for value in self.body.list(List(inst.words[1])) {
            let &[piece] = self.plan.of(value) else {
                return Err(Skip("an operand of inline assembly in two registers"));
            };
            pieces.push(piece);
        }
        let takes = the.operands.iter().filter(|wish| wish.takes).count();
        let gives = the.operands.iter().filter(|wish| wish.gives.is_some()).count();
        if inst.ty != Type::NOTHING || takes + gives != pieces.len() {
            return Err(Skip("inline assembly with other operands than it says"));
        }
        let (values, addresses) = pieces.split_at(takes);
        let mut rest = values.iter().copied();
        let inputs: Vec<_> = the.operands.iter().map(|wish| if wish.takes { rest.next() } else { None }).collect();

        let likes = |at: usize| match inputs[at].and_then(|piece| self.place(piece)) {
            Some(Place::Register(register)) => Some(register),
            _ => None,
        };
        let registers = choose(the, likes, self.taken())?;
        let text = text(the, &registers)?;

        // First goes what is in a register of the right class already, or can be made there. The others take the spare
        // registers on their way, so an operand in one of those comes last. Numbers get to vectors through the general one.
        let mut order: Vec<(u8, Register, u32)> = Vec::with_capacity(takes);
        for (register, piece) in registers.iter().zip(&inputs) {
            let (Some(register), Some(piece)) = (*register, *piece) else { continue };
            let turn = match register {
                SPARE_VECTOR => 2,
                _ if register == SPARE.number() => 3,
                _ => u8::from(self.piece(piece).class != class_of(register)),
            };
            order.push((turn, register, piece));
        }
        order.sort_by_key(|(turn, ..)| *turn);
        let mut claimed = 0;
        for (n, &(turn, register, piece)) in order.iter().enumerate() {
            let class = self.piece(piece).class;
            if turn == 0 {
                let mut later = order[n + 1..].iter().map(|(.., other)| other).chain(addresses);
                let again = later.any(|other| self.plan.takes(*other, piece));
                self.claim_with(register, piece, again)?;
            } else {
                self.claim(register)?;
                if class == class_of(register) {
                    self.bring(piece, register)?;
                } else if turn == 3 && claimed & bit(SPARE_VECTOR) != 0 {
                    return Err(TOO_MANY);
                } else {
                    self.bring(piece, X64::spare(class))?;
                    let c = self.target.code();
                    ok(match class {
                        Class::General => isa::movq_x_r64(c, xmm(register), SPARE),
                        Class::Vector => isa::movq_r64_x(c, gpr(register), xmm(SPARE_VECTOR)),
                    })?;
                }
            }
            claimed |= bit(register);
        }
        // To make an operand may take more registers. So those that are only changed are the last ones.
        for register in registers.iter().flatten().copied() {
            if claimed & bit(register) == 0 {
                self.claim(register)?;
                claimed |= bit(register);
            }
        }
        let mut places = Vec::with_capacity(gives);
        for &address in addresses {
            places.push(self.reach(address, 0)?);
        }

        isa::assemble(self.target.code(), &text).map_err(|_| TEXT)?;

        let given = the.operands.iter().zip(&registers).filter_map(|(wish, register)| Some((wish.gives?, *register)));
        for ((ty, register), place) in given.zip(places) {
            let (register, bytes) = (register.ok_or(TEXT)?, ty.bytes().ok_or(TEXT)?);
            self.target.access(place, |c, to| match (class_of(register), bytes) {
                (Class::General, 1) => isa::mov_m8_r8(c, to, gpr(register)),
                (Class::General, 2) => isa::mov_m16_r16(c, to, gpr(register)),
                (Class::General, 4) => isa::mov_m32_r32(c, to, gpr(register)),
                (Class::General, _) => isa::mov_m64_r64(c, to, gpr(register)),
                (Class::Vector, 4) => isa::movss_m32_x(c, to, xmm(register)),
                (Class::Vector, 8) => isa::movsd_m64_x(c, to, xmm(register)),
                (Class::Vector, _) => isa::movups_m128_x(c, to, xmm(register)),
            })?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type How = (bool, Changes);
    const IN: How = (true, Changes::Never);
    const OUT: How = (false, Changes::Early);
    const LATE_OUT: How = (false, Changes::Late);
    const IN_OUT: How = (true, Changes::Early);

    fn assembly(wishes: &[(&str, How)], text: Vec<Part>) -> Assembly {
        let operands = wishes.iter().map(|&(name, (takes, changes))| {
            let is_class = name.contains("reg");
            let register = if is_class { Wanted::Class(name.into()) } else { Wanted::Fixed(name.into()) };
            // Nobody wants what is left in a register with a name.
            Wish { register, takes, changes, gives: (is_class && changes != Changes::Never).then_some(Type::I64) }
        });
        Assembly { operands: operands.collect(), text, options: 0 }
    }

    fn chosen(wishes: &[(&str, How)], likes: &[Register], taken: &[Register]) -> Result<Vec<Register>> {
        let taken = taken.iter().fold(0, |all, register| all | bit(*register));
        let all = choose(&assembly(wishes, Vec::new()), |at| likes.get(at).copied(), taken)?;
        Ok(all.into_iter().map(|register| register.unwrap_or(99)).collect())
    }

    #[test]
    fn operands_get_registers() {
        // Nobody gets one that is another one's by name.
        assert_eq!(chosen(&[("reg", IN), ("ax", IN), ("cx", OUT)], &[], &[]), Ok(vec![2, 0, 1]));
        // A value stays where it is if that is possible, and else goes where nothing is.
        assert_eq!(chosen(&[("reg", IN), ("reg", IN)], &[9, 3], &[0, 1, 9]), Ok(vec![9, 2]));
        assert_eq!(chosen(&[("reg", IN), ("dx", LATE_OUT)], &[2], &[2]), Ok(vec![0, 2]));
        // If something is everywhere, it has to move. The spare registers are only for those that find no other one.
        let others: Vec<_> = (0..11).chain(12..16).chain(32..47).collect();
        assert_eq!(chosen(&[("reg", IN), ("xmm_reg", OUT)], &[], &others), Ok(vec![0, 32]));
        assert_eq!(chosen(&[("reg", IN_OUT); 13], &[], &others).unwrap()[12], 11);
        assert_eq!(chosen(&[("xmm_reg", IN_OUT); 16], &[], &others).unwrap()[15], 47);
        // `rbx` belongs to nobody.
        assert!(!chosen(&[("reg", IN_OUT); 13], &[], &[]).unwrap().contains(&3));
        assert_eq!(chosen(&[("reg", IN_OUT); 14], &[], &[]), Err(TOO_MANY));
        // The smallest class chooses first.
        assert_eq!(chosen(&[("reg", IN_OUT), ("reg", OUT), ("reg_abcd", OUT)], &[], &[]), Ok(vec![1, 2, 0]));
        assert_eq!(chosen(&[("xmm_reg", IN), ("xmm0", OUT), ("xmm_reg", OUT)], &[], &[]), Ok(vec![34, 32, 33]));
    }

    #[test]
    fn only_what_is_late_shares_a_register() {
        // All registers are used like this, and there is one more operand.
        let general = |all, last| {
            let names = ["ax", "cx", "dx", "si", "di", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];
            let mut all: Vec<_> = names.iter().map(|name| (*name, all)).collect();
            all.push(("reg", last));
            chosen(&all, &[], &[]).map(|all| all[13])
        };
        assert_eq!(general(LATE_OUT, IN), Ok(0));
        assert_eq!(general(IN, LATE_OUT), Ok(0));
        for other in [OUT, LATE_OUT, IN_OUT, (true, Changes::Late)] {
            assert_eq!(general(LATE_OUT, other), Err(TOO_MANY));
        }
        for all in [OUT, IN_OUT, IN] {
            assert_eq!(general(all, IN), Err(TOO_MANY));
        }
        assert_eq!(chosen(&[("ax", IN), ("ax", LATE_OUT)], &[], &[]), Ok(vec![0, 0]));
        assert!(chosen(&[("ax", IN), ("ax", OUT)], &[], &[]).is_err());
        assert!(chosen(&[("ax", IN), ("al", IN)], &[], &[]).is_err());
    }

    #[test]
    fn registers_without_values_do_not_matter() {
        let names = ["xmm16", "zmm31", "k1", "mm0", "st(0)", "tmm3", "ymm2", "ah"];
        let all = chosen(&names.map(|name| (name, LATE_OUT)), &[], &[]);
        assert_eq!(all, Ok(vec![99, 99, 99, 99, 99, 99, 34, 0]));
        for name in names {
            assert!(chosen(&[(name, IN)], &[], &[]).is_err(), "{name}");
        }
    }

    #[test]
    fn a_text_gets_the_names_of_registers() {
        let part = |text: &str| Part::Text(text.into());
        let wishes = [("reg", IN), ("reg_byte", OUT), ("xmm_reg", IN)];
        let whole = vec![
            part("mov "),
            Part::Operand(0, Some('e')),
            part(", 1; mov "),
            Part::Operand(1, None),
            part(", "),
            Part::Operand(0, Some('l')),
            part("; movq "),
            Part::Operand(0, None),
            part(", "),
            Part::Operand(2, None),
        ];
        let the = assembly(&wishes, whole);
        let registers = choose(&the, |_| None, 0).unwrap();
        assert_eq!(text(&the, &registers).unwrap(), "mov ecx, 1; mov al, cl; movq rcx, xmm0");
        assert_eq!(why_not(&the), None);
        let the = assembly(&wishes, vec![part("\n fld "), Part::Operand(0, None)]);
        assert_eq!(why_not(&the).unwrap(), "inline assembly: the instruction `fld`");
    }
}
