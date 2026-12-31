//! Inline assembly.
//!
//! The decisions follow `compiler/rustc_codegen_ssa/src/mir/block.rs` and `compiler/rustc_codegen_ssa/src/common.rs` of
//! `rustc` at 6f5af70d5 (MIT or Apache-2.0).

use frc_export as x;
use frc_export::{AsmOperand, AsmPiece, AsmReg};

use super::function::{Base, Function, Held, Into, Spot};
use super::program::Shape;
use super::{Result, Target, missing};
use crate::assembly::{Assembly, Changes, Operand, Piece, Register};
use crate::body::{NONE, Value};
use crate::ops::{Flags, Op};
use crate::types::Type;

/// Where a value goes that the text gives back.
struct Given {
    into: Into,
    /// Where the text puts it first.
    spot: Spot,
}

impl<'f> Function<'_, 'f, '_> {
    /// Writes the operation for a piece of assembly, and says where the program goes on.
    pub fn assembly(
        &mut self,
        template: &'f [AsmPiece],
        operands: &'f [AsmOperand],
        options: u32,
        targets: &[x::Block],
    ) -> Result<Option<x::Block>> {
        let mut the = Assembly { options, ..Assembly::default() };
        if the.has(Assembly::MAY_UNWIND) {
            return Err(missing("inline assembly that may unwind"));
        }
        let to = match targets {
            [] => None,
            [to] if !the.has(Assembly::NO_RETURN) => Some(*to),
            _ => return Err(missing("inline assembly that jumps to a block of Rust")),
        };
        if to.is_some() && self.only_hides(template, operands) {
            self.b.push(Op::Fence, Flags::SEQUENTIAL | Flags::ONE_THREAD, Type::NOTHING, [0; 4]);
            for operand in operands {
                self.hide_operand(operand)?;
            }
            return Ok(to);
        }

        let mut values = Vec::new();
        let mut given: Vec<Given> = Vec::new();
        // What stands for each operand in the text.
        let mut pieces = Vec::with_capacity(operands.len());
        for operand in operands {
            let when = |late: bool| if late { Changes::Late } else { Changes::Early };
            let (reg, changes, value, place) = match operand {
                AsmOperand::In { reg, value } => (reg, Changes::Never, Some(value), None),
                AsmOperand::Out { reg, late, place } => (reg, when(*late), None, place.as_ref()),
                AsmOperand::InOut { reg, late, value, place } => (reg, when(*late), Some(value), place.as_ref()),
                AsmOperand::Const { value } => {
                    pieces.push(Piece::Text(self.number_as_text(*value)?));
                    continue;
                }
                AsmOperand::Fn { .. } | AsmOperand::Static { .. } => {
                    return Err(missing("inline assembly with the name of an item"));
                }
                AsmOperand::Label { .. } => return Err(missing("inline assembly that jumps to a block of Rust")),
            };
            if let Some(value) = value {
                let (Held::One(value), _) = self.operand(value)? else {
                    return Err(missing("an operand of inline assembly that is no single value"));
                };
                values.push(value);
            }
            let mut gives = None;
            if let Some(place) = place {
                let into = self.destination(place)?;
                let ty = self.wanted_ty(into);
                let Shape::One(part) = self.p.shape(ty)? else {
                    return Err(missing("an operand of inline assembly that is no single value"));
                };
                gives = Some(part.ty);
                let spot = match into {
                    Into::Memory(spot @ Spot { base: Base::Slot(_), .. }) => spot,
                    _ => self.room(ty)?,
                };
                given.push(Given { into, spot });
            }
            let register = match reg {
                AsmReg::Fixed { name } => Register::Fixed(self.p.str(*name).to_owned()),
                AsmReg::Class { name } => Register::Class(self.p.str(*name).to_owned()),
            };
            pieces.push(Piece::Operand(the.operands.len() as u32, None));
            the.operands.push(Operand { register, takes: value.is_some(), changes, gives });
        }
        the.text = self.text_of(template, &pieces)?;

        for one in &given {
            values.push(self.address(one.spot));
        }
        self.write_assembly(the, &values);
        for Given { into, spot } in given {
            if into != Into::Memory(spot) {
                let held = self.load(spot)?;
                self.put(into, held, spot.ty)?;
            }
        }
        if to.is_none() {
            self.unreachable();
        }
        Ok(to)
    }

    /// `values` are those that the operands take, and then the addresses for those that they give back.
    pub fn write_assembly(&mut self, the: Assembly, values: &[Value]) {
        let link = self.b.link(Target::Assembly(self.assembly.len() as u32).number());
        self.assembly.push(the);
        let list = self.b.list(values);
        self.b.push(Op::Assembly, Flags::NEVER, Type::NOTHING, [link.0, list.0, 0, NONE]);
    }

    /// The template with what stands for each operand.
    fn text_of(&self, template: &[AsmPiece], operands: &[Piece]) -> Result<Vec<Piece>> {
        let mut text: Vec<Piece> = Vec::new();
        for piece in template {
            let next = match piece {
                AsmPiece::Text { text } => Piece::Text(self.p.str(*text).to_owned()),
                AsmPiece::Operand { index, modifier } => match operands.get(*index as usize) {
                    Some(Piece::Operand(number, _)) => Piece::Operand(*number, modifier.and_then(char::from_u32)),
                    Some(number) => number.clone(),
                    None => return Err(missing("inline assembly that names an operand it does not have")),
                },
            };
            match (text.last_mut(), next) {
                (Some(Piece::Text(before)), Piece::Text(next)) => before.push_str(&next),
                (_, next) => text.push(next),
            }
        }
        Ok(text)
    }

    /// A constant as part of the text.
    fn number_as_text(&self, value: x::ConstSlot) -> Result<String> {
        let constant = self.s.constant(value);
        let ty = constant.ty.ok_or(missing("a constant without a type"))?;
        let (x::ConstValue::Bits { bits, .. }, Shape::One(part)) = (&constant.value, self.p.shape(ty)?) else {
            return Err(missing("inline assembly with a constant that is no number"));
        };
        let above = 128 - 8 * part.ty.bytes().unwrap_or(16) as u32;
        Ok(if part.signed { ((*bits as i128) << above >> above).to_string() } else { bits.to_string() })
    }

    /// Whether assembly has no instructions, and gives back nothing that it did not get. The compiler may not move accesses
    /// to memory across it, and knows nothing about what comes out of it.
    fn only_hides(&self, template: &[AsmPiece], operands: &[AsmOperand]) -> bool {
        let text: String = template
            .iter()
            .map(|piece| match piece {
                AsmPiece::Text { text } => self.p.str(*text),
                AsmPiece::Operand { .. } => "{}",
            })
            .collect();
        is_comment(&text)
            && operands.iter().all(|operand| match operand {
                AsmOperand::Out { place, .. } => place.is_none(),
                AsmOperand::Label { .. } => false,
                _ => true,
            })
    }

    fn hide_operand(&mut self, operand: &'f AsmOperand) -> Result {
        let (value, place) = match operand {
            AsmOperand::In { value, .. } => (value, None),
            AsmOperand::InOut { value, place, .. } => (value, place.as_ref()),
            _ => return Ok(()),
        };
        let (held, ty) = self.operand(value)?;
        let held = self.hide(held)?;
        if let Some(place) = place {
            let into = self.destination(place)?;
            self.put(into, held, ty)?;
        }
        Ok(())
    }

    /// The same value, of which nothing is known.
    pub fn hide(&mut self, held: Held) -> Result<Held> {
        let mut hide = |value: Value| {
            let ty = self.b.body().inst(value).ty;
            self.b.one(Op::Opaque, Flags::NONE, ty, value)
        };
        Ok(match held {
            Held::Nothing => Held::Nothing,
            Held::One(value) => Held::One(hide(value)),
            Held::Two(a, b) => Held::Two(hide(a), hide(b)),
            Held::At(spot) => {
                let address = self.address(spot);
                self.b.one(Op::Opaque, Flags::NONE, Type::ADDRESS, address);
                held
            }
        })
    }
}

/// Whether assembly has no instructions, only space and comments such as `/* {} */`.
fn is_comment(mut text: &str) -> bool {
    loop {
        text = text.trim_start();
        let Some(comment) = text.strip_prefix("/*") else { return text.is_empty() };
        let Some((_, rest)) = comment.split_once("*/") else { return false };
        text = rest;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comments_are_no_instructions() {
        for text in ["", " \n", "/* operand */", "/*{}{}*/", "/* a */ /* b\n */\n"] {
            assert!(is_comment(text), "{text}");
        }
        for text in ["nop", "/* a */ nop", "/* a", "/ * a */", "/* a */ {}"] {
            assert!(!is_comment(text), "{text}");
        }
    }
}
