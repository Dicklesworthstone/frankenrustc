//! The types of values: only what code depends on.
//!
//! Two values have the same type if they travel in the same registers and take the same instructions. So `u32`, `i32`
//! and `char` are one type, and whether a number has a sign is up to the operation. A type is one number that describes
//! itself. There is no table of types that threads would have to share, and equal types are equal numbers everywhere.
//!
//! In the state Generic there are also types with parameters. Those are numbers in a list that the body has.

use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Scalar {
    /// One byte, 0 or 1.
    Bool = 1,
    I8,
    I16,
    I32,
    I64,
    I128,
    F16,
    F32,
    F64,
    F128,
    /// The address of something. It has 8 bytes, as both targets do.
    Address,
}

impl Scalar {
    pub const ALL: [Scalar; 11] = [
        Scalar::Bool,
        Scalar::I8,
        Scalar::I16,
        Scalar::I32,
        Scalar::I64,
        Scalar::I128,
        Scalar::F16,
        Scalar::F32,
        Scalar::F64,
        Scalar::F128,
        Scalar::Address,
    ];

    pub fn bytes(self) -> u64 {
        match self {
            Scalar::Bool | Scalar::I8 => 1,
            Scalar::I16 | Scalar::F16 => 2,
            Scalar::I32 | Scalar::F32 => 4,
            Scalar::I64 | Scalar::F64 | Scalar::Address => 8,
            Scalar::I128 | Scalar::F128 => 16,
        }
    }

    pub fn is_int(self) -> bool {
        matches!(self, Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64 | Scalar::I128)
    }

    pub fn is_float(self) -> bool {
        matches!(self, Scalar::F16 | Scalar::F32 | Scalar::F64 | Scalar::F128)
    }

    /// The integer of this size.
    pub fn int(bytes: u64) -> Option<Scalar> {
        [Scalar::I8, Scalar::I16, Scalar::I32, Scalar::I64, Scalar::I128].into_iter().find(|int| int.bytes() == bytes)
    }

    pub fn name(self) -> &'static str {
        match self {
            Scalar::Bool => "bool",
            Scalar::I8 => "i8",
            Scalar::I16 => "i16",
            Scalar::I32 => "i32",
            Scalar::I64 => "i64",
            Scalar::I128 => "i128",
            Scalar::F16 => "f16",
            Scalar::F32 => "f32",
            Scalar::F64 => "f64",
            Scalar::F128 => "f128",
            Scalar::Address => "address",
        }
    }

    fn of(code: u32) -> Option<Scalar> {
        Scalar::ALL.get((code as usize).wrapping_sub(1)).copied()
    }
}

/// The type of a value, or that there is none.
///
/// The lowest four bits say what it is: nothing, a scalar, a vector, a tuple or a type with parameters. The others hold
/// the lanes, the parts or the number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Type(u32);

const VECTOR: u32 = 12;
const TUPLE: u32 = 13;
const GENERIC: u32 = 14;

/// The most parts that a tuple has. More never travel in registers.
pub const PARTS: usize = 4;

/// What a [`Type`] says.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Nothing,
    Scalar(Scalar),
    Vector {
        of: Scalar,
        lanes: u32,
    },
    /// Several values, see [`Type::part`].
    Tuple {
        parts: u32,
    },
    /// A number in [`Body::types`](crate::Body::types).
    Generic(u32),
}

impl Type {
    pub const NOTHING: Type = Type(0);
    pub const BOOL: Type = Type::scalar(Scalar::Bool);
    pub const I8: Type = Type::scalar(Scalar::I8);
    pub const I16: Type = Type::scalar(Scalar::I16);
    pub const I32: Type = Type::scalar(Scalar::I32);
    pub const I64: Type = Type::scalar(Scalar::I64);
    pub const I128: Type = Type::scalar(Scalar::I128);
    pub const F32: Type = Type::scalar(Scalar::F32);
    pub const F64: Type = Type::scalar(Scalar::F64);
    pub const ADDRESS: Type = Type::scalar(Scalar::Address);

    pub const fn scalar(of: Scalar) -> Type {
        Type(of as u32)
    }

    /// A vector has from 1 to 65,535 lanes.
    pub fn vector(of: Scalar, lanes: u32) -> Type {
        assert!((1..1 << 16).contains(&lanes), "{lanes} lanes");
        Type(VECTOR | (of as u32) << 4 | lanes << 8)
    }

    /// Two to four scalars.
    pub fn tuple(parts: &[Scalar]) -> Type {
        assert!((2..=PARTS).contains(&parts.len()), "{} parts", parts.len());
        Type(parts.iter().enumerate().fold(TUPLE, |bits, (n, part)| bits | (*part as u32) << (4 + 4 * n)))
    }

    /// Number `n` in the body's list, which has at most 2^28 types.
    pub fn generic(n: u32) -> Type {
        assert!(n < 1 << 28, "too many types");
        Type(GENERIC | n << 4)
    }

    pub fn kind(self) -> Kind {
        let rest = self.0 >> 4;
        match self.0 & 15 {
            0 => Kind::Nothing,
            VECTOR => Kind::Vector { of: Scalar::of(rest & 15).expect("made by `Type::vector`"), lanes: rest >> 4 },
            TUPLE => Kind::Tuple { parts: (32 - rest.leading_zeros()).div_ceil(4) },
            GENERIC => Kind::Generic(rest),
            code => Kind::Scalar(Scalar::of(code).expect("made by `Type::scalar`")),
        }
    }

    /// Part `n` of a tuple.
    pub fn part(self, n: u32) -> Option<Type> {
        match self.kind() {
            Kind::Tuple { parts } if n < parts => Scalar::of(self.0 >> (4 + 4 * n) & 15).map(Type::scalar),
            _ => None,
        }
    }

    pub fn is_nothing(self) -> bool {
        self == Type::NOTHING
    }

    pub fn as_scalar(self) -> Option<Scalar> {
        match self.kind() {
            Kind::Scalar(scalar) => Some(scalar),
            _ => None,
        }
    }

    /// What a scalar consists of, or a lane of a vector.
    pub fn lane(self) -> Option<Scalar> {
        match self.kind() {
            Kind::Scalar(scalar) => Some(scalar),
            Kind::Vector { of, .. } => Some(of),
            _ => None,
        }
    }

    /// The number of lanes of a vector.
    pub fn lanes(self) -> Option<u32> {
        match self.kind() {
            Kind::Vector { lanes, .. } => Some(lanes),
            _ => None,
        }
    }

    /// The same with other lanes, or another scalar for a scalar.
    pub fn with_lane(self, of: Scalar) -> Type {
        match self.lanes() {
            Some(lanes) => Type::vector(of, lanes),
            None => Type::scalar(of),
        }
    }

    /// How many bytes a scalar or a vector has.
    pub fn bytes(self) -> Option<u64> {
        match self.kind() {
            Kind::Scalar(scalar) => Some(scalar.bytes()),
            Kind::Vector { of, lanes } => Some(of.bytes() * u64::from(lanes)),
            _ => None,
        }
    }

    /// Whether every number that comes from outside describes a type. Nothing here panics for those that do.
    pub(crate) fn is_sound(self) -> bool {
        let rest = self.0 >> 4;
        match self.0 & 15 {
            VECTOR => Scalar::of(rest & 15).is_some() && rest >> 4 != 0 && rest >> 20 == 0,
            TUPLE => {
                let parts = (32 - rest.leading_zeros()).div_ceil(4);
                (2..=PARTS as u32).contains(&parts) && (0..parts).all(|n| Scalar::of(rest >> (4 * n) & 15).is_some())
            }
            GENERIC => true,
            15 => false,
            _ => rest == 0,
        }
    }

    /// The number, which is the same in every run.
    pub fn bits(self) -> u32 {
        self.0
    }

    pub(crate) fn from_bits(bits: u32) -> Type {
        Type(bits)
    }
}

/// `t3` for a type with parameters.
impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.is_sound() {
            return write!(f, "?{:#x}", self.0);
        }
        match self.kind() {
            Kind::Nothing => f.write_str("nothing"),
            Kind::Scalar(scalar) => f.write_str(scalar.name()),
            Kind::Vector { of, lanes } => write!(f, "{}x{lanes}", of.name()),
            Kind::Tuple { parts } => {
                for n in 0..parts {
                    let part = self.part(n).and_then(Type::as_scalar).expect("a sound tuple has scalars");
                    write!(f, "{}{}", if n == 0 { "" } else { "+" }, part.name())?;
                }
                Ok(())
            }
            Kind::Generic(n) => write!(f, "t{n}"),
        }
    }
}

impl fmt::Debug for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
