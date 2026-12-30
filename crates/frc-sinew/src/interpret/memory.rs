//! The memory of the interpreter: objects, which of their bytes have a value, and which object an address belongs to.
//!
//! An address is a number and the object that may be reached with it. Only with both can memory be read or changed. In
//! memory, the number lies in eight bytes, and beside them stands which object it belongs to. Bytes of an address that
//! are copied one by one still know that, and make an address again if they come together in their order.
//!
//! What is allowed follows these files of `rustc` at 6f5af70d5 (MIT or Apache-2.0):
//! - `rustc_middle/src/mir/interpret/allocation.rs`
//! - `rustc_middle/src/mir/interpret/allocation/provenance_map.rs`
//! - `rustc_const_eval/src/const_eval/machine.rs`
//! - `rustc_const_eval/src/interpret/intrinsics.rs`
//! - `rustc_const_eval/src/interpret/memory.rs`
//!
//! One rule of `rustc` is missing: it also remembers whether an address comes from a shared reference, and refuses to
//! write with it. An instruction of Sinew does not say that any more.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;
use std::ops::Range;
use std::rc::Rc;

/// An object, by its number. Numbers are given out in a row, and never a second time.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Object(pub u32);

/// Where something is, and what may be reached from there. Without an object it is only a number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Address {
    pub number: u64,
    pub object: Option<Object>,
}

impl Address {
    pub const NULL: Address = Address { number: 0, object: None };
}

/// What one read gives: a number, or an address.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Datum {
    pub bits: u128,
    pub object: Option<Object>,
}

impl Datum {
    pub fn number(bits: u128) -> Datum {
        Datum { bits, object: None }
    }

    pub fn address(self) -> Address {
        Address { number: self.bits as u64, object: self.object }
    }
}

impl From<Address> for Datum {
    fn from(address: Address) -> Datum {
        Datum { bits: address.number.into(), object: address.object }
    }
}

/// A number, address or lane while it is in no memory. Nobody looks at it when it is only copied, so it keeps all that was
/// known about its bytes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Piece {
    /// All bytes have a value. They belong to no address, or make up one.
    Whole(Datum),
    /// Any others. Those that the type does not have are without a value.
    Bytes(Rc<[Byte; LARGEST]>),
}

/// How many bytes the largest number has.
const LARGEST: usize = 16;

/// One byte of a [`Piece`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Byte {
    value: Option<u8>,
    of: Option<Part>,
}

impl From<Datum> for Piece {
    fn from(datum: Datum) -> Piece {
        Piece::Whole(datum)
    }
}

impl From<Address> for Piece {
    fn from(address: Address) -> Piece {
        Piece::Whole(address.into())
    }
}

impl Piece {
    pub fn number(bits: u128) -> Piece {
        Piece::Whole(Datum::number(bits))
    }

    /// No byte has a value.
    pub fn nothing() -> Piece {
        Piece::Bytes(Rc::new([Byte::default(); LARGEST]))
    }

    /// The bytes, of which there are `size`.
    pub fn bytes(&self, size: u64) -> [Byte; LARGEST] {
        let datum = match self {
            Piece::Bytes(bytes) => return **bytes,
            Piece::Whole(datum) => datum,
        };
        let mut bytes = [Byte::default(); LARGEST];
        for (n, value) in datum.bits.to_le_bytes().into_iter().enumerate().take(size as usize) {
            let part = |object| Part { index: n as u8, number: datum.bits as u64, object };
            bytes[n] = Byte { value: Some(value), of: datum.object.map(part) };
        }
        bytes
    }

    /// What `size` bytes make up.
    pub fn of(bytes: [Byte; LARGEST], size: u64) -> Piece {
        let used = &bytes[..size as usize];
        if used.iter().any(|byte| byte.value.is_none()) {
            return Piece::Bytes(Rc::new(bytes));
        }
        let bits = used.iter().rev().fold(0, |bits, byte| bits << 8 | u128::from(byte.value.unwrap_or(0)));
        let Some(first) = used.iter().find_map(|byte| byte.of) else { return Piece::number(bits) };
        let together = (0..ADDRESS).map(|n| Some(Part { index: n as u8, ..first }));
        if used.iter().map(|byte| byte.of).eq(together) {
            return Piece::Whole(Datum { bits, object: Some(first.object) });
        }
        Piece::Bytes(Rc::new(bytes))
    }

    /// The number that `size` bytes are, and the object if it is an address. Nothing if one of them has no value.
    pub fn datum(&self, size: u64) -> Option<Datum> {
        match self {
            Piece::Whole(datum) => Some(*datum),
            Piece::Bytes(bytes) => bytes[..size as usize]
                .iter()
                .rev()
                .try_fold(0, |bits, byte| Some(bits << 8 | u128::from(byte.value?)))
                .map(Datum::number),
        }
    }

    /// The same bytes in pieces of another size.
    pub fn regroup(pieces: &[Piece], from: u64, to: u64) -> Vec<Piece> {
        let bytes: Vec<Byte> =
            pieces.iter().flat_map(|piece| piece.bytes(from).into_iter().take(from as usize)).collect();
        let piece = |some: &[Byte]| {
            let mut all = [Byte::default(); LARGEST];
            all[..some.len()].copy_from_slice(some);
            Piece::of(all, to)
        };
        bytes.chunks(to as usize).map(piece).collect()
    }
}

/// Whether a program can see the numbers of its addresses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Numbers {
    /// As while a constant is computed. The numbers do not exist yet, so nothing may depend on them.
    Hidden,
    /// As in a running program.
    Visible,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Frame,
    Heap,
    Static,
    /// Only has an address. The number is one of whoever made it.
    Function(u32),
}

/// Why the program may not do what it tried. Everything but the last two is undefined behaviour.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Error {
    /// An address that belongs to no object.
    NoObject { number: u64 },
    /// The object is gone.
    Freed(Object),
    /// Not all bytes from `offset` on are in the object. If `bytes` is less than zero, it is about those before it.
    Outside { object: Object, size: u64, offset: i64, bytes: i64 },
    /// The object or the address only has a smaller alignment.
    Misaligned { has: u64, needs: u64 },
    /// Bytes without a value, by their offsets.
    NoValue { object: Object, bytes: Range<u64> },
    /// Bytes at this offset belong to addresses, but do not make up one.
    PartsOfAddresses { object: Object, offset: u64 },
    /// A write to something that never changes.
    ReadOnly(Object),
    /// A function has no bytes.
    NotMemory(Object),
    /// Source and destination of a copy overlap, although it was said that they do not.
    Overlap,
    /// The distance of two addresses that do not belong to the same object, or not with all that is between them.
    Unrelated,
    /// Something was freed that is no such object, or has another size or alignment, or an address inside of it.
    WrongFree(Object),
    /// The result depends on the number of an address, which is hidden.
    HiddenNumber,
    /// The program needs more memory than it gets.
    TooMuch,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::NoObject { number: 0 } => f.write_str("access through a null pointer"),
            Error::NoObject { number } => write!(f, "access through {number:#x}, which belongs to no object"),
            Error::Freed(object) => write!(f, "access to object {}, which is gone", object.0),
            Error::Outside { object, size, offset, bytes } => {
                write!(f, "{bytes} bytes from {offset} on are not all inside of object {}, which has {size}", object.0)
            }
            Error::Misaligned { has, needs } => write!(f, "an address with alignment {has}, where {needs} is needed"),
            Error::NoValue { object, bytes } => {
                write!(f, "bytes {} to {} of object {} have no value", bytes.start, bytes.end, object.0)
            }
            Error::PartsOfAddresses { object, offset } => {
                write!(f, "the bytes from {offset} on in object {} are parts of different addresses", object.0)
            }
            Error::ReadOnly(object) => write!(f, "write to object {}, which never changes", object.0),
            Error::NotMemory(object) => write!(f, "access to object {}, which is a function", object.0),
            Error::Overlap => f.write_str("source and destination of a copy overlap"),
            Error::Unrelated => f.write_str("distance between addresses that do not belong to one object"),
            Error::WrongFree(object) => write!(f, "object {} is freed as something that it is not", object.0),
            Error::HiddenNumber => f.write_str("the number of an address is not known while compiling"),
            Error::TooMuch => f.write_str("the program needs too much memory"),
        }
    }
}

impl std::error::Error for Error {}

pub type Result<T = ()> = std::result::Result<T, Error>;

/// How many bytes an address has.
const ADDRESS: u64 = 8;

/// Unused numbers behind every object, so that the address right behind one is not the beginning of the next.
const GAP: u64 = 16;

struct Data {
    base: u64,
    size: u64,
    align: u64,
    kind: Kind,
    live: bool,
    read_only: bool,
    /// Whether a number may become an address of this object.
    exposed: bool,
    bytes: Vec<u8>,
    valued: Bits,
    origins: Origins,
}

pub struct Memory {
    numbers: Numbers,
    /// In the order of their addresses, since those only go up.
    objects: Vec<Data>,
    next: u64,
    /// How many bytes the program may still have at the same time.
    left: u64,
}

impl Memory {
    pub fn new(numbers: Numbers, limit: u64) -> Memory {
        Memory { numbers, objects: Vec::new(), next: 0x1_0000, left: limit }
    }

    fn data(&self, object: Object) -> &Data {
        &self.objects[object.0 as usize]
    }

    /// A new object, whose bytes have no value.
    pub fn allocate(&mut self, size: u64, align: u64, kind: Kind) -> Result<Address> {
        assert!(align.is_power_of_two(), "{align} is no alignment");
        if size > self.left {
            return Err(Error::TooMuch);
        }
        let end = |base: u64| base.checked_add(size)?.checked_add(GAP);
        let place = self.next.checked_next_multiple_of(align).and_then(|base| Some((base, end(base)?)));
        let (base, next) = place.ok_or(Error::TooMuch)?;
        self.left -= size;
        self.next = next;
        self.objects.push(Data {
            base,
            size,
            align,
            kind,
            live: true,
            read_only: false,
            exposed: false,
            bytes: vec![0; size as usize],
            valued: Bits::new(size),
            origins: Origins::default(),
        });
        Ok(Address { number: base, object: Some(Object(self.objects.len() as u32 - 1)) })
    }

    /// The address of a function.
    pub fn function(&mut self, number: u32, align: u64) -> Result<Address> {
        self.allocate(0, align, Kind::Function(number))
    }

    /// Which function begins at an address.
    pub fn function_at(&self, at: Address) -> Option<u32> {
        let data = self.data(at.object?);
        match data.kind {
            Kind::Function(number) if at.number == data.base => Some(number),
            _ => None,
        }
    }

    /// Ends an object. For memory from the heap, the size and alignment that the program states have to be right.
    pub fn free(&mut self, at: Address, kind: Kind, layout: Option<(u64, u64)>) -> Result {
        let object = at.object.ok_or(Error::NoObject { number: at.number })?;
        let data = &mut self.objects[object.0 as usize];
        if !data.live {
            return Err(Error::Freed(object));
        }
        let right = layout.is_none_or(|layout| layout == (data.size, data.align));
        if at.number != data.base || kind != data.kind || matches!(kind, Kind::Function(_) | Kind::Static) || !right {
            return Err(Error::WrongFree(object));
        }
        (data.live, data.bytes, data.valued, data.origins) = (false, Vec::new(), Bits::new(0), Origins::default());
        self.left += data.size;
        Ok(())
    }

    /// Where an object begins.
    pub fn begin(&self, object: Object) -> Address {
        Address { number: self.data(object).base, object: Some(object) }
    }

    /// How many bytes an object has.
    pub fn size(&self, object: Object) -> u64 {
        self.data(object).size
    }

    /// Takes the room of an object away, and all that is in it. Its address stays the same, and [`Memory::wake`] gives it
    /// room again.
    pub fn sleep(&mut self, object: Object) {
        let data = &mut self.objects[object.0 as usize];
        if data.live {
            (data.live, data.bytes, data.valued, data.origins) = (false, Vec::new(), Bits::new(0), Origins::default());
            self.left += data.size;
        }
    }

    /// Gives an object room. No byte has a value, whether there was room before or not.
    pub fn wake(&mut self, object: Object) -> Result {
        self.sleep(object);
        let data = &mut self.objects[object.0 as usize];
        if data.size > self.left {
            return Err(Error::TooMuch);
        }
        self.left -= data.size;
        (data.live, data.bytes, data.valued) = (true, vec![0; data.size as usize], Bits::new(data.size));
        Ok(())
    }

    /// From now on the object never changes.
    pub fn seal(&mut self, object: Object) {
        self.objects[object.0 as usize].read_only = true;
    }

    /// Whether the bytes from an address on, or for a number below zero those before it, are in its object. Gives that
    /// and the offset. For no bytes at all, every address is right.
    fn inside(&self, at: Address, bytes: i64) -> Result<Option<(Object, u64)>> {
        if bytes == 0 {
            return Ok(None);
        }
        let object = at.object.ok_or(Error::NoObject { number: at.number })?;
        let data = self.data(object);
        if !data.live {
            return Err(Error::Freed(object));
        }
        let offset = at.number.wrapping_sub(data.base);
        let other = offset.checked_add_signed(bytes);
        if other.is_some_and(|other| offset.max(other) <= data.size) {
            Ok(Some((object, offset)))
        } else {
            Err(Error::Outside { object, size: data.size, offset: offset as i64, bytes })
        }
    }

    /// The object and the range of an access, or nothing if it has no bytes.
    fn access(&self, at: Address, size: u64) -> Result<Option<(Object, Range<u64>)>> {
        if let Some(object) = at.object
            && size != 0
            && matches!(self.data(object).kind, Kind::Function(_))
        {
            return Err(Error::NotMemory(object));
        }
        // No object is that large, so what does not fit is outside as well.
        let found = self.inside(at, i64::try_from(size).unwrap_or(i64::MAX))?;
        Ok(found.map(|(object, offset)| (object, offset..offset + size)))
    }

    /// Whether an address is a multiple of an alignment, for all numbers that it could have.
    pub fn aligned(&self, at: Address, needs: u64) -> Result {
        let mut number = at.number;
        if let (Numbers::Hidden, Some(object)) = (self.numbers, at.object) {
            let data = self.data(object);
            if data.align < needs {
                return Err(Error::Misaligned { has: data.align, needs });
            }
            number = number.wrapping_sub(data.base);
        }
        if number.is_multiple_of(needs) {
            Ok(())
        } else {
            Err(Error::Misaligned { has: 1 << number.trailing_zeros(), needs })
        }
    }

    /// Bytes that all have a value.
    fn valued(&self, object: Object, range: Range<u64>) -> Result<&[u8]> {
        let data = self.data(object);
        let start = data.valued.find(range.clone(), false);
        if start < range.end {
            let end = data.valued.find(start..range.end, true);
            return Err(Error::NoValue { object, bytes: start..end });
        }
        Ok(&data.bytes[range.start as usize..range.end as usize])
    }

    /// The same as numbers, for which it does not matter whether they were addresses if those can be seen.
    fn numbers(&self, object: Object, range: Range<u64>) -> Result<&[u8]> {
        let bytes = self.valued(object, range.clone())?;
        match self.numbers {
            Numbers::Hidden if !self.data(object).origins.is_empty(&range) => Err(Error::HiddenNumber),
            _ => Ok(bytes),
        }
    }

    /// Reads a number of up to 16 bytes.
    pub fn read(&self, at: Address, size: u64) -> Result<Datum> {
        let (object, range) = self.access(at, size)?.expect("a number has bytes");
        Ok(Datum::number(assemble(self.numbers(object, range)?)))
    }

    /// Reads an address, with its object if the bytes there make up one.
    pub fn read_address(&self, at: Address) -> Result<Address> {
        let (object, range) = self.access(at, ADDRESS)?.expect("an address has bytes");
        let number = assemble(self.valued(object, range.clone())?) as u64;
        match (self.data(object).origins.read(range.start), self.numbers) {
            (Ok(origin), _) => Ok(Address { number, object: origin }),
            (Err(Mixed), Numbers::Visible) => Ok(Address { number, object: None }),
            (Err(Mixed), Numbers::Hidden) => Err(Error::PartsOfAddresses { object, offset: range.start }),
        }
    }

    /// Reads up to 16 bytes with all that is known about them, whether they have a value or not.
    pub fn read_piece(&self, at: Address, size: u64) -> Result<Piece> {
        let (object, range) = self.access(at, size)?.expect("a piece has bytes");
        let data = self.data(object);
        let values = &data.bytes[range.start as usize..range.end as usize];
        if data.valued.find(range.clone(), false) == range.end && data.origins.is_empty(&range) {
            return Ok(Piece::number(assemble(values)));
        }
        let mut bytes = [Byte::default(); LARGEST];
        for ((byte, value), at) in bytes.iter_mut().zip(values).zip(range.clone()) {
            byte.value = (data.valued.find(at..at + 1, true) == at).then_some(*value);
        }
        for (at, part) in data.origins.parts(&range, &data.bytes) {
            bytes[(at - range.start) as usize].of = Some(part);
        }
        Ok(Piece::of(bytes, size))
    }

    /// An object that may change, and the range of an access to it.
    fn change(&mut self, at: Address, size: u64) -> Result<Option<(&mut Data, Range<u64>)>> {
        let Some((object, range)) = self.access(at, size)? else { return Ok(None) };
        if self.data(object).read_only {
            return Err(Error::ReadOnly(object));
        }
        Ok(Some((&mut self.objects[object.0 as usize], range)))
    }

    /// Writes the lowest bytes of a number, or an address.
    pub fn write(&mut self, at: Address, size: u64, datum: Datum) -> Result {
        assert!(size <= 16 && (datum.object.is_none() || size == ADDRESS), "an address has {ADDRESS} bytes");
        if let Some((data, range)) = self.change(at, size)? {
            data.overwrite(range.clone()).copy_from_slice(&datum.bits.to_le_bytes()[..size as usize]);
            if let Some(object) = datum.object {
                data.origins.whole.insert(range.start, object);
            }
        }
        Ok(())
    }

    /// Writes the lowest bytes with all that is known about them.
    pub fn write_piece(&mut self, at: Address, size: u64, piece: &Piece) -> Result {
        let bytes = match piece {
            Piece::Whole(datum) => return self.write(at, size, *datum),
            Piece::Bytes(bytes) => &bytes[..size as usize],
        };
        if let Some((data, range)) = self.change(at, size)? {
            for (to, byte) in data.overwrite(range.clone()).iter_mut().zip(bytes) {
                *to = byte.value.unwrap_or(0);
            }
            for (at, byte) in range.zip(bytes) {
                if byte.value.is_none() {
                    data.valued.set(at..at + 1, false);
                }
                data.origins.parts.extend(byte.of.map(|part| (at, part)));
            }
        }
        Ok(())
    }

    /// Writes bytes that belong to no address.
    pub fn write_bytes(&mut self, at: Address, bytes: &[u8]) -> Result {
        if let Some((data, range)) = self.change(at, bytes.len() as u64)? {
            data.overwrite(range).copy_from_slice(bytes);
        }
        Ok(())
    }

    /// Writes the same byte everywhere.
    pub fn fill(&mut self, at: Address, size: u64, byte: u8) -> Result {
        if let Some((data, range)) = self.change(at, size)? {
            data.overwrite(range).fill(byte);
        }
        Ok(())
    }

    /// Takes their values from bytes.
    pub fn forget(&mut self, at: Address, size: u64) -> Result {
        if let Some((data, range)) = self.change(at, size)? {
            data.origins.clear(range.clone(), &data.bytes);
            data.valued.set(range, false);
        }
        Ok(())
    }

    /// Copies bytes with all that is known about them, those without a value included.
    pub fn copy(&mut self, to: Address, from: Address, size: u64, apart: bool) -> Result {
        let source = self.access(from, size)?;
        let target = self.access(to, size)?;
        let (Some((source, taken)), Some((target, put))) = (source, target) else { return Ok(()) };
        if self.data(target).read_only {
            return Err(Error::ReadOnly(target));
        }
        if apart && source == target && taken.start < put.end && put.start < taken.end {
            return Err(Error::Overlap);
        }
        let data = self.data(source);
        let bytes = data.bytes[taken.start as usize..taken.end as usize].to_vec();
        let origins = data.origins.copy(&taken, &data.bytes);
        let mut without = Vec::new();
        let mut at = taken.start;
        while at < taken.end {
            let start = data.valued.find(at..taken.end, false);
            at = data.valued.find(start..taken.end, true);
            without.push(start - taken.start..at - taken.start);
        }
        let data = &mut self.objects[target.0 as usize];
        data.overwrite(put.clone()).copy_from_slice(&bytes);
        for range in without {
            data.valued.set(put.start + range.start..put.start + range.end, false);
        }
        data.origins.paste(origins, put.start);
        Ok(())
    }

    /// Compares bytes as numbers without a sign, the first ones first.
    pub fn compare_bytes(&self, one: Address, other: Address, size: u64) -> Result<Ordering> {
        let bytes = |at: Address| -> Result<&[u8]> {
            match self.access(at, size)? {
                Some((object, range)) => self.numbers(object, range),
                None => Ok(&[]),
            }
        };
        Ok(bytes(one)?.cmp(bytes(other)?))
    }

    /// The address so many bytes further. If it has to stay in bounds, all between the two is in one object.
    pub fn offset(&self, at: Address, by: i64, in_bounds: bool) -> Result<Address> {
        if in_bounds {
            self.inside(at, by)?;
        }
        Ok(Address { number: at.number.wrapping_add_signed(by), ..at })
    }

    /// How many bytes `one` is behind `other`. Both have to belong to one object, or be equal.
    pub fn distance(&self, one: Address, other: Address) -> Result<i64> {
        if self.numbers == Numbers::Hidden && one.object != other.object {
            return Err(Error::Unrelated);
        }
        let distance = one.number.wrapping_sub(other.number) as i64;
        if (distance < 0) != (one.number < other.number) || distance == i64::MIN {
            return Err(Error::Unrelated);
        }
        let inside = self.inside(other, distance).and_then(|_| self.inside(one, -distance));
        inside.map(|_| distance).map_err(|_| Error::Unrelated)
    }

    /// The number of an address.
    pub fn number(&self, at: Address) -> Result<u64> {
        match self.numbers {
            Numbers::Hidden if at.object.is_some() => Err(Error::HiddenNumber),
            _ => Ok(at.number),
        }
    }

    /// A piece whose bytes belong to no address any more. Some may still have no value.
    pub fn number_piece(&self, piece: &Piece, size: u64) -> Result<Piece> {
        let mut bytes = piece.bytes(size);
        if self.numbers == Numbers::Hidden && bytes.iter().any(|byte| byte.of.is_some()) {
            return Err(Error::HiddenNumber);
        }
        bytes.iter_mut().for_each(|byte| byte.of = None);
        Ok(Piece::of(bytes, size))
    }

    /// The same, and lets [`Memory::from_number`] find its object.
    pub fn expose(&mut self, at: Address) -> Result<u64> {
        let number = self.number(at)?;
        if let Some(object) = at.object {
            self.objects[object.0 as usize].exposed = true;
        }
        Ok(number)
    }

    /// The address with a number, in the object there if that is exposed. The number right behind an object counts too.
    pub fn from_number(&self, number: u64) -> Address {
        let behind = self.objects.partition_point(|data| data.base <= number);
        let object = behind.checked_sub(1).filter(|n| {
            let data = &self.objects[*n];
            data.exposed && number - data.base <= data.size
        });
        Address { number, object: object.map(|n| Object(n as u32)) }
    }

    /// Whether an address could be null, for some number that it could have.
    fn may_be_null(&self, at: Address) -> bool {
        match (self.numbers, at.object) {
            (Numbers::Hidden, Some(object)) => {
                let data = self.data(object);
                let offset = at.number.wrapping_sub(data.base);
                offset > data.size && offset.is_multiple_of(data.align)
            }
            _ => at.number == 0,
        }
    }

    /// Whether the number of an address can be one of these. They go on from zero if the last one is less than the first.
    /// Of a hidden number, only whether it could be null is known.
    pub fn is_one_of(&self, at: Address, (first, last): (u128, u128)) -> bool {
        let has = |number: u128| {
            let (after, before) = (first <= number, number <= last);
            if first <= last { after && before } else { after || before }
        };
        match (self.numbers, at.object) {
            (Numbers::Hidden, Some(_)) => has(0) || !self.may_be_null(at),
            _ => has(at.number.into()),
        }
    }

    /// Whether two addresses have the same number, or an error if that is not known yet.
    pub fn equal(&self, one: Address, other: Address) -> Result<bool> {
        if self.numbers == Numbers::Visible {
            return Ok(one.number == other.number);
        }
        let known = match (one.object, other.object) {
            (None, None) => Some(one.number == other.number),
            // It is the same question whether their difference is null.
            (Some(_), None) => self.differ(one, other.number),
            (None, Some(_)) => self.differ(other, one.number),
            (Some(a), Some(b)) => {
                let (x, y) = (self.data(a), self.data(b));
                let offsets = (one.number.wrapping_sub(x.base), other.number.wrapping_sub(y.base));
                let align = x.align.min(y.align);
                if offsets.0 % align != offsets.1 % align {
                    Some(false)
                } else if (x.kind, y.kind) != (Kind::Static, Kind::Static) {
                    // Others may be put together, or be there more than once.
                    None
                } else if a == b {
                    Some(offsets.0 == offsets.1)
                } else {
                    (offsets.0 < x.size && offsets.1 < y.size).then_some(false)
                }
            }
        };
        known.ok_or(Error::HiddenNumber)
    }

    fn differ(&self, at: Address, number: u64) -> Option<bool> {
        let difference = Address { number: at.number.wrapping_sub(number), ..at };
        (!self.may_be_null(difference)).then_some(false)
    }

    /// Which of two addresses has the smaller number.
    pub fn order(&self, one: Address, other: Address) -> Result<Ordering> {
        Ok(self.number(one)?.cmp(&self.number(other)?))
    }
}

/// The lowest byte comes first, on both targets.
fn assemble(bytes: &[u8]) -> u128 {
    bytes.iter().rev().fold(0, |bits, byte| bits << 8 | u128::from(*byte))
}

impl Data {
    /// Gives bytes a value that belongs to no address. The caller has to write it.
    fn overwrite(&mut self, range: Range<u64>) -> &mut [u8] {
        self.origins.clear(range.clone(), &self.bytes);
        self.valued.set(range.clone(), true);
        &mut self.bytes[range.start as usize..range.end as usize]
    }
}

/// One bit for every byte of an object.
struct Bits(Vec<u64>);

impl Bits {
    fn new(count: u64) -> Bits {
        Bits(vec![0; count.div_ceil(64) as usize])
    }

    fn set(&mut self, range: Range<u64>, to: bool) {
        let mut at = range.start;
        while at < range.end {
            let end = range.end.min((at / 64 + 1) * 64);
            let bits = u64::MAX >> (64 - (end - at)) << (at % 64);
            let word = &mut self.0[(at / 64) as usize];
            *word = if to { *word | bits } else { *word & !bits };
            at = end;
        }
    }

    /// The first bit in a range that is like this, or the end of the range.
    fn find(&self, range: Range<u64>, like: bool) -> u64 {
        let mut at = range.start;
        while at < range.end {
            let word = self.0[(at / 64) as usize];
            let rest = if like { word } else { !word } >> (at % 64);
            if rest != 0 {
                return range.end.min(at + u64::from(rest.trailing_zeros()));
            }
            at = (at / 64 + 1) * 64;
        }
        range.end
    }
}

/// Which bytes of an object belong to an address, and to the address of what.
#[derive(Default)]
struct Origins {
    /// Whole addresses, by their first byte. They overlap neither each other nor a part.
    whole: BTreeMap<u64, Object>,
    parts: BTreeMap<u64, Part>,
}

/// One byte of an address.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Part {
    index: u8,
    /// The whole address. Only parts of the same one belong together.
    number: u64,
    object: Object,
}

/// Bytes of addresses that do not make up one.
struct Mixed;

impl Origins {
    /// Whole addresses that have a byte in a range.
    fn touched(&self, range: &Range<u64>) -> impl Iterator<Item = (u64, Object)> {
        let from = range.start.saturating_sub(ADDRESS - 1);
        self.whole.range(from..range.end).map(|(at, object)| (*at, *object))
    }

    fn is_empty(&self, range: &Range<u64>) -> bool {
        self.touched(range).next().is_none() && self.parts.range(range.clone()).next().is_none()
    }

    /// All bytes in a range that belong to an address, one by one.
    fn parts(&self, range: &Range<u64>, bytes: &[u8]) -> impl Iterator<Item = (u64, Part)> {
        let whole = self.touched(range).flat_map(move |(at, object)| parts(at, object, bytes));
        let inside = range.clone();
        let single = self.parts.range(range.clone()).map(|(at, part)| (*at, *part));
        whole.filter(move |(at, _)| inside.contains(at)).chain(single)
    }

    /// The object of the address that begins here, if any of its bytes belongs to one.
    fn read(&self, at: u64) -> std::result::Result<Option<Object>, Mixed> {
        if let Some(object) = self.whole.get(&at) {
            return Ok(Some(*object));
        }
        let range = at..at + ADDRESS;
        let none = self.touched(&range).next().is_none();
        let parts = self.parts.range(range).map(|(at, part)| (*at, *part));
        match parts.clone().next() {
            None if none => Ok(None),
            Some((_, first)) if none => {
                let together = (0..ADDRESS).map(|n| (at + n, Part { index: n as u8, ..first }));
                if parts.eq(together) { Ok(Some(first.object)) } else { Err(Mixed) }
            }
            _ => Err(Mixed),
        }
    }

    /// Forgets the addresses in a range. What is left of those at its edges becomes parts, for which it needs the bytes
    /// as they still are.
    fn clear(&mut self, range: Range<u64>, bytes: &[u8]) {
        if range.is_empty() {
            return;
        }
        if !self.parts.is_empty() {
            self.parts.extract_if(range.clone(), |_, _| true).for_each(drop);
        }
        while let Some((at, object)) = { self.touched(&range).next() } {
            self.whole.remove(&at);
            for (place, part) in parts(at, object, bytes) {
                if !range.contains(&place) {
                    self.parts.insert(place, part);
                }
            }
        }
    }

    /// What stands in a range, counted from its beginning. An address at the edge becomes parts.
    fn copy(&self, range: &Range<u64>, bytes: &[u8]) -> Origins {
        let mut copy = Origins::default();
        for (at, object) in self.touched(range) {
            if at >= range.start && at + ADDRESS <= range.end {
                copy.whole.insert(at - range.start, object);
            } else {
                let inside = parts(at, object, bytes).filter(|(place, _)| range.contains(place));
                copy.parts.extend(inside.map(|(place, part)| (place - range.start, part)));
            }
        }
        copy.parts.extend(self.parts.range(range.clone()).map(|(place, part)| (place - range.start, *part)));
        copy
    }

    /// Puts a copy to where nothing is.
    fn paste(&mut self, copy: Origins, to: u64) {
        self.whole.extend(copy.whole.into_iter().map(|(at, object)| (to + at, object)));
        self.parts.extend(copy.parts.into_iter().map(|(at, part)| (to + at, part)));
    }
}

/// The bytes of the address that begins at `at`.
fn parts(at: u64, object: Object, bytes: &[u8]) -> impl Iterator<Item = (u64, Part)> {
    let number = assemble(&bytes[at as usize..(at + ADDRESS) as usize]) as u64;
    (0..ADDRESS).map(move |n| (at + n, Part { index: n as u8, number, object }))
}
