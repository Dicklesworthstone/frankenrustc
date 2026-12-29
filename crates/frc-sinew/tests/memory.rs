//! The interpreter's memory, compared with constants that the pinned `rustc` computes, and with a simple model.

mod support;

use std::cmp::Ordering;
use std::collections::HashMap;
use std::io::Write;
use std::process::{Command, Stdio};

use frc_sinew::interpret::memory::*;
use support::{Random, seeds};

fn hidden() -> Memory {
    Memory::new(Numbers::Hidden, 1 << 20)
}

fn visible() -> Memory {
    Memory::new(Numbers::Visible, 1 << 20)
}

/// `at` and so many bytes further, without a check.
fn plus(at: Address, by: i64) -> Address {
    Address { number: at.number.wrapping_add_signed(by), ..at }
}

/// An object in the frame with these bytes.
fn with(memory: &mut Memory, align: u64, bytes: &[u8]) -> Address {
    let at = memory.allocate(bytes.len() as u64, align, Kind::Frame).unwrap();
    memory.write_bytes(at, bytes).unwrap();
    at
}

// ---------------------------------------------------------------- against rustc

/// Something that a program does, once in Rust and once with [`Memory`].
struct Case {
    /// The body of an unsafe block that gives a `u8`.
    rust: &'static str,
    /// The result, or a part of what `rustc` says.
    says: std::result::Result<u128, &'static str>,
    ours: fn(&mut World) -> Result<Datum>,
    /// Whether our error is of the right kind.
    is: fn(&Error) -> bool,
}

/// The statics `A` and `C` of the Rust programs.
struct World {
    memory: Memory,
    a: Address,
    c: Address,
}

impl World {
    fn new() -> World {
        let mut memory = hidden();
        let [a, c] = [5, 6].map(|value| {
            let at = memory.allocate(1, 1, Kind::Static).unwrap();
            memory.write_bytes(at, &[value]).unwrap();
            memory.seal(at.object.unwrap());
            at
        });
        World { memory, a, c }
    }

    /// Room for an address, with one in it if there is one.
    fn holds(&mut self, address: Option<Address>) -> Address {
        let at = self.memory.allocate(8, 8, Kind::Frame).unwrap();
        if let Some(address) = address {
            self.memory.write(at, 8, address.into()).unwrap();
        }
        at
    }

    /// Copies byte `m` of what is at `from` to byte `n` of what is at `to`.
    fn put(&mut self, to: Address, n: i64, from: Address, m: i64) {
        self.memory.copy(plus(to, n), plus(from, m), 1, false).unwrap();
    }

    fn all(&mut self, to: Address, from: Address) {
        (0..8).for_each(|n| self.put(to, n, from, n));
    }

    /// `**at`
    fn follow(&self, at: Address) -> Result<Datum> {
        self.memory.read(self.memory.read_address(at)?, 1)
    }
}

const HEAD: &str = "#![allow(unused)] use std::mem::MaybeUninit; use std::ptr; type B = MaybeUninit<u8>;
static A: u8 = 5; static C: u8 = 6; type P = *const u8;
const fn put(to: *mut P, n: usize, from: *const P, m: usize) { unsafe { ptr::copy(from.cast::<B>().add(m), to.cast::<B>().add(n), 1) } }
const fn all(to: *mut P, from: *const P) { let mut n = 0; while n < 8 { put(to, n, from, n); n += 1; } }
";

fn never(_: &Error) -> bool {
    false
}

const CASES: &[Case] = &[
    Case {
        rust: "let a = [1u8, 2]; *(&raw const a).cast::<u8>().wrapping_add(2)",
        says: Err("at or beyond the end of the allocation of size 2"),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[1, 2]);
            world.memory.read(plus(a, 2), 1)
        },
        is: |error| matches!(error, Error::Outside { size: 2, offset: 2, bytes: 1, .. }),
    },
    Case {
        rust: "let a = [1u8, 2]; *(&raw const a).cast::<u8>().wrapping_sub(1)",
        says: Err("before the beginning of the allocation"),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[1, 2]);
            world.memory.read(plus(a, -1), 1)
        },
        is: |error| matches!(error, Error::Outside { size: 2, offset: -1, bytes: 1, .. }),
    },
    Case {
        rust: "let mut a = MaybeUninit::<u16>::uninit(); *a.as_mut_ptr().cast::<u8>() = 1; *a.as_ptr() as u8",
        says: Err("memory is uninitialized at [0x1..0x2]"),
        ours: |world| {
            let a = world.memory.allocate(2, 2, Kind::Frame)?;
            world.memory.write(a, 1, Datum::number(1))?;
            world.memory.read(a, 2)
        },
        is: |error| matches!(error, Error::NoValue { bytes, .. } if *bytes == (1..2)),
    },
    Case {
        rust: "let p; { let a = 1u8; p = &raw const a; } *p",
        says: Err("has been freed"),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[1]);
            world.memory.free(a, Kind::Frame, None)?;
            world.memory.read(a, 1)
        },
        is: |error| matches!(error, Error::Freed(_)),
    },
    Case {
        rust: "let a = [0u32; 2]; *(&raw const a).cast::<u8>().wrapping_add(1).cast::<u32>() as u8",
        says: Err("with alignment 1, but alignment 4 is required"),
        ours: |world| {
            let a = with(&mut world.memory, 4, &[0; 8]);
            world.memory.aligned(plus(a, 1), 4)?;
            world.memory.read(plus(a, 1), 4)
        },
        is: |error| *error == Error::Misaligned { has: 1, needs: 4 },
    },
    Case {
        // Wherever it may lie, it does not have to be aligned.
        rust: "let a = [0u8; 8]; *(&raw const a).cast::<u32>() as u8",
        says: Err("with alignment 1, but alignment 4 is required"),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[0; 8]);
            world.memory.aligned(a, 4)?;
            world.memory.read(a, 4)
        },
        is: |error| *error == Error::Misaligned { has: 1, needs: 4 },
    },
    Case {
        rust: "*ptr::without_provenance::<u8>(16)",
        says: Err("which is a dangling pointer"),
        ours: |world| world.memory.read(Address { number: 16, object: None }, 1),
        is: |error| *error == Error::NoObject { number: 16 },
    },
    Case {
        rust: "*ptr::null::<u8>()",
        says: Err("but got null pointer"),
        ours: |world| world.memory.read(Address::NULL, 1),
        is: |error| *error == Error::NoObject { number: 0 },
    },
    Case {
        rust: "let p = &raw const A; *(&raw const p).cast::<usize>() as u8",
        says: Err("unable to turn pointer into integer"),
        ours: |world| {
            let p = world.holds(Some(world.a));
            world.memory.read(p, 8)
        },
        is: |error| *error == Error::HiddenNumber,
    },
    Case {
        rust: "let p = &raw const A; *(&raw const p).cast::<u8>().add(3)",
        says: Err("unable to turn pointer into integer"),
        ours: |world| {
            let p = world.holds(Some(world.a));
            world.memory.read(plus(p, 3), 1)
        },
        is: |error| *error == Error::HiddenNumber,
    },
    Case {
        rust: "let p = &raw const A; let mut q = ptr::null(); all(&raw mut q, &raw const p); *q",
        says: Ok(5),
        ours: |world| {
            let (p, q) = (world.holds(Some(world.a)), world.holds(Some(Address::NULL)));
            world.all(q, p);
            world.follow(q)
        },
        is: never,
    },
    Case {
        rust: "let p = &raw const A; let mut q = ptr::null(); all(&raw mut q, &raw const p);
            put(&raw mut q, 0, &raw const p, 1); put(&raw mut q, 1, &raw const p, 0); *q",
        says: Err("unable to read parts of a pointer"),
        ours: |world| {
            let (p, q) = (world.holds(Some(world.a)), world.holds(Some(Address::NULL)));
            world.all(q, p);
            world.put(q, 0, p, 1);
            world.put(q, 1, p, 0);
            world.follow(q)
        },
        is: |error| matches!(error, Error::PartsOfAddresses { offset: 0, .. }),
    },
    Case {
        rust: "let p = &raw const A; let o = &raw const C; let mut q = ptr::null(); all(&raw mut q, &raw const p);
            put(&raw mut q, 3, &raw const o, 3); *q",
        says: Err("unable to read parts of a pointer"),
        ours: |world| {
            let (p, q) = (world.holds(Some(world.a)), world.holds(Some(Address::NULL)));
            let o = world.holds(Some(world.c));
            world.all(q, p);
            world.put(q, 3, o, 3);
            world.follow(q)
        },
        is: |error| matches!(error, Error::PartsOfAddresses { offset: 0, .. }),
    },
    Case {
        // Another address of the same object. Its last byte is even the same.
        rust: "let p = &raw const A; let r = p.wrapping_add(1); let mut q = ptr::null();
            all(&raw mut q, &raw const p); put(&raw mut q, 7, &raw const r, 7); *q",
        says: Err("unable to read parts of a pointer"),
        ours: |world| {
            let (p, q) = (world.holds(Some(world.a)), world.holds(Some(Address::NULL)));
            let r = world.holds(Some(plus(world.a, 1)));
            world.all(q, p);
            world.put(q, 7, r, 7);
            world.follow(q)
        },
        is: |error| matches!(error, Error::PartsOfAddresses { offset: 0, .. }),
    },
    Case {
        rust: "let p = &raw const A; let mut q = p; (&raw mut q).cast::<u8>().add(2).write(0); *q",
        says: Err("unable to read parts of a pointer"),
        ours: |world| {
            let q = world.holds(Some(world.a));
            world.memory.write(plus(q, 2), 1, Datum::number(0))?;
            world.follow(q)
        },
        is: |error| matches!(error, Error::PartsOfAddresses { offset: 0, .. }),
    },
    Case {
        rust: "let p = &raw const A; let mut q = p; (&raw mut q).cast::<u8>().add(2).write(0);
            put(&raw mut q, 2, &raw const p, 2); *q",
        says: Ok(5),
        ours: |world| {
            let (p, q) = (world.holds(Some(world.a)), world.holds(Some(world.a)));
            world.memory.write(plus(q, 2), 1, Datum::number(0))?;
            world.put(q, 2, p, 2);
            world.follow(q)
        },
        is: never,
    },
    Case {
        // Through a place where it is not aligned.
        rust: "let p = &raw const A; let mut b = [B::uninit(); 9]; let mut q: P = ptr::null();
            ptr::copy((&raw const p).cast::<B>(), (&raw mut b).cast::<B>().add(1), 8);
            ptr::copy((&raw const b).cast::<B>().add(1), (&raw mut q).cast::<B>(), 8); *q",
        says: Ok(5),
        ours: |world| {
            let (p, q) = (world.holds(Some(world.a)), world.holds(Some(Address::NULL)));
            let b = world.memory.allocate(9, 1, Kind::Frame)?;
            world.memory.copy(plus(b, 1), p, 8, false)?;
            world.memory.copy(q, plus(b, 1), 8, false)?;
            world.follow(q)
        },
        is: never,
    },
    Case {
        rust: "let mut a = [1u8, 2, 3]; let p = (&raw mut a).cast::<u8>(); ptr::copy_nonoverlapping(p, p.add(1), 2); a[2]",
        says: Err("called on overlapping ranges"),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[1, 2, 3]);
            world.memory.copy(plus(a, 1), a, 2, true)?;
            world.memory.read(plus(a, 2), 1)
        },
        is: |error| *error == Error::Overlap,
    },
    Case {
        rust: "let mut a = [1u8, 2, 3]; let p = (&raw mut a).cast::<u8>(); ptr::copy(p, p.add(1), 2); a[2]",
        says: Ok(2),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[1, 2, 3]);
            world.memory.copy(plus(a, 1), a, 2, false)?;
            world.memory.read(plus(a, 2), 1)
        },
        is: never,
    },
    Case {
        // The copy itself is fine.
        rust: "let a = B::uninit(); let mut b = B::new(1); ptr::copy(&raw const a, &raw mut b, 1); *b.as_ptr()",
        says: Err("memory is uninitialized at [0x0..0x1]"),
        ours: |world| {
            let a = world.memory.allocate(1, 1, Kind::Frame)?;
            let b = with(&mut world.memory, 1, &[1]);
            world.memory.copy(b, a, 1, false)?;
            world.memory.read(b, 1)
        },
        is: |error| matches!(error, Error::NoValue { bytes, .. } if *bytes == (0..1)),
    },
    Case {
        // No bytes may be copied from anywhere.
        rust: "ptr::copy(ptr::without_provenance::<u8>(1), ptr::without_provenance_mut::<u8>(1), 0); 1",
        says: Ok(1),
        ours: |world| {
            let nowhere = Address { number: 1, object: None };
            world.memory.copy(nowhere, nowhere, 0, true)?;
            Ok(Datum::number(1))
        },
        is: never,
    },
    Case {
        rust: "*(&raw const A as *mut u8) = 1; 1",
        says: Err("which is read-only"),
        ours: |world| {
            world.memory.write(world.a, 1, Datum::number(1))?;
            Ok(Datum::number(1))
        },
        is: |error| matches!(error, Error::ReadOnly(_)),
    },
    Case {
        rust: "ptr::copy(&raw const C, &raw const A as *mut u8, 1); 1",
        says: Err("which is read-only"),
        ours: |world| {
            world.memory.copy(world.a, world.c, 1, false)?;
            Ok(Datum::number(1))
        },
        is: |error| matches!(error, Error::ReadOnly(_)),
    },
    Case {
        rust: "const fn f() {} let p = f as fn(); **(&raw const p).cast::<P>()",
        says: Err("which contains a function"),
        ours: |world| {
            let f = world.memory.function(1, 1)?;
            world.memory.read(f, 1)
        },
        is: |error| matches!(error, Error::NotMemory(_)),
    },
    Case {
        rust: "let a = [1u8, 2]; let p = (&raw const a).cast::<u8>().add(3); 1",
        says: Err("in-bounds pointer arithmetic failed"),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[1, 2]);
            world.memory.offset(a, 3, true)?;
            Ok(Datum::number(1))
        },
        is: |error| matches!(error, Error::Outside { size: 2, offset: 0, bytes: 3, .. }),
    },
    Case {
        rust: "let a = [1u8, 2]; let p = (&raw const a).cast::<u8>().add(2); *p.sub(1)",
        says: Ok(2),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[1, 2]);
            let end = world.memory.offset(a, 2, true)?;
            world.memory.read(world.memory.offset(end, -1, true)?, 1)
        },
        is: never,
    },
    Case {
        rust: "let p = ptr::without_provenance::<u8>(16).add(1); 1",
        says: Err("which is a dangling pointer"),
        ours: |world| {
            world.memory.offset(Address { number: 16, object: None }, 1, true)?;
            Ok(Datum::number(1))
        },
        is: |error| *error == Error::NoObject { number: 16 },
    },
    Case {
        rust: "let a = [1u8, 2]; let p = (&raw const a).cast::<u8>(); p.add(2).offset_from(p) as u8",
        says: Ok(2),
        ours: |world| {
            let a = with(&mut world.memory, 1, &[1, 2]);
            Ok(Datum::number(world.memory.distance(plus(a, 2), a)? as u128))
        },
        is: never,
    },
    Case {
        rust: "(&raw const A).offset_from(&raw const C) as u8",
        says: Err("not both derived from the same allocation"),
        ours: |world| Ok(Datum::number(world.memory.distance(world.a, world.c)? as u128)),
        is: |error| *error == Error::Unrelated,
    },
    Case {
        rust: "let p = &raw const A; p.wrapping_add(4).offset_from(p) as u8",
        says: Err("is not in-bounds of an allocation"),
        ours: |world| Ok(Datum::number(world.memory.distance(plus(world.a, 4), world.a)? as u128)),
        is: |error| *error == Error::Unrelated,
    },
    Case {
        rust: "ptr::without_provenance::<u8>(17).offset_from(ptr::without_provenance::<u8>(16)) as u8",
        says: Err("not both derived from the same allocation"),
        ours: |world| {
            let [a, b] = [17, 16].map(|number| Address { number, object: None });
            Ok(Datum::number(world.memory.distance(a, b)? as u128))
        },
        is: |error| *error == Error::Unrelated,
    },
    Case {
        rust: "ptr::without_provenance::<u8>(16).offset_from(ptr::without_provenance::<u8>(16)) as u8",
        says: Ok(0),
        ours: |world| {
            let at = Address { number: 16, object: None };
            Ok(Datum::number(world.memory.distance(at, at)? as u128))
        },
        is: never,
    },
    Case {
        rust: "(&raw const A).wrapping_add(1).is_null() as u8",
        says: Ok(0),
        ours: |world| Ok(Datum::number(world.memory.equal(plus(world.a, 1), Address::NULL)?.into())),
        is: never,
    },
    Case {
        rust: "(&raw const A).wrapping_add(2).is_null() as u8",
        says: Err("null-ness of this pointer cannot be determined"),
        ours: |world| Ok(Datum::number(world.memory.equal(plus(world.a, 2), Address::NULL)?.into())),
        is: |error| *error == Error::HiddenNumber,
    },
    Case {
        // It is a multiple of four, and two more.
        rust: "let a = 1u32; (&raw const a).cast::<u8>().wrapping_add(6).is_null() as u8",
        says: Ok(0),
        ours: |world| {
            let a = with(&mut world.memory, 4, &[1, 0, 0, 0]);
            Ok(Datum::number(world.memory.equal(plus(a, 6), Address::NULL)?.into()))
        },
        is: never,
    },
    Case {
        rust: "let a = 1u32; (&raw const a).cast::<u8>().wrapping_add(8).is_null() as u8",
        says: Err("null-ness of this pointer cannot be determined"),
        ours: |world| {
            let a = with(&mut world.memory, 4, &[1, 0, 0, 0]);
            Ok(Datum::number(world.memory.equal(plus(a, 8), Address::NULL)?.into()))
        },
        is: |error| *error == Error::HiddenNumber,
    },
];

/// What the pinned `rustc` says to each constant: a part of a message, or nothing if it is right.
fn rustc_says() -> HashMap<usize, String> {
    let mut program = HEAD.to_owned();
    let first = program.lines().count() + 1;
    for (n, case) in CASES.iter().enumerate() {
        let rust = case.rust.replace('\n', " ");
        let value = case.says.map_or(String::new(), |value| format!("const _: () = assert!(X{n} == {value});"));
        program += &format!("const X{n}: u8 = unsafe {{ {rust} }}; {value}\n");
    }
    let output = concat!(env!("CARGO_TARGET_TMPDIR"), "/constants.rmeta");
    // Cargo runs the test in the folder of the crate, so it is the compiler that `rust-toolchain.toml` names.
    let mut rustc = Command::new(std::env::var_os("RUSTC").unwrap_or("rustc".into())) // ubs:ignore - Cargo's own variable
        .args(["--edition=2024", "--crate-type=lib", "--emit=metadata", "--error-format=short", "-o", output, "-"])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("rustc runs");
    rustc.stdin.take().unwrap().write_all(program.as_bytes()).unwrap();
    let output = rustc.wait_with_output().unwrap();
    let messages = String::from_utf8(output.stderr).unwrap();
    let mut said = HashMap::new();
    for message in messages.lines() {
        // `<anon>:12:34: error[E0080]: ...`
        let mut parts = message.splitn(4, ':');
        let line = parts.nth(1).and_then(|line| line.parse::<usize>().ok());
        let text = parts.nth(1).filter(|text| text.contains("error"));
        if let (Some(line), Some(text)) = (line, text) {
            said.entry(line - first).or_insert_with(|| text.to_owned());
        }
    }
    let errors = CASES.iter().filter(|case| case.says.is_err()).count();
    assert_eq!(said.len(), errors, "in\n{program}\nrustc says\n{messages}");
    said
}

#[test]
fn everything_ends_as_in_rustc() {
    let rustc = rustc_says();
    for (n, case) in CASES.iter().enumerate() {
        let ours = (case.ours)(&mut World::new());
        match (case.says, rustc.get(&n)) {
            (Ok(value), None) => assert_eq!(ours, Ok(Datum::number(value)), "{}", case.rust),
            (Err(part), Some(said)) => {
                assert!(said.contains(part), "rustc says something else to {}\n{said}", case.rust);
                let error = ours.expect_err(case.rust);
                assert!((case.is)(&error), "{error} in {}", case.rust);
            }
            (_, said) => panic!("rustc says {said:?} to {}", case.rust),
        }
    }
}

// ---------------------------------------------------------------- against a simple model

/// A byte as the model sees it: its value and, if it belongs to an address, that address and which byte of it.
type Byte = Option<(u8, Option<(Address, usize)>)>;

fn number_of(at: Object, bytes: &[Byte]) -> Result<u128> {
    if let Some(start) = bytes.iter().position(Option::is_none) {
        let count = bytes[start..].iter().take_while(|byte| byte.is_none()).count();
        return Err(Error::NoValue { object: at, bytes: start as u64..(start + count) as u64 });
    }
    Ok(bytes.iter().rev().fold(0, |bits, byte| bits << 8 | u128::from(byte.unwrap().0)))
}

/// Errors tell offsets from the beginning of the object, the model from that of the access.
fn shifted(error: Error, by: u64) -> Error {
    match error {
        Error::NoValue { object, bytes } => Error::NoValue { object, bytes: bytes.start + by..bytes.end + by },
        other => other,
    }
}

#[test]
fn random_changes_agree_with_a_simple_model() {
    const SIZES: [usize; 3] = [40, 200, 9];
    let (mut addresses, mut mixed, mut hidden_numbers) = (0, 0, 0);
    for seed in seeds(300) {
        let mut random = Random(seed);
        let numbers = random.one(&[Numbers::Hidden, Numbers::Visible]);
        let mut memory = Memory::new(numbers, 1 << 20);
        let objects = SIZES.map(|size| memory.allocate(size as u64, 8, Kind::Frame).unwrap());
        let mut model: [Vec<Byte>; 3] = SIZES.map(|size| vec![None; size]);
        for step in 0..400 {
            let place = |random: &mut Random, size: usize| {
                let n = random.below(3);
                let size = size.min(SIZES[n]);
                let offset = random.below(SIZES[n] - size + 1);
                (n, offset, size, plus(objects[n], offset as i64))
            };
            match random.below(8) {
                0..3 => {
                    let (n, offset, _, at) = place(&mut random, 8);
                    let to = plus(objects[random.below(3)], random.below(3) as i64);
                    memory.write(at, 8, to.into()).unwrap();
                    for (k, byte) in to.number.to_le_bytes().into_iter().enumerate() {
                        model[n][offset + k] = Some((byte, Some((to, k))));
                    }
                }
                3 => {
                    let wanted = random.one(&[1, 2, 4, 8]);
                    let (n, offset, size, at) = place(&mut random, wanted);
                    let bits = u128::from(random.0);
                    memory.write(at, size as u64, Datum::number(bits)).unwrap();
                    for (k, byte) in bits.to_le_bytes().into_iter().take(size).enumerate() {
                        model[n][offset + k] = Some((byte, None));
                    }
                }
                4 => {
                    let wanted = random.below(12);
                    let (n, offset, size, at) = place(&mut random, wanted);
                    memory.forget(at, size as u64).unwrap();
                    model[n][offset..offset + size].fill(None);
                }
                _ => {
                    let wanted = random.one(&[1, 1, 4, 8, 8, 24, 130]);
                    let (from, start, size, source) = place(&mut random, wanted);
                    let (to, offset, size, target) = place(&mut random, size);
                    memory.copy(target, source, size as u64, false).unwrap();
                    let bytes = model[from][start..start + size].to_vec();
                    model[to][offset..offset + size].copy_from_slice(&bytes);
                }
            }

            let context = format!("seed {seed:#x}, step {step}");
            let (n, offset, _, at) = place(&mut random, 8);
            let object = objects[n].object.unwrap();
            let bytes = &model[n][offset..offset + 8];
            let number = number_of(object, bytes).map_err(|error| shifted(error, offset as u64));
            let of_address = |byte: &Byte| byte.is_some_and(|(_, origin)| origin.is_some());

            let expected = match (&number, numbers) {
                (Ok(_), Numbers::Hidden) if bytes.iter().any(of_address) => Err(Error::HiddenNumber),
                _ => number.clone(),
            };
            hidden_numbers += usize::from(expected == Err(Error::HiddenNumber));
            assert_eq!(memory.read(at, 8), expected.map(Datum::number), "{context}");

            let expected = number.and_then(|bits| {
                let first = bytes[0].unwrap().1.map(|(address, _)| address);
                let whole = |to: Address| bytes.iter().enumerate().all(|(k, byte)| byte.unwrap().1 == Some((to, k)));
                match first {
                    Some(to) if whole(to) => Ok(to),
                    _ if !bytes.iter().any(of_address) || numbers == Numbers::Visible => {
                        Ok(Address { number: bits as u64, object: None })
                    }
                    _ => Err(Error::PartsOfAddresses { object, offset: offset as u64 }),
                }
            });
            addresses += usize::from(expected.as_ref().is_ok_and(|address| address.object.is_some()));
            mixed += usize::from(matches!(expected, Err(Error::PartsOfAddresses { .. })));
            assert_eq!(memory.read_address(at), expected, "{context}");
        }
    }
    // Otherwise this would say little.
    let seen = [addresses, mixed, hidden_numbers];
    assert!(seen.iter().all(|count| *count > 1000), "{seen:?}");
}

// ---------------------------------------------------------------- what constants cannot do

#[test]
fn a_running_program_sees_the_numbers() {
    let mut memory = visible();
    let a = with(&mut memory, 8, &[1, 2, 3, 4]);
    let p = memory.allocate(8, 8, Kind::Frame).unwrap();
    memory.write(p, 8, a.into()).unwrap();
    assert_eq!(memory.read(p, 8), Ok(Datum::number(a.number.into())));
    assert_eq!(memory.order(a, plus(a, 1)), Ok(Ordering::Less));
    assert_eq!(memory.equal(a, p), Ok(false));

    // Only an exposed number becomes an address again, and only of the object that it lies in.
    assert_eq!(memory.from_number(a.number).object, None);
    assert_eq!(memory.expose(a), Ok(a.number));
    assert_eq!(memory.from_number(a.number + 4), plus(a, 4));
    assert_eq!(memory.from_number(a.number + 5).object, None);
    assert_eq!(memory.from_number(a.number - 1).object, None);
    assert_eq!(memory.from_number(p.number).object, None);
    assert_eq!(memory.read(memory.from_number(a.number + 2), 1), Ok(Datum::number(3)));

    // The number counts, not what the alignment of the object promises.
    let bytes = with(&mut memory, 1, &[0; 32]);
    let aligned = plus(bytes, (bytes.number.next_multiple_of(16) - bytes.number) as i64);
    assert_eq!(memory.aligned(aligned, 16), Ok(()));
    assert_eq!(memory.aligned(plus(aligned, 4), 16), Err(Error::Misaligned { has: 4, needs: 16 }));
}

/// Nobody can write this down in Rust, since it takes the numbers. But an address could go there by chance.
#[test]
fn a_constant_does_not_learn_that_two_numbers_are_equal() {
    for mut memory in [hidden(), visible()] {
        let [a, b] = [1, 2].map(|value| with(&mut memory, 1, &[value]));
        let there = plus(a, b.number.wrapping_sub(a.number) as i64);
        assert_eq!(there.number, b.number);
        let shows = memory.number(a).is_ok();
        assert_eq!(memory.distance(there, b), if shows { Ok(0) } else { Err(Error::Unrelated) });
        assert_eq!(memory.equal(there, b), if shows { Ok(true) } else { Err(Error::HiddenNumber) });
        // It still belongs to `a`.
        assert!(matches!(memory.read(there, 1), Err(Error::Outside { object, .. }) if Some(object) == a.object));
    }
}

#[test]
fn the_heap_gives_memory_back_once() {
    let mut memory = Memory::new(Numbers::Visible, 100);
    let a = memory.allocate(60, 4, Kind::Heap).unwrap();
    let object = a.object.unwrap();
    assert_eq!(memory.allocate(41, 1, Kind::Heap), Err(Error::TooMuch));
    let wrong = Err(Error::WrongFree(object));
    assert_eq!(memory.free(plus(a, 4), Kind::Heap, Some((60, 4))), wrong);
    assert_eq!(memory.free(a, Kind::Heap, Some((59, 4))), wrong);
    assert_eq!(memory.free(a, Kind::Heap, Some((60, 8))), wrong);
    assert_eq!(memory.free(a, Kind::Frame, None), wrong);
    assert_eq!(memory.free(Address { object: None, ..a }, Kind::Heap, None), Err(Error::NoObject { number: a.number }));
    assert_eq!(memory.free(a, Kind::Heap, Some((60, 4))), Ok(()));
    assert_eq!(memory.free(a, Kind::Heap, Some((60, 4))), Err(Error::Freed(object)));
    assert_eq!(memory.write(a, 4, Datum::number(0)), Err(Error::Freed(object)));
    // Its room can be used again, but not its address.
    let b = memory.allocate(100, 1, Kind::Heap).unwrap();
    assert_ne!(a.number, b.number);
    assert_eq!(memory.allocate(u64::MAX, 1, Kind::Heap), Err(Error::TooMuch));
}

#[test]
fn bytes_are_filled_and_compared() {
    let mut memory = hidden();
    let a = with(&mut memory, 1, &[1, 2, 200, 4]);
    let b = with(&mut memory, 1, &[1, 2, 3, 250]);
    assert_eq!(memory.compare_bytes(a, b, 4), Ok(Ordering::Greater));
    assert_eq!(memory.compare_bytes(a, b, 2), Ok(Ordering::Equal));
    assert_eq!(memory.compare_bytes(a, Address::NULL, 0), Ok(Ordering::Equal));
    assert!(matches!(memory.compare_bytes(a, b, 5), Err(Error::Outside { .. })));
    memory.fill(plus(a, 1), 2, 7).unwrap();
    assert_eq!(memory.read(a, 4), Ok(Datum::number(0x0407_0701)));
    assert!(matches!(memory.fill(a, 5, 0), Err(Error::Outside { .. })));
    // An address there has no number to compare.
    let p = memory.allocate(8, 8, Kind::Frame).unwrap();
    memory.write(p, 8, a.into()).unwrap();
    assert_eq!(memory.compare_bytes(p, p, 8), Err(Error::HiddenNumber));
}

#[test]
fn functions_only_have_an_address() {
    let mut memory = visible();
    let f = memory.function(42, 16).unwrap();
    assert_eq!(memory.function_at(f), Some(42));
    assert_eq!(memory.function_at(plus(f, 1)), None);
    assert_eq!(memory.function_at(Address { object: None, ..f }), None);
    assert!(matches!(memory.write(f, 1, Datum::number(0)), Err(Error::NotMemory(_))));
    assert!(matches!(memory.free(f, Kind::Function(42), None), Err(Error::WrongFree(_))));
    let a = with(&mut memory, 1, &[1]);
    assert_eq!(memory.function_at(a), None);
}
