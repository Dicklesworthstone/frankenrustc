//! Inline assembly: every way in which a value goes into a text and comes out of it, and what the text may change.

#[cfg(target_arch = "x86_64")]
fn main() {
    let ending = std::env::args().nth(1).unwrap_or_default();
    x64::numbers();
    x64::registers_with_names();
    x64::memory();
    x64::places();
    x64::vectors();
    x64::jumps();
    x64::aligned();
    x64::calls();
    x64::hidden();
    x64::processor();
    match ending.as_str() {
        "1" => x64::ends(),
        "2" => println!("{:?}", std::panic::catch_unwind(|| x64::panics_later(&[1, 2, 3]))),
        _ => {}
    }
}

#[cfg(not(target_arch = "x86_64"))]
fn main() {}

#[cfg(target_arch = "x86_64")]
mod x64 {
    use std::arch::asm;
    use std::arch::x86_64::*;
    use std::mem::MaybeUninit;

    const LARGE: i32 = -(1 << 20);

    fn plus<const N: u8>(mut x: u64) -> u64 {
        unsafe { asm!("add {x}, {n}", x = inout(reg) x, n = const N) };
        x
    }

    pub fn numbers() {
        let all = [0, 1, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, 0x1234_5678_9abc_def0_u64];
        for a in all {
            for b in all {
                let (mut sum, difference, twice): (u64, u64, u64);
                sum = a;
                unsafe {
                    asm!("add {0}, {1}", inout(reg) sum, in(reg) b);
                    // The first line writes one operand and the second one still reads the others.
                    asm!("mov {d}, {a}", "sub {d}, {b}", d = out(reg) difference, a = in(reg) a, b = in(reg) b);
                    asm!("lea {0}, [{1} + {1}]", lateout(reg) twice, in(reg) a);
                }
                println!("{sum:x} {difference:x} {twice:x}");
            }
            println!("{:x} {:x}", plus::<7>(a), plus::<255>(a));
            let (mut byte, mut word, mut int, mut long) = (a as u8, a as i16, a as u32, a);
            unsafe {
                // The constants are smaller than what they are added to.
                asm!("add {0}, {1}", "xor {0}, {2}", inout(reg) long, const -3_i8, const LARGE);
                asm!("add {0}, {1}", inout(reg_byte) byte, in(reg_byte) 3_u8);
                asm!("imul {0:x}, {0:x}, {1}", inout(reg) word, const -3_i16);
                asm!("xor {0:e}, {1}", inout(reg) int, const LARGE);
                asm!("rol {0:l}, 1", inout(reg_abcd) int);
            }
            println!("{byte} {word} {int:x} {long:x}");
            let (small, large): (i32, i64);
            unsafe {
                asm!("movsx {0:e}, {1}", lateout(reg) small, in(reg_byte) a as i8);
                asm!("movsxd {0:r}, {1:e}", lateout(reg) large, in(reg) a as i32);
            }
            println!("{small} {large}");
        }
        let sizes: [usize; 2] = std::array::from_fn(|n| {
            let mut size = n;
            unsafe { asm!("add {0}, {1}", inlateout(reg) size, const size_of::<[u64; 9]>()) };
            size
        });
        println!("{sizes:?}");
    }

    pub fn registers_with_names() {
        for (a, b) in [(3_u64, 5_u64), (!0, !0), (1 << 63, 6)] {
            let (low, high): (u64, u64);
            unsafe { asm!("mul {0}", in(reg) b, inout("rax") a => low, lateout("rdx") high) };
            let (quotient, rest): (u64, u64);
            unsafe { asm!("div {0}", in(reg) b, inlateout("rax") low => quotient, inlateout("rdx") high => rest) };
            println!("{high:x} {low:x} {quotient:x} {rest:x}");
            let shifted: u32;
            unsafe { asm!("shl {0:e}, cl", inlateout(reg) a as u32 => shifted, in("cl") b as u8) };
            println!("{shifted:x}");
            // Nobody wants what is left in these.
            let mut count = 0_u64;
            unsafe {
                asm!("mov rcx, rdi", "mov r8, 77", "mov r15, rcx", "lea {0}, [r15 + r8]",
                    inout(reg) count, inout("rdi") a => _, out("rcx") _, out("r8") _, out("r15") _);
            }
            println!("{count:x}");
        }
        // More of them than there are registers that a function may use without saving them.
        let sum: u64;
        unsafe {
            asm!("lea rax, [rax + 2*rdi]", "lea rax, [rax + 4*rsi]", "lea rax, [rax + 8*rdx]", "add rax, r10",
                "sub rax, r8", "xor rax, r9", "add rax, r12", "sub rax, r13", "xor rax, r14", "add rax, r11",
                inlateout("rax") 1_u64 => sum, in("rdi") 2_u64, in("rsi") 3_u64, in("rdx") 4_u64, in("r10") 5_u64,
                in("r8") 6_u64, in("r9") 7_u64, in("r12") 8_u64, in("r13") 9_u64, in("r14") 10_u64, in("r11") 11_u64);
        }
        println!("{sum}");
    }

    /// What is known about memory before the text means nothing behind it.
    #[inline(never)]
    fn changes(cell: &mut u32) -> (u32, u32) {
        *cell = 5;
        let before = *cell;
        unsafe { asm!("add dword ptr [{0}], 7", in(reg) &raw mut *cell) };
        (before, *cell)
    }

    pub fn memory() {
        println!("{:?}", changes(&mut 0));
        let mut cell = 40;
        let before = cell;
        unsafe { asm!("inc dword ptr [{0}]", "inc dword ptr [{0}]", in(reg) &raw mut cell) };
        println!("{before} {cell}");
        let words = [11_u64, 22, 33, 44];
        for n in 0..words.len() {
            let word: u64;
            unsafe {
                asm!("mov {0}, qword ptr [{1} + 8*{2}]", lateout(reg) word, in(reg) words.as_ptr(), in(reg) n,
                    options(pure, readonly, nostack, preserves_flags));
            }
            println!("{word}");
        }
        let from = [9_u8, 8, 7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6];
        let mut to = MaybeUninit::<[u8; 16]>::uninit();
        unsafe {
            asm!("movups {0}, [{1}]", "movups [{2}], {0}", out(xmm_reg) _, in(reg) &from, in(reg) to.as_mut_ptr());
            println!("{:?}", to.assume_init());
        }
        // The text may use the stack.
        let same: u64;
        unsafe { asm!("push {0}", "push {0}", "pop {1}", "pop {1}", in(reg) 0x55aa_u64, out(reg) same) };
        println!("{same:x}");
        // One operand is enough for these.
        let (mut byte, mut word, mut int, mut long) = (0x12_u8, 0x1234_u16, u32::MAX, 0_u64);
        unsafe {
            asm!("lock not byte ptr [{0}]", "lock not word ptr [{1}]", "lock not dword ptr [{2}]",
                "lock not qword ptr [{3}]", in(reg) &raw mut byte, in(reg) &raw mut word, in(reg) &raw mut int,
                in(reg) &raw mut long);
            println!("{byte:x} {word:x} {int:x} {long:x}");
            asm!("lock neg byte ptr [{0}]", "lock dec word ptr [{1}]", "lock inc dword ptr [{2}]",
                "lock neg qword ptr [{3}]", in(reg) &raw mut byte, in(reg) &raw mut word, in(reg) &raw mut int,
                in(reg) &raw mut long);
            println!("{byte:x} {word:x} {int:x} {long:x}");
        }
    }

    struct Parts {
        name: &'static str,
        number: u32,
        next: *const u32,
    }

    pub fn places() {
        let mut parts = Parts { name: "parts", number: 3, next: std::ptr::null() };
        let mut row = [1_u16, 2, 3, 4];
        let mut boxed = Box::new(1.5_f64);
        for n in 0..row.len() {
            unsafe {
                asm!("mov {0:e}, {1:e}", "add {0:e}, 1", out(reg) parts.number, in(reg) parts.number);
                asm!("neg {0:x}", inout(reg) row[n]);
                asm!("addsd {0}, {0}", inout(xmm_reg)(*boxed));
                asm!("mov {0}, {1}", lateout(reg) parts.next, in(reg) &parts.number);
            }
        }
        println!("{} {} {row:?} {boxed}", parts.name, parts.number);
        println!("{}", std::ptr::eq(parts.next, &parts.number));
        let mut maybe = MaybeUninit::<u64>::uninit();
        unsafe { asm!("mov {0}, 99", out(reg) maybe) };
        println!("{}", unsafe { maybe.assume_init() });
        let twice: fn(u64) -> u64 = |x| 2 * x;
        let mut same = twice;
        unsafe { asm!("not {0}", "not {0}", inout(reg) same) };
        println!("{}", same(21));
    }

    pub fn vectors() {
        let (mut x, mut y) = (1.5_f32, -2.25_f64);
        let bits: u64;
        unsafe {
            asm!("mulss {0}, {1}", inout(xmm_reg) x, in(xmm_reg) 3.0_f32);
            asm!("sqrtsd {0}, {1}", lateout(xmm_reg) y, in(xmm_reg) y * y);
            // An integer in a register for vectors, and a float in one for integers.
            asm!("movq {0}, {1}", lateout(reg) bits, in(xmm_reg) 0x0123_4567_89ab_cdef_u64);
            asm!("btr {0}, 63", inout(reg) y);
        }
        println!("{x} {y} {bits:x}");
        unsafe {
            let (a, b) = (_mm_setr_epi32(1, 2, 3, 4), _mm_setr_epi32(1, 0, 3, 0));
            let mut same = a;
            asm!("pcmpeqb {a}, {b}", a = inlateout(xmm_reg) same, b = in(xmm_reg) b, options(pure, nomem, nostack));
            let mask: u32;
            asm!("pmovmskb {0:e}, {1}", lateout(reg) mask, in(xmm_reg) same);
            println!("{same:?} {mask:x}");
            // By name, and one of them is the last register that there is.
            let sum: __m128i;
            asm!("paddd xmm15, xmm0", in("xmm0") a, inlateout("xmm15") b => sum);
            println!("{sum:?}");
        }
    }

    /// Two copies of this in one function have the same labels.
    #[inline(always)]
    fn steps(mut n: u64) -> u64 {
        let mut count = 0_u64;
        unsafe {
            asm!("2:", "test {n}, {n}", "jz 3f", "test {n:l}, 1", "jz 4f", "lea {n}, [{n} + 2*{n} + 1]", "jmp 5f",
                "4: shr {n}, 1", "5:", "inc {count}", "cmp {n}, 1", "jne 2b", "3:", n = inout(reg) n,
                count = inout(reg) count, options(pure, nomem, nostack));
        }
        count * 1000 + n
    }

    macro_rules! sixteen_of {
        ($text:literal) => {
            concat!(
                $text, $text, $text, $text, $text, $text, $text, $text, $text, $text, $text, $text, $text, $text,
                $text, $text
            )
        };
    }

    pub fn jumps() {
        println!("{} {} {}", steps(27), steps(97), steps(0));
        for n in [0_u64, 5] {
            // 160 bytes are too far for the short form of a jump, in both directions.
            let (mut x, mut left) = (n, 3_u64);
            unsafe {
                asm!("2:", "test {x}, {x}", "jz 3f", sixteen_of!("mov {y}, 0x123456789abcdef0\n"), "xor {x}, {y}", "3:",
                    "add {x}, {left}", "dec {left}", "jnz 2b", x = inout(reg) x, y = out(reg) _,
                    left = inout(reg) left);
            }
            println!("{x:x} {left}");
            let (mut sum, count, mut is_zero): (u64, u64, u8);
            (sum, is_zero) = (0, 7);
            unsafe {
                asm!("jrcxz 3f", "2: add {0}, rcx", "loop 2b", "jmp 4f", "3: mov {1}, 1", "4:", inout(reg) sum,
                    inout(reg_byte) is_zero, inout("rcx") n => count);
            }
            println!("{sum} {count} {is_zero}");
        }
    }

    #[repr(align(16))]
    struct Aligned([u64; 2]);

    pub fn aligned() {
        // As `portable-atomic` reads and changes 128 bits at once.
        let mut cell = Aligned([u64::MAX, 7]);
        let (mut low, mut high) = (0_u64, 0_u64);
        unsafe {
            asm!("mov {old}, rbx", "2:", "mov rbx, rax", "mov rcx, rdx", "add rbx, 1", "adc rcx, 0",
                "lock cmpxchg16b xmmword ptr [rdi]", "jne 2b", "mov rbx, {old}", old = out(reg) _,
                in("rdi") &raw mut cell, inout("rax") low, inout("rdx") high, out("rcx") _, options(nostack));
        }
        println!("{low:x} {high:x} {:x?}", cell.0);
        (low, high) = (cell.0[1], cell.0[0]);
        if is_x86_feature_detected!("avx") {
            let (copy, other): (__m128i, __m128i);
            let mut to = [Aligned([0; 2]), Aligned([1; 2]), Aligned([2; 2])];
            unsafe {
                asm!("vmovdqa {0}, xmmword ptr [{1}]", "vmovdqa xmmword ptr [{2}], {0}", "vmovups {3}, [{1} + 8]",
                    "vmovaps [{2} + 16], {3}", "vmovdqu xmm14, {3}", "vmovapd xmm3, xmm14", "vmovupd [{2} + 24], xmm3",
                    out(xmm_reg) copy, in(reg) &[Aligned([low, high]), Aligned([5, 6])], in(reg) to.as_mut_ptr(),
                    out(xmm_reg) other, out("xmm3") _, out("xmm14") _, options(nostack));
            }
            println!("{copy:x?} {other:x?} {:x?}", to.map(|one| one.0));
        }
        let (same, copy): (__m128i, __m128i);
        unsafe {
            asm!("movdqa {0}, [{2}]", "movdqu {1}, [{2} + 0]", "movdqa [{2}], {1}", "movapd {1}, {0}", out(xmm_reg) same,
                out(xmm_reg) copy, in(reg) &raw mut cell, options(nostack));
        }
        println!("{same:x?} {copy:x?} {:x?}", cell.0);
    }

    extern "C" fn noted(a: u64, b: f64) -> u64 {
        // It uses instructions that want the stack at a multiple of 16.
        println!("called with {a} and {b}");
        a + 1
    }

    pub fn calls() {
        // All of these have to survive the call.
        let (a, b, c, d) = (std::hint::black_box(1_u64), 2.5_f64, String::from("three"), [4_u32; 3]);
        let result: u64;
        unsafe {
            asm!("call {0}", in(reg) noted as extern "C" fn(u64, f64) -> u64, in("rdi") a + 10, inout("xmm0") b * 2.0 => _,
                lateout("rax") result, clobber_abi("C"));
        }
        println!("{result} {a} {b} {c} {d:?}");
        let result: u64;
        unsafe {
            asm!("call r11", in("r11") noted as extern "C" fn(u64, f64) -> u64, in("rdi") a + 20, in("xmm0") b * 3.0,
                lateout("rax") result, clobber_abi("sysv64"));
        }
        println!("{result} {a} {b} {c} {d:?}");
    }

    pub fn hidden() {
        let (mut x, y, mut z) = (5_u64, [1_u8, 2, 3], 7_u8);
        unsafe {
            asm!("/* {0} */", inout(reg) x);
            asm!("/*{0}{1}*/", in(reg) &y, in(reg) x, options(nostack, preserves_flags));
            asm!("/* {0} */", inlateout(reg_byte) z, options(pure, nomem));
            asm!("");
            asm!("// a comment with {{braces}}", "# and one more");
        }
        println!("{x} {y:?} {z}");
    }

    pub fn processor() {
        // As `rustix` calls the system.
        let id: usize;
        unsafe {
            asm!("syscall", inlateout("rax") 39_usize => id, lateout("rcx") _, lateout("r11") _,
                options(nostack, preserves_flags, readonly));
        }
        println!("{}", id == std::process::id() as usize);
        // As the standard library asks for the processor: `rbx` is not for the program.
        let (leaves, ebx, ecx, edx): (u32, u32, u32, u32);
        unsafe {
            asm!("mov {0:r}, rbx", "cpuid", "xchg {0:r}, rbx", out(reg) ebx, inlateout("eax") 0 => leaves,
                inlateout("ecx") 0 => ecx, lateout("edx") edx, options(nostack, preserves_flags));
        }
        let all = __cpuid(0);
        println!("{}", (leaves, ebx, ecx, edx) == (all.eax, all.ebx, all.ecx, all.edx));
        println!("{:?}", [ebx, edx, ecx].map(u32::to_le_bytes).concat().escape_ascii().to_string());
        let (mut flags, low, high): (u64, u32, u32);
        unsafe {
            asm!("pushfq", "pop {0}", out(reg) flags);
            asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack));
        }
        flags &= 2;
        println!("{flags} {}", u64::from(high) << 32 | u64::from(low) != 0);
    }

    struct Noisy<'a>(&'a str);

    impl Drop for Noisy<'_> {
        fn drop(&mut self) {
            println!("drop of {}", self.0);
        }
    }

    pub fn panics_later(all: &[u32]) -> u32 {
        let _noisy = Noisy("the guard");
        let mut index = 1_usize;
        unsafe { asm!("shl {0}, 3", inout(reg) index) };
        all[index]
    }

    /// Never comes back.
    pub fn ends() -> ! {
        let _noisy = Noisy("nobody");
        unsafe { asm!("mov eax, 231", "syscall", in("rdi") 5, options(noreturn, nostack)) }
    }
}
