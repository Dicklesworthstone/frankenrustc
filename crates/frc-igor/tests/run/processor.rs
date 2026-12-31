//! Functions of `core::arch` that are instructions of the processor. For each one there is a line with a digest of what it
//! gives back for many arguments.

#![feature(link_llvm_intrinsics, repr_simd, simd_ffi)]
#![allow(improper_ctypes, internal_features, unsafe_op_in_unsafe_fn)]

#[cfg(target_arch = "x86_64")]
fn main() {
    let ending = std::env::args().nth(1).unwrap_or_default();
    if ending == "permutations" {
        // Only for code that does without the instructions, unless this processor has them.
        return unsafe { x64::permutations() };
    }
    let known = ["aes", "avx2", "bmi1", "bmi2", "f16c", "fma", "pclmulqdq", "rdrand", "rdseed", "sha", "sse4.2"];
    let has = [
        is_x86_feature_detected!("aes"),
        is_x86_feature_detected!("avx2"),
        is_x86_feature_detected!("bmi1"),
        is_x86_feature_detected!("bmi2"),
        is_x86_feature_detected!("f16c"),
        is_x86_feature_detected!("fma"),
        is_x86_feature_detected!("pclmulqdq"),
        is_x86_feature_detected!("rdrand"),
        is_x86_feature_detected!("rdseed"),
        is_x86_feature_detected!("sha"),
        is_x86_feature_detected!("sse4.2"),
    ];
    if let Some(missing) = has.iter().position(|has| !has) {
        println!("this processor has no {}", known[missing]);
        return;
    }
    unsafe {
        x64::integers();
        x64::shifts();
        x64::floats();
        x64::comparisons();
        x64::conversions();
        x64::secrets();
        x64::numbers();
        x64::carries();
        x64::small_floats();
        x64::rest();
        if ending == "prefetches" {
            x64::prefetches();
        }
    }
}

#[cfg(not(target_arch = "x86_64"))]
fn main() {}

#[cfg(target_arch = "x86_64")]
mod x64 {
    use std::arch::x86_64::*;

    type Bytes = [u8; 32];

    /// Bit patterns that are at some limit for integers or floats of some size, and others.
    fn inputs() -> Vec<Bytes> {
        let floats = [1.5_f32, -2.5, f32::NAN, f32::INFINITY, -0.0, 3e9, -7.499_999_5, 1e-40];
        let doubles = [0.5_f64, -1.0e300, f64::NAN, 2_147_483_648.5];
        let mut all = vec![[0; 32], [0xff; 32], [0x80; 32], [0x7f; 32], [1; 32]];
        all.push(std::array::from_fn(|n| n as u8));
        all.push(std::array::from_fn(|n| 31 - n as u8));
        all.push(std::array::from_fn(|n| floats[n / 4].to_le_bytes()[n % 4]));
        all.push(std::array::from_fn(|n| doubles[n / 8].to_le_bytes()[n % 8]));
        // One small number in each half, which is how far a shift goes.
        all.push(std::array::from_fn(|n| if n % 16 == 0 { 5 } else { 0 }));
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        for _ in 0..6 {
            all.push(std::array::from_fn(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                (state >> 32) as u8
            }));
        }
        all
    }

    /// The first bytes as a value that every bit pattern is fine for.
    unsafe fn get<T: Copy>(from: &Bytes) -> T {
        assert!(size_of::<T>() <= 32);
        unsafe { from.as_ptr().cast::<T>().read_unaligned() }
    }

    struct Digest(u64);

    impl Digest {
        fn add<T: Copy>(&mut self, value: T) {
            let bytes = unsafe { std::slice::from_raw_parts((&raw const value).cast::<u8>(), size_of::<T>()) };
            for byte in bytes {
                self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3);
            }
        }
    }

    macro_rules! show {
        ($what:expr, $sum:ident, $body:expr) => {{
            let mut $sum = Digest(0xcbf2_9ce4_8422_2325);
            $body;
            println!("{} {:016x}", $what, $sum.0);
        }};
    }

    macro_rules! one {
        ($($name:ident)*) => { $(show!(stringify!($name), sum, for a in inputs() { sum.add($name(get(&a))) });)* };
        ($($number:literal)*, $names:tt) => { $(one!(@ $number $names);)* };
        (@ $number:literal ($($name:ident)*)) => { $(
            show!(format!("{} {}", stringify!($name), $number), sum, for a in inputs() {
                sum.add($name::<$number>(get(&a)))
            });
        )* };
    }

    macro_rules! two {
        ($($name:ident)*) => { $(
            show!(stringify!($name), sum, for a in inputs() {
                for b in inputs() {
                    sum.add($name(get(&a), get(&b)))
                }
            });
        )* };
        ($($number:literal)*, $names:tt) => { $(two!(@ $number $names);)* };
        (@ $number:literal ($($name:ident)*)) => { $(
            show!(format!("{} {}", stringify!($name), $number), sum, for a in inputs() {
                for b in inputs() {
                    sum.add($name::<$number>(get(&a), get(&b)))
                }
            });
        )* };
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn integers() {
        two!(_mm_shuffle_epi8 _mm256_shuffle_epi8 _mm_maddubs_epi16 _mm256_maddubs_epi16);
        two!(_mm_mulhrs_epi16 _mm256_mulhrs_epi16 _mm_sign_epi8 _mm256_sign_epi8 _mm_sign_epi16 _mm256_sign_epi16);
        two!(_mm_sign_epi32 _mm256_sign_epi32 _mm_madd_epi16 _mm256_madd_epi16 _mm_mulhi_epi16 _mm256_mulhi_epi16);
        two!(_mm_mulhi_epu16 _mm256_mulhi_epu16 _mm_avg_epu8 _mm256_avg_epu8 _mm_avg_epu16 _mm256_avg_epu16);
        two!(_mm_sad_epu8 _mm256_sad_epu8 _mm_packs_epi16 _mm256_packs_epi16 _mm_packs_epi32 _mm256_packs_epi32);
        two!(_mm_packus_epi16 _mm256_packus_epi16 _mm_packus_epi32 _mm256_packus_epi32);
        two!(_mm256_permutevar8x32_epi32 _mm256_permutevar8x32_ps);
        one!(_mm_minpos_epu16);
        two!(0 3 6, (_mm_mpsadbw_epu8));
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn shifts() {
        two!(_mm_sll_epi16 _mm_sll_epi32 _mm_sll_epi64 _mm256_sll_epi16 _mm256_sll_epi32 _mm256_sll_epi64);
        two!(_mm_srl_epi16 _mm_srl_epi32 _mm_srl_epi64 _mm256_srl_epi16 _mm256_srl_epi32 _mm256_srl_epi64);
        two!(_mm_sra_epi16 _mm_sra_epi32 _mm256_sra_epi16 _mm256_sra_epi32);
        two!(_mm_sllv_epi32 _mm_sllv_epi64 _mm256_sllv_epi32 _mm256_sllv_epi64 _mm_srav_epi32 _mm256_srav_epi32);
        two!(_mm_srlv_epi32 _mm_srlv_epi64 _mm256_srlv_epi32 _mm256_srlv_epi64);
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn floats() {
        two!(_mm_min_ps _mm_max_ps _mm256_min_ps _mm256_max_ps _mm_min_pd _mm_max_pd _mm256_min_pd _mm256_max_pd);
        two!(_mm_min_ss _mm_max_ss _mm_min_sd _mm_max_sd);
        one!(_mm_rcp_ps _mm256_rcp_ps _mm_rcp_ss _mm_rsqrt_ps _mm256_rsqrt_ps _mm_rsqrt_ss);
        one!(0 1 2 3 8 9 10 11, (_mm_round_ps _mm256_round_ps _mm_round_pd _mm256_round_pd));
        two!(0 1 2 3 8 9 10 11, (_mm_round_ss _mm_round_sd));
        // If two numbers are none, it depends on their order which of them comes out, and compilers may change that.
        let numbers: Vec<Bytes> =
            inputs().into_iter().filter(|a| get::<[f32; 8]>(a).iter().all(|a| a.abs() < 1e9)).collect();
        println!("{} of {}", numbers.len(), inputs().len());
        for a in &numbers {
            for b in &numbers {
                println!("{:?}", _mm256_dp_ps::<0xf1>(get(a), get(b)));
                println!("{:?}", _mm_dp_ps::<0x75>(get(a), get(b)));
                println!("{:?}", _mm_dp_pd::<0x31>(get(a), get(b)));
            }
        }
        two!(0 14 65 200 255, (_mm_insert_ps));
        two!(_mm_permutevar_ps _mm256_permutevar_ps _mm_permutevar_pd _mm256_permutevar_pd);
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn comparisons() {
        two!(_mm_cmpeq_ps _mm_cmplt_ps _mm_cmple_ps _mm_cmpunord_ps _mm_cmpneq_ps _mm_cmpnlt_ps _mm_cmpnle_ps);
        two!(_mm_cmpord_ps _mm_cmpgt_ps _mm_cmpge_ps _mm_cmpngt_ps _mm_cmpnge_ps _mm_cmpeq_pd _mm_cmplt_pd);
        two!(_mm_cmpeq_ss _mm_cmplt_ss _mm_cmpgt_ss _mm_cmpnge_ss _mm_cmpord_ss _mm_cmpeq_sd _mm_cmpgt_sd _mm_cmpnle_sd);
        two!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31,
            (_mm_cmp_ps _mm256_cmp_ps _mm_cmp_pd _mm256_cmp_pd _mm_cmp_ss _mm_cmp_sd));
        two!(_mm_comieq_ss _mm_comineq_ss _mm_comilt_ss _mm_comile_ss _mm_comigt_ss _mm_comige_ss);
        two!(_mm_ucomieq_ss _mm_ucomineq_ss _mm_ucomilt_ss _mm_ucomile_ss _mm_ucomigt_ss _mm_ucomige_ss);
        two!(_mm_comieq_sd _mm_comineq_sd _mm_comilt_sd _mm_comile_sd _mm_comigt_sd _mm_comige_sd);
        two!(_mm_ucomieq_sd _mm_ucomineq_sd _mm_ucomilt_sd _mm_ucomile_sd _mm_ucomigt_sd _mm_ucomige_sd);
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn conversions() {
        one!(_mm_cvtps_epi32 _mm256_cvtps_epi32 _mm_cvttps_epi32 _mm256_cvttps_epi32 _mm_cvtpd_epi32 _mm_cvttpd_epi32);
        one!(_mm_cvtss_si32 _mm_cvtss_si64 _mm_cvttss_si32 _mm_cvttss_si64);
        one!(_mm_cvtsd_si32 _mm_cvtsd_si64 _mm_cvttsd_si32 _mm_cvttsd_si64);
        two!(_mm_cvtsd_ss);
        for a in inputs() {
            println!("{:?}", _mm_lddqu_si128(a.as_ptr().add(3).cast()));
            println!("{:?}", _mm256_lddqu_si256(a.as_ptr().cast()));
        }
    }

    #[target_feature(enable = "aes,pclmulqdq,sha,sse4.1")]
    pub unsafe fn secrets() {
        two!(_mm_aesenc_si128 _mm_aesenclast_si128 _mm_aesdec_si128 _mm_aesdeclast_si128);
        one!(_mm_aesimc_si128);
        one!(0 1 0x1b 0xff, (_mm_aeskeygenassist_si128));
        two!(0 1 16 17, (_mm_clmulepi64_si128));
        two!(0 1 2 3, (_mm_sha1rnds4_epu32));
        two!(_mm_sha1nexte_epu32 _mm_sha1msg1_epu32 _mm_sha1msg2_epu32 _mm_sha256msg1_epu32 _mm_sha256msg2_epu32);
        let mut same = true;
        show!(
            "_mm_sha256rnds2_epu32",
            sum,
            for a in inputs() {
                for b in inputs() {
                    for k in inputs() {
                        let (a, b, k) = (get(&a), get(&b), get(&k));
                        let all = _mm_sha256rnds2_epu32(a, b, k);
                        sum.add(all);
                        same &= rounds(&[a, b, k]) == std::mem::transmute::<__m128i, [u32; 4]>(all);
                    }
                }
            }
        );
        println!("{same}");
    }

    #[repr(simd)]
    #[derive(Clone, Copy)]
    struct Lanes([u32; 4]);

    unsafe extern "llvm-intrinsic" {
        #[link_name = "llvm.x86.sha256rnds2"]
        fn sha256rnds2(a: Lanes, b: Lanes, k: Lanes) -> Lanes;
    }

    /// The instruction takes the last operand from a certain register. In the standard library's function this is the one
    /// that was computed last, and it may be there by chance. Here all three are loaded one after the other.
    #[inline(never)]
    #[target_feature(enable = "sha")]
    unsafe fn rounds(all: &[__m128i; 3]) -> [u32; 4] {
        let [a, b, k] = *all.as_ptr().cast::<[Lanes; 3]>();
        std::mem::transmute(sha256rnds2(a, b, k))
    }

    #[target_feature(enable = "bmi1,bmi2,sse4.2")]
    pub unsafe fn numbers() {
        two!(_mm_crc32_u8 _mm_crc32_u16 _mm_crc32_u32 _mm_crc32_u64);
        two!(_pdep_u32 _pdep_u64 _pext_u32 _pext_u64 _bzhi_u32 _bzhi_u64 _bextr2_u32);
    }

    pub unsafe fn carries() {
        let numbers =
            [0, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 0x7fff_ffff_ffff_ffff, 1 << 63, u64::MAX, 0x1234_5678_9abc];
        for a in numbers {
            for b in numbers {
                for carry in [0, 1, 128] {
                    let (mut large, mut small) = ([7_u64; 2], [7_u32; 2]);
                    let large_carry = _addcarry_u64(carry, a, b, &mut large[0]);
                    let large_borrow = _subborrow_u64(carry, a, b, &mut large[1]);
                    let small_carry = _addcarry_u32(carry, a as u32, b as u32, &mut small[0]);
                    let small_borrow = _subborrow_u32(carry, a as u32, b as u32, &mut small[1]);
                    println!("{large:x?} {large_carry} {large_borrow} {small:x?} {small_carry} {small_borrow}");
                }
            }
        }
    }

    /// All numbers of 16 bits as larger ones, and back, together with some that lie between them.
    #[allow(deprecated)]
    #[target_feature(enable = "avx,f16c")]
    pub unsafe fn small_floats() {
        // The processor may round in other ways, and take tiny numbers for zero. The first does not matter to a conversion
        // whose result is exact, and the second to none of these.
        const TINY_IS_ZERO: u32 = 0x8040;
        let before = _mm_getcsr();
        let ways = [_MM_ROUND_NEAREST, _MM_ROUND_DOWN, _MM_ROUND_UP, _MM_ROUND_TOWARD_ZERO, TINY_IS_ZERO];
        let mut larger = Vec::new();
        for how in ways {
            larger.clear();
            show!(
                format!("_mm_cvtph_ps {how:x}"),
                sum,
                for first in (0..=u16::MAX).step_by(4) {
                    let all: [u16; 8] = std::array::from_fn(|n| if n < 4 { first + n as u16 } else { 0x7bff });
                    _mm_setcsr(before & !_MM_ROUND_MASK | how);
                    let all = _mm_cvtph_ps(std::mem::transmute(all));
                    _mm_setcsr(before);
                    sum.add(all);
                    larger.extend(std::mem::transmute::<__m128, [u32; 4]>(all));
                }
            );
            show!(
                format!("_mm256_cvtph_ps {how:x}"),
                sum,
                for first in (0..=u16::MAX).step_by(8) {
                    let all: [u16; 8] = std::array::from_fn(|n| first + n as u16);
                    _mm_setcsr(before & !_MM_ROUND_MASK | how);
                    let all = _mm256_cvtph_ps(std::mem::transmute(all));
                    _mm_setcsr(before);
                    sum.add(all);
                }
            );
        }
        println!(
            "{} {:x?}",
            larger.len(),
            [1, 0x3ff, 0x400, 0x3c00, 0x7bff, 0x7c00, 0x7d01, 0x8000].map(|n| larger[n])
        );

        for (n, how) in ways.into_iter().enumerate() {
            show!(
                format!("back {how:x}"),
                sum,
                for four in larger.chunks_exact(4) {
                    // A little more, a little less, and just between two of the small ones.
                    for more in [0, 1, u32::MAX, 0x1000, 0x0fff, 0x1001] {
                        let four: [u32; 4] = std::array::from_fn(|n| four[n].wrapping_add(more));
                        let four: __m128 = std::mem::transmute(four);
                        let eight = _mm256_set_m128(four, _mm_permute_ps::<0x1b>(four));
                        _mm_setcsr(before & !_MM_ROUND_MASK | how);
                        let small = match n {
                            0 => (_mm_cvtps_ph::<0>(four), _mm256_cvtps_ph::<0>(eight)),
                            1 => (_mm_cvtps_ph::<1>(four), _mm256_cvtps_ph::<1>(eight)),
                            2 => (_mm_cvtps_ph::<2>(four), _mm256_cvtps_ph::<2>(eight)),
                            3 => (_mm_cvtps_ph::<3>(four), _mm256_cvtps_ph::<3>(eight)),
                            _ => (_mm_cvtps_ph::<4>(four), _mm256_cvtps_ph::<4>(eight)),
                        };
                        _mm_setcsr(before);
                        sum.add(small.0);
                        sum.add(small.1);
                    }
                }
            );
        }
    }

    /// Whether a function takes the right lanes out of two vectors.
    unsafe fn permutes<Lane, Vector: Copy, Which, const LANES: usize>(
        by: unsafe fn(Vector, Which, Vector) -> Vector,
    ) -> bool
    where
        Lane: Copy + PartialEq + Into<u64>,
    {
        assert_eq!(size_of::<Vector>(), size_of::<[Lane; LANES]>());
        assert_eq!(size_of::<Which>(), size_of::<[Lane; LANES]>());
        let all = inputs();
        let some = |n: usize| {
            let both = [all[n % all.len()], all[(n + 5) % all.len()]];
            both.as_ptr().cast::<[Lane; LANES]>().read_unaligned()
        };
        (0..all.len()).all(|n| {
            let (a, which, b) = (some(n), some(n + 1), some(n + 2));
            let right: [Lane; LANES] = std::array::from_fn(|n| {
                let from = which[n].into() as usize % (2 * LANES);
                if from < LANES { a[from] } else { b[from - LANES] }
            });
            let found =
                by(std::mem::transmute_copy(&a), std::mem::transmute_copy(&which), std::mem::transmute_copy(&b));
            std::mem::transmute_copy::<Vector, [Lane; LANES]>(&found) == right
        })
    }

    pub unsafe fn permutations() {
        println!("{}", permutes::<u8, __m128i, __m128i, 16>(_mm_permutex2var_epi8));
        println!("{}", permutes::<u8, __m256i, __m256i, 32>(_mm256_permutex2var_epi8));
        println!("{}", permutes::<u8, __m512i, __m512i, 64>(_mm512_permutex2var_epi8));
        println!("{}", permutes::<u16, __m128i, __m128i, 8>(_mm_permutex2var_epi16));
        println!("{}", permutes::<u16, __m256i, __m256i, 16>(_mm256_permutex2var_epi16));
        println!("{}", permutes::<u16, __m512i, __m512i, 32>(_mm512_permutex2var_epi16));
        println!("{}", permutes::<u32, __m128i, __m128i, 4>(_mm_permutex2var_epi32));
        println!("{}", permutes::<u32, __m256i, __m256i, 8>(_mm256_permutex2var_epi32));
        println!("{}", permutes::<u32, __m512i, __m512i, 16>(_mm512_permutex2var_epi32));
        println!("{}", permutes::<u64, __m128i, __m128i, 2>(_mm_permutex2var_epi64));
        println!("{}", permutes::<u64, __m256i, __m256i, 4>(_mm256_permutex2var_epi64));
        println!("{}", permutes::<u64, __m512i, __m512i, 8>(_mm512_permutex2var_epi64));
        println!("{}", permutes::<u32, __m128, __m128i, 4>(_mm_permutex2var_ps));
        println!("{}", permutes::<u32, __m256, __m256i, 8>(_mm256_permutex2var_ps));
        println!("{}", permutes::<u32, __m512, __m512i, 16>(_mm512_permutex2var_ps));
        println!("{}", permutes::<u64, __m128d, __m128i, 2>(_mm_permutex2var_pd));
        println!("{}", permutes::<u64, __m256d, __m256i, 4>(_mm256_permutex2var_pd));
        println!("{}", permutes::<u64, __m512d, __m512i, 8>(_mm512_permutex2var_pd));
    }

    /// Nobody sees what these do, and a compiler may leave them out. So this looks for the instruction itself.
    pub unsafe fn prefetches() {
        let all: [unsafe fn(*const i8); 5] = [
            _mm_prefetch::<_MM_HINT_T0>,
            _mm_prefetch::<_MM_HINT_T1>,
            _mm_prefetch::<_MM_HINT_T2>,
            _mm_prefetch::<_MM_HINT_NTA>,
            _mm_prefetch::<_MM_HINT_ET0>,
        ];
        for function in all {
            let code = std::slice::from_raw_parts(function as *const u8, 64);
            let found = code.windows(3).find(|code| matches!(code, [0x0f, 0x18 | 0x0d, _]));
            println!("{:?}", found.map(|code| (code[1], code[2] >> 3 & 7)));
        }
    }

    #[allow(deprecated)]
    #[target_feature(enable = "avx2,rdrand,rdseed,xsave")]
    pub unsafe fn rest() {
        let bytes = [3_i8; 64];
        _mm_prefetch::<_MM_HINT_T0>(bytes.as_ptr());
        _mm_prefetch::<_MM_HINT_T1>(bytes.as_ptr().add(1));
        _mm_prefetch::<_MM_HINT_T2>(bytes.as_ptr().add(2));
        _mm_prefetch::<_MM_HINT_NTA>(bytes.as_ptr().add(3));
        _mm_prefetch::<_MM_HINT_ET0>(bytes.as_ptr().add(4));
        // Nothing has to be at the address.
        _mm_prefetch::<_MM_HINT_T0>(std::ptr::null());
        _mm_clflush(bytes.as_ptr().cast());
        _mm_lfence();
        _mm_mfence();
        _mm_sfence();
        println!("{}", bytes.iter().map(|byte| i32::from(*byte)).sum::<i32>());

        println!("{:x}", _xgetbv(0));
        let mut processor = u32::MAX;
        let (first, second, third) = (_rdtsc(), __rdtscp(&mut processor), _rdtsc());
        let (low, high): (u64, u64);
        std::arch::asm!("rdtsc", out("rax") low, out("rdx") high);
        // Both halves are right if hardly any time has passed.
        let hardly = |since: u64| (high << 32 | low) - since < 1 << 40;
        println!("{} {}", first < second && second < third && hardly(first), processor < 1 << 24);

        // The processor may have no number ready, but not each time. That one of these is zero each time is no accident.
        let (mut short, mut int, mut long) = (0, 0, 0);
        let mut found = [0; 6];
        for _ in 0..1000 {
            found[0] += _rdrand16_step(&mut short) * i32::from(short != 0);
            found[1] += _rdrand32_step(&mut int) * i32::from(int >> 16 != 0);
            found[2] += _rdrand64_step(&mut long) * i32::from(long >> 32 != 0);
            found[3] += _rdseed16_step(&mut short) * i32::from(short != 0);
            found[4] += _rdseed32_step(&mut int) * i32::from(int >> 16 != 0);
            found[5] += _rdseed64_step(&mut long) * i32::from(long >> 32 != 0);
        }
        println!("{:?}", found.map(|found| found > 0));

        // How numbers are rounded.
        let before = _mm_getcsr();
        let third = |a: f32| std::hint::black_box(a) / std::hint::black_box(3.0);
        for how in [_MM_ROUND_NEAREST, _MM_ROUND_DOWN, _MM_ROUND_UP, _MM_ROUND_TOWARD_ZERO] {
            _mm_setcsr(before & !_MM_ROUND_MASK | how);
            let (up, down) = (third(1.0), third(-1.0));
            _mm_setcsr(before);
            println!("{:x} {:x}", up.to_bits(), down.to_bits());
        }

        let kept = _mm256_set1_epi32(77);
        _mm256_zeroupper();
        println!("{kept:?}");
        _mm256_zeroall();
        println!("{kept:?}");
    }
}
