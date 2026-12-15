use crate::ops::add::impls::{s_dec, s_iadd, s_isub, s_isub_digit};
use crate::ops::div::divrem_scratch_size;
use crate::ops::div::impls::s_divrem;
use crate::ops::mul::square::s_square;
use crate::ops::mul::square_scratch_size;
use crate::ops::shl::impls::{s_ishl, s_shl};
use crate::ops::shr::impls::{s_ishr, s_shr};
use crate::Assign;
use crate::{Arbi, Digit};
use alloc::vec;
use alloc::vec::Vec;

/// Algorithm 1.13 SqrtInt, MCA. Step 1 permits any value u >= floor(sqrt(m)).
/// Input: integer m >= 1
/// Output: s = floor(sqrt(m))
fn isqrt_u64(m: u64) -> u64 {
    if m == 0 {
        return 0;
    }
    let num_bits = u64::BITS - m.leading_zeros();
    // 1: Set u to any value >= floor(sqrt(m)). Here, u <- 2^ceil(num_bits / 2)
    let mut u: u64 = 1 << ((num_bits + 1) / 2);
    // 2: repeat
    loop {
        // 3: s <- u
        let s = u;
        // 4: t <- s + floor(m / s)
        let t = s + m / s;
        // 5: u <- floor(t / 2)
        u = t >> 1;
        // 6: until u >= s
        if u >= s {
            // 7: return s
            return s;
        }
    }
}

/// Return `(s, r)` such that `s^2 <= m = s^2 + r < (s + 1)^2`.
///
/// Algorithm 1.12 SqrtRem, MCA, using `β = 2` and `isqrt_u64()` as
/// `BasecaseSqrtRem`.
fn sqrtrem_u128(m: u128) -> (u64, u128) {
    if m >> u64::BITS == 0 {
        let s = isqrt_u64(m as u64);
        return (s, m - (s as u128) * (s as u128));
    }
    // l <- floor((num_bits - 1) / 4). 65 <= num_bits <= 128 ==> 16 <= l <= 31.
    let num_bits = u128::BITS - m.leading_zeros();
    let l = (num_bits - 1) / 4;
    // write m = a_3 2^(3l) + a_2 2^(2l) + a_1 2^l + a_0, with
    // 0 <= a_2, a_1, a_0 < 2^l
    let mask = (1_u128 << l) - 1;
    let (a1, a0) = ((m >> l) & mask, m & mask);
    // (s', r') <- SqrtRem(a_3 2^l + a_2). Arg has num_bits - 2l <= 66 bits,
    // ==> s' < 2^33, r' <= 2s'.
    let (sp, rp) = sqrtrem_u128(m >> (2 * l));
    let sp = sp as u128;
    // (q, u) <- DivRem(r' 2^l + a_1, 2s')
    let (dividend, divisor) = ((rp << l) + a1, 2 * sp);
    let (q, u) = (dividend / divisor, dividend % divisor);
    // s <- s' 2^l + q
    let mut s = (sp << l) + q;
    // r <- u 2^l + a_0 - q^2
    let mut r = ((u << l) + a0) as i128 - (q * q) as i128;
    // if r < 0 then
    if r < 0 {
        // r <- r + 2s - 1
        r += 2 * s as i128 - 1;
        // s <- s - 1
        s -= 1;
    }
    // return (s, r)
    (s as u64, r as u128)
}

/// Number of digits for `sqrtrem_normalized()`'s scratch space given argument
/// `s` with `k` digits.
fn sqrtrem_scratch_size(k: usize) -> usize {
    if k == 1 {
        return 0;
    }
    let h = k / 2;
    let t = k - h;
    let division = if t >= 2 {
        divrem_scratch_size(t, h + 1)
    } else {
        0
    };
    let this = (k + 1) + (h + 2) + division.max(square_scratch_size(h));
    this.max(sqrtrem_scratch_size(t))
}

/// See Paul Zimmermann. Karatsuba Square Root. [Research Report] RR-3805,
/// INRIA. 1999, pp.8. ⟨inria-00072854⟩
///
/// ```text
/// Algorithm SqrtRem(n = a_3 b^3 + a_2 b^2 + a_1 b + a_0)
/// Input: 0 <= a_i < b with a_3 >= b/4
/// Output: (s, r) such that s^2 <= n = s^2 + r < (s + 1)^2
///     (s', r') <- SqrtRem(a_3 b + a_2)
///     (q, u) <- DivRem(r' b + a_1, 2s')
///     s <- s' b + q
///     r <- u b + a_0 - q^2
///     if r < 0 then
///         r <- r + 2s - 1
///         s <- s - 1
///     return (s, r)
/// ```
///
/// "Implementation details" section of the report states "If one looks at the
/// proof, the only assumptions used are a_0 < b, a_1 < b and
/// a_3 b + a_2 >= b^2 / 4, the latter ensuring that s' >= b / 2. Therefore the
/// algorithm is valid in the general case too, taking as base b the largest
/// power of the machine word base such that the input number n is greater
/// or equal to b^4 / 4. The only remaining constraints are that n uses an even
/// number of machine words, and the most significant one has one of its two
/// most significant bits set. This ensures that all divisors s' are normalized,
/// i.e. their most significant bit is set."
///
/// Input: `n` has `2k` digits (with one of two MSBs of MSD set), `s` has `k`
/// digits, `scratch` `sqrtrem_scratch_size(k)` digits.
/// Output: The `k` LSDs of `n` hold the `k` LSDs of `r`. `r_k` is returned
/// (will be 0 or 1). `s` mutated inplace with the integer squareroot as output.
///
/// Note, we made our input have an even number of digits (2k) with one of two
/// MSBs of MSD set. Thus (for machine word or digit base β)
///      b = β^floor(k / 2).
///
/// Define h := floor(k / 2).
fn sqrtrem_normalized(
    n: &mut [Digit],
    s: &mut [Digit],
    scratch: &mut [Digit],
) -> Digit {
    let k = s.len();

    debug_assert_eq!(n.len(), 2 * k);
    debug_assert!(n[2 * k - 1] >> (Digit::BITS - 2) != 0);

    if k == 1 {
        let n_value = (n[1] as u128) << Digit::BITS | n[0] as u128;
        let (s_value, r_value) = sqrtrem_u128(n_value);
        s[0] = s_value as Digit;
        n[0] = r_value as Digit;
        return (r_value >> Digit::BITS) as Digit;
    }

    // b = β^h. a_0 = n[..h], a_1 = n[h..2h], a_3 b + a_2 = n[2h..], 2t digits.
    let h = k / 2;
    let t = k - h;

    /* (s', r') <- SqrtRem(a_3 b + a_2) */
    // s' is s[h..], r' is n[2h..2h + t], r'_t above it
    let rp_t = sqrtrem_normalized(&mut n[2 * h..], &mut s[h..], scratch);

    /* (q, u) <- DivRem(r' b + a_1, 2s') */
    let (half, rest) = scratch.split_at_mut(k + 1);
    let (q, rest) = rest.split_at_mut(h + 2);
    let n_mod_2 = n[h] & 1;
    s_shr(&mut half[..k], &n[h..h + k], 1);
    half[k - 1] |= rp_t << (Digit::BITS - 1);
    half[k] = 0;
    if t >= 2 {
        s_divrem(q, half, &s[h..], rest);
    } else {
        // k = 2, two digits by one digit
        let dividend = (half[1] as u128) << Digit::BITS | half[0] as u128;
        let divisor = s[1] as u128;
        let quotient = dividend / divisor;
        q[0] = quotient as Digit;
        q[1] = (quotient >> Digit::BITS) as Digit;
        q[2] = 0;
        half[0] = (dividend % divisor) as Digit;
    }
    debug_assert_eq!(q[h + 1], 0);
    debug_assert!(q[h] <= 1);

    // Division above was floor(N / 2) by s', N = r' b + a_1, remainder u' in
    // half[..t] ==> u = 2u' + (N mod 2).
    // r is n[..k] with r_k above it. a_0 already in n[..h], u to n[h..k].
    let mut r_k = s_shl(&mut n[h..k], &half[..t], 1) as i32;
    n[h] |= n_mod_2;

    // q <= b (report, p. 4). q = b needs h + 1 digits. Use (q - 1, u + 2s'),
    // N = 2s' q + u still holds.
    if q[h] != 0 {
        debug_assert!(q[..h].iter().all(|&digit| digit == 0));
        q[..h].fill(Digit::MAX);
        r_k += s_iadd(&mut n[h..k], &s[h..]) as i32;
        r_k += s_iadd(&mut n[h..k], &s[h..]) as i32;
    }

    /* s <- s' b + q */
    s[..h].copy_from_slice(&q[..h]);

    /* r <- u b + a_0 - q^2 */
    let q_squared = &mut half[..2 * h];
    s_square(q_squared, &s[..h], rest);
    r_k -= s_isub(&mut n[..k], q_squared) as i32;

    /* if r < 0 then */
    if r_k < 0 {
        /* r <- r + 2s - 1 */
        r_k += s_iadd(&mut n[..k], s) as i32;
        r_k += s_iadd(&mut n[..k], s) as i32;
        r_k -= s_isub_digit(&mut n[..k], 1) as i32;
        /* s <- s - 1 */
        let borrow = s_dec(s);
        debug_assert!(!borrow);
    }

    /* return (s, r) */
    debug_assert!(r_k == 0 || r_k == 1);
    r_k as Digit
}

/// Return `floor(sqrt(m))` (digit representation of it). `m` expected to have
/// a nonzero MSD.
fn isqrt_digits(m: &[Digit]) -> Vec<Digit> {
    // Even number of digits, 2k, and shift leaving one of the two MSBs
    // set.
    let pad = m.len() % 2;
    let k = (m.len() + pad) / 2;
    let lz = m[m.len() - 1].leading_zeros();
    let shift = lz - lz % 2;

    let mut work = vec![0; 2 * k + sqrtrem_scratch_size(k)];
    let (n, scratch) = work.split_at_mut(2 * k);
    n[pad..].copy_from_slice(m);
    if shift > 0 {
        let carry = s_ishl(&mut n[pad..], shift);
        debug_assert_eq!(carry, 0);
    }

    let mut s = vec![0; k];
    sqrtrem_normalized(n, &mut s, scratch);

    let e = (pad as u32 * Digit::BITS + shift) / 2;
    if e > 0 {
        s_ishr(&mut s, e);
    }
    debug_assert!(s[k - 1] != 0);
    s
}

impl Arbi {
    /// Returns the square root of the number, rounded down.
    ///
    /// # Panics
    /// Panics if `self` is negative.
    pub fn isqrt(mut self) -> Self {
        self.isqrt_mut();
        self
    }

    /// Returns the square root of the number, rounded down.
    ///
    /// # Panics
    /// Panics if `self` is negative.
    pub fn isqrt_ref(&self) -> Self {
        if self.is_negative() {
            panic!("argument of integer square root cannot be negative");
        }
        if let Some(small) = self.checked_to_u128() {
            return Arbi::from(sqrtrem_u128(small).0);
        }
        Arbi {
            vec: isqrt_digits(&self.vec),
            neg: false,
        }
    }

    /// Replaces `self` with its square root, rounded down.
    ///
    /// # Panics
    /// Panics if `self` is negative.
    pub fn isqrt_mut(&mut self) {
        if self.is_negative() {
            panic!("argument of integer square root cannot be negative");
        }

        if self.is_zero() {
            return;
        }

        if let Some(small) = self.checked_to_u128() {
            self.assign(sqrtrem_u128(small).0);
        } else {
            self.vec = isqrt_digits(&self.vec);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{isqrt_u64, sqrtrem_u128};
    use crate::uints::UnsignedUtilities;
    use crate::util::qdigit::get_uniform_qdigit_die;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::{Arbi, DDigit, Digit, QDigit};

    /// Algorithm 1.13 SqrtInt of Brent and Zimmermann
    fn sqrt_int(m: &Arbi) -> Arbi {
        let mut u = Arbi::one() << ((m.size_bits() + 1) >> 1);
        loop {
            let s = u;
            u = (&s + m / &s) >> 1_u32;
            if u >= s {
                return s;
            }
        }
    }

    /// ```text
    /// cargo test --release --features "std,rand" -p arbi isqrt::tests::compare_with_previous -- --ignored --nocapture
    /// ```
    #[test]
    #[ignore]
    fn compare_with_previous() {
        extern crate std;
        use crate::util::test::random_arbi;
        use std::println;
        use std::time::Instant;

        fn nanos<F: FnMut() -> Arbi>(mut f: F) -> f64 {
            let mut sink = 0;
            let mut reps = 1_u32;
            loop {
                let begin = Instant::now();
                for _ in 0..reps {
                    sink ^= f().size();
                }
                let elapsed = begin.elapsed().as_secs_f64();
                if elapsed > 0.02 {
                    let best = (0..5)
                        .map(|_| {
                            let begin = Instant::now();
                            for _ in 0..reps {
                                sink ^= f().size();
                            }
                            begin.elapsed().as_secs_f64()
                        })
                        .fold(elapsed, f64::min);
                    assert_ne!(sink, usize::MAX);
                    return best / reps as f64 * 1e9;
                }
                reps *= 2;
            }
        }

        println!(
            "{:>8}{:>14}{:>14}{:>9}",
            "bits", "previous ns", "now ns", "ratio"
        );
        for bits in [
            16, 32, 48, 64, 65, 96, 128, 129, 160, 192, 256, 320, 384, 512,
            768, 1024, 2048, 4096, 16384, 65536, 262144, 1048576,
        ] {
            let m = random_arbi(bits);
            let previous = nanos(|| match m.checked_to_u128() {
                Some(small) => Arbi::from(small.isqrt_()),
                None => sqrt_int(&m),
            });
            let now = nanos(|| m.isqrt_ref());
            println!(
                "{:>8}{:>14.0}{:>14.0}{:>9.2}",
                m.size_bits(),
                previous,
                now,
                previous / now
            );
        }
    }

    fn assert_isqrt(m: &Arbi, s: &Arbi) {
        assert!(!s.is_negative());
        assert!(s * s <= *m, "m = {}, s = {}", m, s);
        let sp = s + 1_u32;
        assert!(&sp * &sp > *m, "m = {}, s = {}", m, s);
    }

    #[test]
    fn primitive_u64() {
        let (mut rng, _) = get_seedable_rng();
        let check = |m: u64| assert_eq!(isqrt_u64(m), m.isqrt_(), "m = {}", m);
        for m in 0..=u16::MAX as u64 {
            check(m);
        }
        for bits in 1..=u64::BITS {
            let die = get_uniform_die(0, u64::MAX >> (u64::BITS - bits));
            for _ in 0..2000 {
                check(die.sample(&mut rng));
            }
            check(u64::MAX >> (u64::BITS - bits));
        }
        // Around perfect squares
        let die = get_uniform_die(1, u32::MAX as u64);
        for _ in 0..20000 {
            let x = die.sample(&mut rng);
            check(x * x - 1);
            check(x * x);
            check(x * x + 1);
        }
    }

    #[test]
    fn primitive_u128() {
        let (mut rng, _) = get_seedable_rng();
        let check = |m: u128| {
            let (s, r) = sqrtrem_u128(m);
            let s = s as u128;
            assert_eq!(s * s + r, m, "m = {}", m);
            assert!(r <= 2 * s, "m = {}", m);
        };
        for bits in 1..=u128::BITS {
            let die = get_uniform_die(0, u128::MAX >> (u128::BITS - bits));
            for _ in 0..2000 {
                check(die.sample(&mut rng));
            }
            check(u128::MAX >> (u128::BITS - bits));
            check(1 << (bits - 1));
        }
        // Around perfect squares
        let die = get_uniform_die(1, u64::MAX as u128);
        for _ in 0..20000 {
            let x = die.sample(&mut rng);
            check(x * x - 1);
            check(x * x);
            if x < u64::MAX as u128 {
                check(x * x + 2 * x);
                check(x * x + 2 * x + 1);
            }
        }
    }

    #[test]
    fn all_bit_lengths() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(Digit::MIN, Digit::MAX);
        for bits in 1..=1500_u32 {
            for _ in 0..4 {
                let mut m = Arbi::one();
                while m.size_bits() < bits as crate::BitCount {
                    m <<= Digit::BITS;
                    m += die.sample(&mut rng);
                }
                m >>= m.size_bits() - bits as crate::BitCount;
                assert_isqrt(&m, &m.isqrt_ref());

                // Around perfect square
                let x = m;
                let square = &x * &x;
                assert_eq!(square.isqrt_ref(), x);
                assert_eq!((&square - 1_u32).isqrt(), &x - 1_u32);
                assert_eq!((&square + 1_u32).isqrt(), x);
                let next = &square + &x + &x;
                assert_eq!(next.isqrt_ref(), x);
                assert_eq!((next + 1_u32).isqrt(), &x + 1_u32);
            }
        }
    }

    #[test]
    fn large() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(Digit::MIN, Digit::MAX);
        for digits in [100, 257, 1000, 3000] {
            let mut m = Arbi::zero();
            for _ in 0..digits {
                m <<= Digit::BITS;
                m += die.sample(&mut rng);
            }
            assert_isqrt(&m, &m.isqrt_ref());
            assert_eq!(m.isqrt_ref(), sqrt_int(&m));
            let ones = (Arbi::one() << (digits * Digit::BITS)) - 1_u32;
            assert_isqrt(&ones, &ones.isqrt_ref());
        }
    }

    #[test]
    fn fft_squaring_size() {
        use crate::ops::mul::MUL_SQUARE_FFT_CUTOFF;
        use crate::util::test::random_arbi;
        let digits = 4 * (MUL_SQUARE_FFT_CUTOFF + 2) + 1;
        let m = random_arbi(digits * Digit::BITS as usize);
        assert_isqrt(&m, &m.isqrt_ref());
        let ones = (Arbi::one() << (digits * Digit::BITS as usize)) - 1_u32;
        assert_isqrt(&ones, &ones.isqrt_ref());
    }

    #[test]
    fn around_powers_of_two() {
        for e in 1..=2100_u32 {
            let power = Arbi::one() << e;
            for m in [&power - 1_u32, power.clone(), &power + 1_u32] {
                let s = m.isqrt_ref();
                assert_isqrt(&m, &s);
                let mut in_place = m.clone();
                in_place.isqrt_mut();
                assert_eq!(in_place, s);
            }
        }
    }

    #[test]
    fn test_isqrt_basic() {
        for i in 0..11000u32 {
            assert_eq!(Arbi::from(i).isqrt(), i.isqrt_());
        }
    }

    #[test]
    #[should_panic = "argument of integer square root cannot be negative"]
    fn test_isqrt_negative() {
        let val = Arbi::from(-1);
        val.isqrt();
    }

    #[test]
    #[should_panic = "argument of integer square root cannot be negative"]
    fn test_isqrt_ref_negative() {
        let val = Arbi::from(-1);
        val.isqrt_ref();
    }

    #[test]
    fn test_digit_boundaries() {
        let dmax = Digit::MAX;
        let dmaxp1 = dmax as DDigit + 1;
        let ddmax = DDigit::MAX;
        let ddmaxp1 = QDigit::from(ddmax) + QDigit::from(1u8);

        assert_eq!(Arbi::from(dmax).isqrt(), dmax.isqrt_());
        assert_eq!(Arbi::from(dmaxp1).isqrt(), dmaxp1.isqrt_());
        assert_eq!(Arbi::from(ddmax).isqrt(), ddmax.isqrt_());
        assert_eq!(Arbi::from(ddmaxp1).isqrt(), ddmaxp1.isqrt_());
    }

    #[test]
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die_digit = get_uniform_die(Digit::MIN, Digit::MAX);
        let die_ddigit = get_uniform_die(Digit::MAX as DDigit + 1, DDigit::MAX);
        let die_qdigit = get_uniform_qdigit_die(
            QDigit::from(DDigit::MAX) + QDigit::from(1u8),
            QDigit::MAX,
        );

        for _ in 0..i16::MAX {
            let r = die_digit.sample(&mut rng);
            let a = Arbi::from(r);
            assert_eq!(a.isqrt(), r.isqrt_());

            let r = die_ddigit.sample(&mut rng);
            let a = Arbi::from(r);
            assert_eq!(a.isqrt(), r.isqrt_());

            let r = die_qdigit.sample(&mut rng);
            let a = Arbi::from(r);
            assert_eq!(a.isqrt(), r.isqrt_());
        }
    }

    #[test]
    fn test_large() {
        let cases = [
            (
                "765897785077764057608430480697850143361",
                27674858356959373200u128,
            ),
            (
                "766547856473138565884960566918156275607",
                27686600666624614822u128,
            ),
            (
                "999875546082047415934405945671979461267",
                31620808751232904162u128
            ),
            (
                "115792089237316195423570985008687907852589419931798687112530834793049593217025",
                340282366920938463463374607431768211455u128
            ),
        ];

        for case in cases {
            let mut n = Arbi::from_str_radix(case.0, 10).unwrap();
            n.isqrt_mut();

            assert_eq!(n, case.1);
        }
    }
}
