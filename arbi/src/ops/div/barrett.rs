use crate::ops::mul::fft::{
    fft_mul_mod_scratch_size, fft_parameters, s_fft_mul_mod,
};
use crate::{Arbi, BitCount, Digit};
use alloc::vec;
use alloc::vec::Vec;

const BITS: BitCount = Digit::BITS as BitCount;

const RECIPROCAL_CUTOFF: usize = 32;
const MODULAR_PRODUCT_CUTOFF: usize = 1000;
pub(crate) const DIVREM_DIVISOR_CUTOFF: usize = 1000;
pub(crate) const DIVREM_QUOTIENT_CUTOFF: usize = 6000;

#[allow(clippy::assertions_on_constants)]
const _: () = assert!(RECIPROCAL_CUTOFF < DIVREM_DIVISOR_CUTOFF);

/// (C, m) where C = A B mod (β^m + 1), 0 <= C <= β^m, m >= min_m, by Algo
/// 2.4 FFTMulMod.
///
/// 0 <= A, B <= β^min_m.
fn mul_mod(
    a: &Arbi,
    b: &Arbi,
    min_m: usize,
    scratch: &mut Vec<Digit>,
) -> (Arbi, usize) {
    #[allow(non_snake_case)]
    let (k, M) = fft_parameters(min_m);
    let m = M << k;
    debug_assert!(m >= min_m);
    debug_assert!(a.size() <= m + 1 && b.size() <= m + 1);
    if a.is_zero() || b.is_zero() {
        return (Arbi::zero(), m);
    }
    let mut c = vec![0 as Digit; m + 1];
    let scratch_size = fft_mul_mod_scratch_size(k, M);
    if scratch.len() < scratch_size {
        scratch.resize(scratch_size, 0);
    }
    s_fft_mul_mod(&mut c, &a.vec, &b.vec, k, M, &mut scratch[..scratch_size]);
    (Arbi::from_digits(c, false), m)
}

/// A mod (β^m + 1) up to some multiple of β^m + 1... (A mod β^m) - (A div β^m).
fn fold_mod(a: &Arbi, m: usize) -> Arbi {
    if a.size() <= m {
        return a.clone();
    }
    let lo = Arbi::from_digits(a.vec[..m].to_vec(), false);
    lo - (a >> (m as BitCount * BITS))
}

/// β^e
fn beta_pow(e: usize) -> Arbi {
    Arbi::one() << (e as BitCount * BITS)
}

/// Algorithm 3.5 ApproximateReciprocal, MCA.
///
/// Input: A = sum_{i=0}^{n-1}a_iβ^i, 0 <= a_i < β, assumed normalized
/// (i.e. β^n / 2 <= A < β^n).
/// Output: X = β^n + sum_0^{n-1} x_i β^i with 0 <= x_i < β.
///
/// Lemma 3.8: A X < β^{2n} < A (X + 2).
pub(crate) fn approximate_reciprocal(
    a: &Arbi,
    scratch: &mut Vec<Digit>,
) -> Arbi {
    let n = a.size();
    debug_assert!(n >= 1 && a.size_bits() == n as BitCount * BITS);

    // (1) if n <= 2 then return ceil(β^{2n} / A) - 1
    // Use reciprocal cutoff instead of 2
    if n <= RECIPROCAL_CUTOFF {
        // ceil(β^{2n} / A) - 1 = floor((β^{2n} - 1) / A)
        return (beta_pow(2 * n) - 1) / a;
    }

    // (2) l <- floor((n - 1) / 2), h <- n - l
    let l = (n - 1) / 2;
    let h = n - l;
    // (3) A_h <- sum_0^{h-1} a_{l+i} β^i
    let a_h = a >> (l as BitCount * BITS);
    // (4) X_h <- ApproximateReciprocal(A_h)
    let mut x_h = approximate_reciprocal(&a_h, scratch);
    // (5) T <- A X_h
    let mut t = if n < MODULAR_PRODUCT_CUTOFF {
        a * &x_h
    } else {
        // "we can replace step 5 ... by the following code"
        // "Compute T = A X_h mod (β^m + 1) using FFTs with length m > n"
        // "T <- T + β^{n+h} + β^{n+h-m}"
        // "while T >= β^{n+h} + 2 β^n do"
        // "T <- T - (β^m + 1)"
        // an integer m in (n, n + h)
        let (t, m) = mul_mod(a, &x_h, n + 1, scratch);
        if m >= n + h {
            a * &x_h
        } else {
            // T <- T + β^{n+h} + β^{n+h-m}
            let mut t = t + beta_pow(n + h) + beta_pow(n + h - m);
            // while T >= β^{n+h} + 2 β^n do
            let bound = beta_pow(n + h) + (beta_pow(n) << 1u32);
            let modulus = beta_pow(m) + 1;
            while t >= bound {
                // T <- T - (β^m + 1)
                t -= &modulus;
            }
            t
        }
    };
    // (6) while T >= β^{n+h} do
    let beta_n_h = beta_pow(n + h);
    while t >= beta_n_h {
        // (7) (X_h, T) <- (X_h - 1, T - A)
        x_h -= 1;
        t -= a;
    }
    // (8) T <- β^{n+h} - T
    let t = beta_n_h - t;
    // (9) T_m <- floor(T β^{-l})
    let t_m = t >> (l as BitCount * BITS);
    // (10) U <- T_m X_h
    let u = t_m * &x_h;
    // (11) return X_h β^l + floor(U β^{l-2h})
    (x_h << (l as BitCount * BITS)) + (u >> ((2 * h - l) as BitCount * BITS))
}

/// A divisor B > 0 together with what Algorithm 2.5 precomputes for it.
///
/// Algorithm 2.5 is stated for β / 2 < B < β and notes that "β might be
/// replaced by any integer, in particular 2^n or β^n". Here it is applied in
/// base β^n to the normalized divisor B 2^e, where n = num_digits(B) and
/// β^n / 2 < B 2^e < β^n.
///
/// Barrett divisor B > 0
/// n = num_digits(B)
/// 2.5 stated for β/2 < B < β, but it is noted that "β might be replaced
/// by any integer, in particular 2^n or β^n".
/// We use base β^n with normalized divisor B 2^e so that
/// β^n / 2 < B 2^e < β^n.
pub(crate) struct BarrettDivisor {
    /// B
    b: Arbi,
    /// n
    n: usize,
    /// e
    e: u32,
    /// I = floor(β^{2n} / (B 2^e))
    i: Arbi,
}

impl BarrettDivisor {
    /// Require B > 0 and not a pow-of-2.
    pub(crate) fn new(b: Arbi, scratch: &mut Vec<Digit>) -> Self {
        debug_assert!(!b.is_zero() && !b.is_negative());
        debug_assert!(b.count_ones() != Some(1), "B is a power of two");
        let n = b.size();
        let e = (n as BitCount * BITS - b.size_bits()) as u32;
        let b_norm = &b << (e as BitCount);

        // (1) I <- floor(β^{2n} / B)
        // X = ApproximateReciprocal(B) has B X < β^{2n} < B (X + 2) ==>
        // I = X or X + 1.
        let mut i = approximate_reciprocal(&b_norm, scratch);
        // rest = β^{2n} - B X, 0 < rest < 2 B
        let rest = if n < MODULAR_PRODUCT_CUTOFF {
            beta_pow(2 * n) - &b_norm * &i
        } else {
            // 2 B < β^{n+1} <= β^m so rest is its value modulo β^m + 1 and
            // β^{2n} = -β^{2n-m} mod (β^m + 1).
            let (t, m) = mul_mod(&b_norm, &i, n + 1, scratch);
            if m >= 2 * n {
                beta_pow(2 * n) - t
            } else {
                let modulus = beta_pow(m) + 1;
                let mut rest = -beta_pow(2 * n - m) - t;
                while rest.is_negative() {
                    rest += &modulus;
                }
                rest
            }
        };
        debug_assert!(!rest.is_negative() && !rest.is_zero());
        debug_assert!(rest < (&b_norm << 1u32));
        if rest >= b_norm {
            i += 1;
        }

        Self { b, n, e, i }
    }

    pub(crate) fn divisor(&self) -> &Arbi {
        &self.b
    }

    /// Algorithm 2.5 BarrettDivRem, MCA, in base β^n on A 2^e and normalized
    /// divisor B 2^e.
    ///
    /// Input: integers A, B with 0 <= A 2^e < β^{2n}. Sufficient condition is
    /// A < β^n B (num_digits(quotient) <= n), as B 2^e < β^n.
    /// Out: quotient Q and remainder R of A divided by B.
    pub(crate) fn divrem(
        &self,
        a: &Arbi,
        scratch: &mut Vec<Digit>,
    ) -> (Arbi, Arbi) {
        debug_assert!(!a.is_negative());
        let n_bits = self.n as BitCount * BITS;
        debug_assert!(a.size_bits() + self.e as BitCount <= 2 * n_bits);
        // (2) Q <- floor(A_1 I / β^n) where A 2^e = A_1 β^n + A_0
        let a_1 = a >> (n_bits - self.e as BitCount);
        let mut q = (a_1 * &self.i) >> n_bits;
        // (3) R <- A - Q B
        // Theorem 2.4.1: "step 5 is performed at most 3 times" and R >= 0.
        let mut r = if self.n < MODULAR_PRODUCT_CUTOFF {
            a - &q * &self.b
        } else {
            // "In the FFT range, this cost might be lowered to 1.5M(n) using
            // the "wrap-around trick""... From Theorem 2.4.1 proof we know
            // R = A − Q B < 4 B < β^{n+1} <= β^m ==>
            // R calculated via its value modulo β^m + 1.
            let (t, m) = mul_mod(&q, &self.b, self.n + 1, scratch);
            let modulus = beta_pow(m) + 1;
            let mut r = fold_mod(a, m) - t;
            while r.is_negative() {
                r += &modulus;
            }
            r
        };
        debug_assert!(!r.is_negative());
        // (4) while R >= B do
        while r >= self.b {
            // (5) (Q, R) <- (Q + 1, R - B)
            q += 1;
            r -= &self.b;
        }
        // (6) return (Q, R)
        (q, r)
    }
}

/// β^{len} R + X w/ X = x (len digits), R >= 0.
fn append_low(r: &Arbi, x: &[Digit]) -> Arbi {
    let mut digits = Vec::with_capacity(x.len() + r.size());
    digits.extend_from_slice(x);
    digits.extend_from_slice(&r.vec);
    Arbi::from_digits(digits, false)
}

/// Q <- floor(A / B), A <- A mod B, where A is in `a` and B in `b`. Returns
/// `false` if this guy did no work (q, a unchanged).
///
/// MSD of B nonzero. `q` should have num_digits(A) - num_digits(B) + 1
pub(crate) fn s_divrem(q: &mut [Digit], a: &mut [Digit], b: &[Digit]) -> bool {
    let len_a = a.iter().rposition(|&digit| digit != 0).map_or(0, |i| i + 1);
    if len_a < b.len() {
        return false;
    }
    match divrem(&a[..len_a], b) {
        Some((quotient, remainder)) => {
            q.fill(0);
            q[..quotient.size()].copy_from_slice(&quotient.vec);
            a.fill(0);
            a[..remainder.size()].copy_from_slice(&remainder.vec);
            true
        }
        None => false,
    }
}

/// Quotient Q and remainder R of A = u divided by B = v. Returns `None` if B
/// is a power of 2 or, for a quotient shorter than B, if the B_1 of
/// [`divrem_short()`] is.
///
/// u, v have nonzero MSDs, num_digits(A) >= num_digits(B).
fn divrem(u: &[Digit], v: &[Digit]) -> Option<(Arbi, Arbi)> {
    let n = v.len();
    let len_a = u.len();
    debug_assert!(len_a >= n && n >= 1);
    debug_assert!(u[len_a - 1] != 0 && v[n - 1] != 0);
    // B >= β^{n-1}, A < β^{len_a} ==> Q < β^m
    let m = len_a - n + 1;
    let mut scratch: Vec<Digit> = Vec::new();

    if m < n {
        return divrem_short(u, v, m, &mut scratch);
    }

    let b = Arbi::from_slice(v, false);
    if b.count_ones() == Some(1) {
        return None;
    }
    let divisor = BarrettDivisor::new(b, &mut scratch);

    // MCA Algo 1.9 UnbalancedDivision with RecursiveDivRem(.,B) steps done by
    // MCA Algo 2.5 BarrettDivRem w/
    // A = A_k β^{kn} + sum_0^{k-1} A_j β^{jn}, num_digits(A_k) = h,
    // n <= h < 2n.
    // A_k < β^{2n-1} <= β^n B and future dividends R β^n + A_j < β^n B since
    // R < B.
    let k = (len_a - n) / n;
    let mut q = vec![0 as Digit; m];
    let a_k = Arbi::from_slice(&u[k * n..], false);
    // Q_k < β^{h-n+1}. If that's smaller next to B, the general division is
    // cheaper than a step of Algorithm 2.5 with its products by n digits.
    let (q_k, mut r) = if 2 * (a_k.size() + 1 - n) < n {
        a_k.divrem(divisor.divisor())
    } else {
        divisor.divrem(&a_k, &mut scratch)
    };
    q[k * n..k * n + q_k.size()].copy_from_slice(&q_k.vec);
    for j in (0..k).rev() {
        let a = append_low(&r, &u[j * n..(j + 1) * n]);
        let (q_j, r_j) = divisor.divrem(&a, &mut scratch);
        q[j * n..j * n + q_j.size()].copy_from_slice(&q_j.vec);
        r = r_j;
    }
    Some((Arbi::from_digits(q, false), r))
}

/// [`divrem()`] for Q < β^m w/ m < n = num_digits(B).
///
/// Let B' = B 2^e be normalized (i.e. β^n / 2 <= B' < β^n), A' = A 2^e, and
/// s = n - m.
///
/// Write A' = A_1 β^s + A_0 and B' = B_1 β^s + B_0 with 0 <= A_0, B_0 < β^s
/// so that β^m / 2 <= B_1 < β^m and A_1 < β^{2m}.
///
/// Let Qhat = floor(A_1 / B_1) and R_1 = A_1 - Qhat B_1.
///
/// Q <= Qhat <= Q + 2:
///     A' / B' < (A_1 + 1) β^s / (B_1 β^s)
///         ==> Q B_1 < A_1 + 1
///         ==> Q <= Qhat.
///     A' / (B_1 β^s) - A' / B' = (A' / B') (B_0 / (B_1 β^s)) < β^m / B_1 <= 2
///         ==> Qhat <= A' / (B_1 β^s) < A' / B' + 2 < Q + 3.
///
/// A' - Qhat B' = R_1 β^s + A_0 - Qhat B_0.
///
/// Lemma 2 from Burnikel and Ziegle, "Fast Recursive Division", w/ k = s, l = m
/// followed by (4)-(6) of their Algorithm 2.
fn divrem_short(
    u: &[Digit],
    v: &[Digit],
    m: usize,
    scratch: &mut Vec<Digit>,
) -> Option<(Arbi, Arbi)> {
    let n = v.len();
    debug_assert!(m >= 1 && m < n);
    let s = n - m;
    let s_bits = s as BitCount * BITS;
    let e = v[n - 1].leading_zeros();

    let b = Arbi::from_slice(v, false) << e;
    let a = Arbi::from_slice(u, false) << e;
    debug_assert!(b.size() == n);

    let b_1 = Arbi::from_slice(&b.vec[s..], false);
    if b_1.count_ones() == Some(1) {
        return None;
    }
    // num_digits(A') >= n > s
    let a_1 = Arbi::from_slice(&a.vec[s..], false);
    let a_0 = Arbi::from_slice(&a.vec[..s], false);
    let b_0 = Arbi::from_slice(&b.vec[..s], false);

    let divisor = BarrettDivisor::new(b_1, scratch);
    let (mut q, r_1) = divisor.divrem(&a_1, scratch);
    let mut r = (r_1 << s_bits) + a_0 - &q * b_0;
    while r.is_negative() {
        r += &b;
        q -= 1;
    }
    Some((q, r >> e))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::test::{get_seedable_rng, Distribution, Uniform};
    use crate::{DDigit, Pow};

    fn random_arbi(rng: &mut impl rand::Rng, digits: usize) -> Arbi {
        let die = Uniform::new_inclusive(Digit::MIN, Digit::MAX);
        let mut x = Arbi::zero();
        for _ in 0..digits {
            x <<= BITS;
            x += die.sample(rng);
        }
        x
    }

    fn assert_lemma_3_8(a: &Arbi) {
        let n = a.size();
        let x = approximate_reciprocal(a, &mut Vec::new());
        let beta_2n = beta_pow(2 * n);
        assert!(a * &x < beta_2n, "n = {}", n);
        assert!(beta_2n < a * (&x + 1) + a, "n = {}", n);
        assert_eq!(x.size_bits(), n as BitCount * BITS + 1);
    }

    #[test]
    fn approximate_reciprocal_satisfies_lemma_3_8() {
        let (mut rng, _) = get_seedable_rng();
        let top = Arbi::one() << (BITS - 1);
        for n in (1..150).chain([255, 256, 257, 731, 999, 1000, 1001, 2417]) {
            for _ in 0..3 {
                let mut a = random_arbi(&mut rng, n);
                a |= &top << ((n - 1) as BitCount * BITS);
                assert_lemma_3_8(&a);
            }
            assert_lemma_3_8(&(&top << ((n - 1) as BitCount * BITS)));
            assert_lemma_3_8(&(beta_pow(n) - 1));
            assert_lemma_3_8(&((&top << ((n - 1) as BitCount * BITS)) + 1));
        }
    }

    fn assert_divrem(d: &BarrettDivisor, a: &Arbi) {
        let (q, r) = d.divrem(a, &mut Vec::new());
        let (q_expected, r_expected) = a.divrem(d.divisor());
        assert_eq!(q, q_expected);
        assert_eq!(r, r_expected);
    }

    #[test]
    fn barrett_divrem_matches_divrem() {
        let (mut rng, _) = get_seedable_rng();
        for n in (1..90).chain([200, 513, 999, 1000, 1277, 2311]) {
            let mut b = random_arbi(&mut rng, n) | Arbi::from(1);
            b >>= (n % 7) as BitCount;
            if b.size_bits() < 2 {
                b = Arbi::from(3);
            }
            let b_minus_1: Arbi = &b - 1;
            if (&b & &b_minus_1) == 0 {
                b += 1;
            }
            let d = BarrettDivisor::new(b.clone(), &mut Vec::new());
            let limit = &b << (b.size() as BitCount * BITS);
            assert_divrem(&d, &Arbi::zero());
            assert_divrem(&d, &(&b - 1));
            assert_divrem(&d, &b);
            assert_divrem(&d, &(&limit - 1));
            for len in [1, n / 2 + 1, n, n + 1, 2 * n] {
                for _ in 0..3 {
                    let a = random_arbi(&mut rng, len);
                    if a < limit {
                        assert_divrem(&d, &a);
                    }
                }
            }
        }
    }

    #[test]
    fn barrett_divrem_by_powers_of_small_bases() {
        for (base, k) in [
            (10u32, 683usize),
            (3, 1999),
            (36, 411),
            (7, 64),
            (10, 40000),
        ] {
            let b = Arbi::from(base).pow(k);
            let d = BarrettDivisor::new(b.clone(), &mut Vec::new());
            let two_k = Arbi::from(base).pow(2 * k);
            assert_divrem(&d, &(&two_k - 1));
            assert_divrem(&d, &(&two_k / 3));
            assert_divrem(&d, &(&b * &b - &b));
        }
    }

    /// num_digits(A) >= num_digits(B)
    fn assert_slice_divrem(a: &Arbi, b: &Arbi) {
        let (q_expected, r_expected) = a.divrem(b);
        match divrem(&a.vec, &b.vec) {
            Some((q, r)) => {
                assert_eq!(q, q_expected);
                assert_eq!(r, r_expected);
            }
            None => {
                let n = b.size();
                let m = a.size() - n + 1;
                let top = if m < n {
                    let e = b.vec[n - 1].leading_zeros();
                    (b << e) >> ((n - m) as BitCount * BITS)
                } else {
                    b.clone()
                };
                assert_eq!(top.count_ones(), Some(1));
            }
        }

        let m = a.size() - b.size();
        let mut q = vec![7 as Digit; m + 2];
        let mut rem: Vec<Digit> = a.vec.to_vec();
        rem.push(0);
        if s_divrem(&mut q, &mut rem, &b.vec) {
            assert_eq!(Arbi::from_digits(q, false), q_expected);
            assert_eq!(Arbi::from_digits(rem, false), r_expected);
        } else {
            assert!(q.iter().all(|&digit| digit == 7));
            assert_eq!(Arbi::from_digits(rem, false), *a);
        }
    }

    #[test]
    fn slice_divrem_matches_divrem() {
        let (mut rng, _) = get_seedable_rng();
        let sizes = (1..12).chain([31, 32, 33, 40, 64, 65, 97]);
        for n in sizes {
            let quotient_sizes =
                [1, 2, n / 2, n - 1, n, n + 1, 2 * n - 1, 2 * n, 2 * n + 1]
                    .into_iter()
                    .chain([3 * n, 3 * n + 1, 5 * n + n / 2]);
            for m in quotient_sizes {
                if m == 0 {
                    continue;
                }
                for case in 0..6 {
                    let mut b = random_arbi(&mut rng, n);
                    b |= beta_pow(n - 1);
                    match case {
                        // Normalized
                        1 => b |= beta_pow(n) >> 1u32,
                        // B_0 = β^s - 1
                        2 => b |= beta_pow(n.saturating_sub(m)) - 1,
                        // pow-of-2 or pow-of-2 plus 1
                        3 => b = beta_pow(n) >> 1u32,
                        4 => b = (beta_pow(n) >> 3u32) + 1,
                        _ => {}
                    }
                    let q = random_arbi(&mut rng, m) | beta_pow(m - 1);
                    let product = &q * &b;
                    for a in [
                        &product + random_arbi(&mut rng, n - 1),
                        &product - 1,
                        product,
                        (&b << (m as BitCount * BITS)) - 1,
                        beta_pow(n + m - 1) - 1,
                        beta_pow(n + m - 1),
                        b.clone(),
                    ] {
                        if a.size() >= n {
                            assert_slice_divrem(&a, &b);
                        }
                    }
                }
            }
        }
    }

    /// (A, B, Q, R) with A = Q B + R, 0 <= R < B, B of n digits and Q of m
    /// or m + 1.
    fn dividend_from_parts(
        rng: &mut impl rand::Rng,
        n: usize,
        m: usize,
    ) -> (Arbi, Arbi, Arbi, Arbi) {
        let mut b = random_arbi(rng, n) | beta_pow(n - 1);
        b >>= 5u32;
        let mut q = random_arbi(rng, m) | beta_pow(m - 1);
        q <<= 5u32;
        let r = random_arbi(rng, n - 1);
        (&q * &b + &r, b, q, r)
    }

    #[test]
    fn divrem_at_and_above_cutoffs() {
        let (mut rng, _) = get_seedable_rng();
        let (n, m) = (DIVREM_DIVISOR_CUTOFF, DIVREM_QUOTIENT_CUTOFF);
        for (n, m) in [(n, m), (n - 1, m), (n, m - 1), (m + 3, m), (2 * m, m)] {
            let (a, b, q, r) = dividend_from_parts(&mut rng, n, m);
            assert_eq!(a.divrem(&b), (q.clone(), r.clone()), "{} {}", n, m);
            assert_eq!(&a / &b, q);
            assert_eq!(&a % &b, r);
            assert_eq!((-&a).divrem(&b), (-&q, -&r));
            let mut x = a.clone();
            x /= &b;
            assert_eq!(x, q);
            let mut x = a;
            x %= &b;
            assert_eq!(x, r);
        }
    }

    #[test]
    fn divrem_top_block_above_cutoffs() {
        let (mut rng, _) = get_seedable_rng();
        let (n, m) = (DIVREM_DIVISOR_CUTOFF, DIVREM_QUOTIENT_CUTOFF);
        // Top block by Algorithm 2.5, then top block by a general division
        // that is itself above the cutoffs.
        for (n, m) in [(n, m + 6 * n / 10), (2 * m + n, 3 * m + n + 200)] {
            let (a, b, q, r) = dividend_from_parts(&mut rng, n, m);
            assert_eq!(a.divrem(&b), (q, r), "{} {}", n, m);
        }
    }

    #[test]
    fn theorem_2_4_tight_example_shape() {
        let half = Arbi::from(1 as DDigit) << (3 * BITS - 1);
        let divisors: [Arbi; 2] = [&half + 1, beta_pow(3) - 1];
        for b in divisors {
            let d = BarrettDivisor::new(b.clone(), &mut Vec::new());
            let limit = &b << (3 * BITS);
            assert_divrem(&d, &(&limit - 1));
            assert_divrem(&d, &(&limit - &b));
            assert_divrem(&d, &(&b * 2 - 1));
        }
    }
}
