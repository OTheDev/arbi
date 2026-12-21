use crate::digits::{DigitBuf, Digits};
use crate::ops::add::impls::s_as_ddigit;
use crate::ops::div::barrett;
use crate::ops::div::divrem_scratch_size;
use crate::ops::div::impls::s_divrem;
use crate::ops::shl::impls::{s_ishl, s_shl};
use crate::ops::shr::impls::s_ishr;
use crate::util::to_digits::{length_digits, ToDigits};
use crate::util::ArbiLikeView;
use crate::{Arbi, BitCount, DDigit, Digit};
use alloc::vec;
use alloc::vec::Vec;
use core::ops::{Div, DivAssign, Rem, RemAssign};

/// Small normalized divisor copies can live on the stack
const DIV_STACK_DIGITS: usize = 48;

/// v_0 <- floor((2^19 - 3 2^8)/d_9) from step (5) of RECIPROCAL_WORD(d),
/// Algorithm 2 of Moller and Granlund.
///
/// Index d_9 - 2^8 gives the needed v_0.
///
/// Since d is normalized, 2^8 <= d_9 < 2^9 ==> top 9 bits of d can only be
/// 1 << 8 different values.
/// Since d_9 >= 2^8, v_0 <= (2^19 - 3 2^8) / 2^8 = 2045 <= u16::MAX.
#[cfg(target_pointer_width = "64")]
const V0_TABLE: [u16; 1 << 8] = {
    let mut table = [0; 1 << 8];
    let mut d9 = 1 << 8;
    while d9 < 1 << 9 {
        table[d9 - (1 << 8)] = (((1 << 19) - 3 * (1 << 8)) / d9) as u16;
        d9 += 1;
    }
    table
};

#[derive(Clone, Copy)]
pub(crate) enum Rounding {
    Trunc,
    Floor,
    Ceil,
    Euclid,
}

impl Rounding {
    /// If |Q| = floor(|N| / |D|) + 1 instead of floor(|N| / |D|).
    #[inline]
    fn rounds_magnitude_up(self, n_is_neg: bool, d_is_neg: bool) -> bool {
        match self {
            Self::Trunc => false,
            Self::Floor => n_is_neg != d_is_neg,
            Self::Ceil => n_is_neg == d_is_neg,
            Self::Euclid => n_is_neg,
        }
    }
}

impl Arbi {
    /// (Q, r) <- DIV_NBY1(U, d) from Moller and Granlund, "Improved division by
    /// invariant integers".
    /// In: U = <u_{n-1} ... u_0>, B/2 <= d < B (i.e. d normalized)
    /// Out: Q = <q_{n-1} ... q_0>
    /// (1) v <- RECIPROCAL_WORD(d)
    /// (2) r <- 0
    /// (3) for j = n - 1, ..., 0
    /// (4)     (q_j, r) <- DIV2BY1(<r, u_j>, d, v)
    /// (5) return Q, r
    ///
    /// "To also handle unnormalised divisors, we select a shift count k such
    ///  that B/2 <= 2^k d < B. [The algorithm] can then be applied to the
    ///  shifted operands 2^k U and 2^k d. The quotient is unchanged by this
    ///  transformation, while the resulting remainder has to be shifted k bits
    ///  right at the end. Shifting of U can be done on the fly in the main
    ///  loop."
    ///
    /// This function expects n >= 1, 0 < d < B, q.len() = n if q not `None`
    /// (else Q not stored).
    pub(crate) fn div_n_by_1(
        mut q: Option<&mut [Digit]>,
        u: &[Digit],
        d: Digit,
    ) -> Digit {
        let n = u.len();
        let k = d.leading_zeros();
        let d = d << k;
        // (1) v <- RECIPROCAL_WORD(d)
        let v = Self::reciprocal_word(d);
        let mut r: Digit;
        if k == 0 {
            /* d normalized */
            // (2) r <- 0
            r = 0;
            // (3) for j = n - 1, ..., 0
            for j in (0..n).rev() {
                // (4) (q_j, r) <- DIV2BY1(<r, u_j>, d, v)
                let (q_j, r_j) = Self::div_2_by_1(r, u[j], d, v);
                if let Some(q) = q.as_deref_mut() {
                    q[j] = q_j;
                }
                r = r_j;
            }
        } else {
            /* d not normalized, apply algorithm to shifted operand 2^k U,
            2^k d */
            let compl_k = Digit::BITS - k;
            r = u[n - 1] >> compl_k;
            // (3) for j = n - 1, ..., 0
            for j in (0..n).rev() {
                // (2^k U)[j]
                let u_j = if j == 0 {
                    u[0] << k
                } else {
                    (u[j] << k) | (u[j - 1] >> compl_k)
                };
                // (4) (q_j, r) <- DIV2BY1(<r, u_j>, d, v)
                let (q_j, r_j) = Self::div_2_by_1(r, u_j, d, v);
                if let Some(q) = q.as_deref_mut() {
                    q[j] = q_j;
                }
                r = r_j;
            }
            r >>= k;
        }
        // (5) return Q, r
        r
    }

    /// Assumes q has u.len() digits
    fn ddiv_algo_single(q: &mut Self, r: &mut Self, u: &[Digit], v: &[Digit]) {
        let rem = Self::div_n_by_1(Some(&mut q.vec), u, v[0]);
        r.assign_magnitude_ddigit(rem as DDigit);
        q.trim();
    }

    #[allow(dead_code)]
    fn div_algo_single(q: &mut Self, r: &mut Self, u: &Self, v: &Self) {
        Self::ddiv_algo_single(q, r, &u.vec, &v.vec);
    }

    /// NOTE: Assumes space and size have already been set for q and r.
    #[allow(dead_code)]
    fn div_algo_digit(q: &mut Self, u: &Self, v: Digit) -> Digit {
        let mut rem: DDigit = 0;
        for j in (0..u.vec.len()).rev() {
            let temp: DDigit = (rem << Digit::BITS) | u.vec[j] as DDigit; // rem * Arbi::BASE + u[j]
            q.vec[j] = (temp / v as DDigit) as Digit;
            rem = temp % v as DDigit;
        }
        q.trim();
        rem as Digit
    }

    pub(crate) fn div_algo_digit_inplace(q: &mut Self, v: Digit) -> Digit {
        let mut rem: DDigit = 0;
        for j in (0..q.vec.len()).rev() {
            let temp: DDigit = (rem << Digit::BITS) | q.vec[j] as DDigit; // rem * Arbi::BASE + u[j]
            q.vec[j] = (temp / v as DDigit) as Digit;
            rem = temp % v as DDigit;
        }
        q.trim();
        rem as Digit
    }

    /// v <- RECIPROCAL_WORD(d) (Algorithm 2) from Moller and Granlund.
    /// In: B/2 <= d < B
    ///
    /// Mathematically:
    ///     v = floor((B^2 - 1) / d) - B
    ///     B = 2^Digit::BITS
    #[cfg(target_pointer_width = "64")]
    #[inline]
    #[allow(clippy::let_and_return)]
    pub(crate) const fn reciprocal_word(d: Digit) -> Digit {
        debug_assert!(d >> (Digit::BITS - 1) == 1);
        // (1) d_0 <- d mod 2
        let d0 = d & 1;
        // (2) d_9 <- floor(2^(-55) d)
        let d9 = d >> 55;
        // (3) d_40 <- floor(2^(-24) d) + 1
        let d40 = (d >> 24) + 1;
        // (4) d_63 <- ceil(d / 2)
        // ceil(a / b) = (a + b - 1) / b for a, b integers. Thus ceil(a / 2) =
        // (a + 1) / 2. a + 1 can overflow. To avoid that, calculate
        // ceil(a / 2) as floor(a/2) + (is a odd?) = floor(a/2) + (a mod 2),
        // which cannot overflow.
        let d63 = (d >> 1) + d0;
        // (5) v_0 <- floor((2^19 - 3 2^8) / d_9), table lookup
        let v0 = V0_TABLE[(d9 - (1 << 8)) as usize] as Digit;
        // (6) v_1 <- 2^11 v_0 - floor(2^(-40) v_0^2 d_40) - 1
        let v1 = (v0 << 11) - ((v0 * v0 * d40) >> 40) - 1;
        // (7) v_2 <- 2^13 v_1 + floor(2^(-47) v_1 (2^60 - v_1 d_40))
        let v2 = (v1 << 13) + ((v1 * ((1 << 60) - v1 * d40)) >> 47);
        // (8) e <- 2^96 - v_2 d_63 + floor(v_2 / 2) d_0
        // Modulo 2^64, 2^96 = 0.
        // Thus modulo 2^64, e = floor(v_2 / 2) d_0 - v_2 d_63
        let e = ((v2 >> 1) * d0).wrapping_sub(v2.wrapping_mul(d63));
        // (9) v_3 <- (2^31 v_2 + floor(2^(-65) v_2 e)) mod 2^64
        let v3 = (v2 << 31)
            .wrapping_add(((v2 as DDigit * e as DDigit) >> 65) as Digit);
        // (10) v_4 <- (v_3 - floor(2^(-64) (v_3 + 2^64 + 1) d)) mod 2^64
        let tmp = v3 as DDigit * d as DDigit + d as DDigit;
        let v4 = v3.wrapping_sub(((tmp >> 64) as Digit).wrapping_add(d));
        // (11) return v_4
        v4
    }

    /// See equation (1) or algorithm (2) of Moller and Granlund's "Improved
    /// division by invariant integers", which computes:
    ///
    /// v = (B^2 - 1) / d - B
    ///
    /// where B is `2^Digit::BITS`. Below, casting to Digit is the "- B"
    /// operation of the above equation, as d is normalized. It's not as verbose
    /// as algorithm (2) as we make use of double-`Digit` division explicitly
    /// as a `Digit` in this library always allows a builtin double-digit type
    /// from Rust.
    #[cfg(not(target_pointer_width = "64"))]
    #[inline]
    pub(crate) const fn reciprocal_word(d: Digit) -> Digit {
        debug_assert!(d >> (Digit::BITS - 1) == 1);
        (DDigit::MAX / d as DDigit) as Digit
    }

    /// (q, r) <- DIV2BY1(<u_1, u_0>, d, v) from Moller and Granlund, "Improved
    /// division by invariant integers".
    /// In: B/2 <= d < B, u_1 < d, v = (B^2 - 1) / d - B
    #[inline(always)]
    pub(crate) fn div_2_by_1(
        u1: Digit,
        u0: Digit,
        d: Digit,
        v: Digit,
    ) -> (Digit, Digit) {
        debug_assert!(d >> (Digit::BITS - 1) == 1);
        debug_assert!(u1 < d);
        // (1) ⟨q1, q0⟩ <- v u1
        // (2) ⟨q1, q0⟩ <- ⟨q1, q0⟩ + <u1, u0>
        let q: DDigit = (v as DDigit * u1 as DDigit)
            + (((u1 as DDigit) << Digit::BITS) | u0 as DDigit);
        let mut q1 = (q >> Digit::BITS) as Digit;
        let q0 = q as Digit;
        // (3) q1 <- (q1 + 1) mod B
        q1 = q1.wrapping_add(1);
        // (4) r <- (u0 - q1 d) mod B
        let mut r = u0.wrapping_sub(q1.wrapping_mul(d));
        // (5) if r > q0
        if r > q0 {
            // (6) q1 <- (q1 - 1) mod B
            q1 = q1.wrapping_sub(1);
            // (7) r <- (r + d) mod B
            r = r.wrapping_add(d);
        }
        // (8) if r >= d
        if r >= d {
            // (9) q1 <- q1 + 1
            q1 += 1;
            // (10) r <- r - d
            r -= d;
        }
        // (11) return q1, r
        (q1, r)
    }

    /// v <- RECIPROCAL_WORD_3BY2(<d_1, d_0>) (Algorithm 6) from Moller and
    /// Granlund.
    ///
    /// In: B/2 <= d_1 < B
    ///
    /// Mathematically:
    ///     v = floor((B^3 - 1) / <d_1, d_0>) - B
    ///     B = 2^Digit::BITS
    ///
    /// /* This impl is correct */
    #[inline]
    pub(crate) fn reciprocal_word_3by2(d1: Digit, d0: Digit) -> Digit {
        debug_assert!(d1 >> (Digit::BITS - 1) == 1);
        // (1) v <- RECIPROCAL_WORD(d_1)
        let mut v = Self::reciprocal_word(d1);
        // (2) p <- d_1 v mod B
        let mut p = d1.wrapping_mul(v);
        // (3) p <- (p + d_0) mod B
        p = p.wrapping_add(d0);
        // (4) if p < d_0
        if p < d0 {
            // (5) v <- v - 1
            v = v.wrapping_sub(1);
            // (6) if p >= d_1
            if p >= d1 {
                // (7) v <- v - 1
                v = v.wrapping_sub(1); // need wrapping?
                                       // (8) p <- p - d_1
                p -= d1;
            }
            // (9) p <- (p - d_1) mod B
            p = p.wrapping_sub(d1);
        }
        // (10) <t_1, t_0> <- v d_0
        let t = v as DDigit * d0 as DDigit;
        let (t1, t0) = ((t >> Digit::BITS) as Digit, t as Digit);
        // (11) p <- (p + t_1) mod B
        p = p.wrapping_add(t1);
        // (12) if p < t_1
        if p < t1 {
            // (13) v <- v - 1
            v = v.wrapping_sub(1);
            // (14) if <p, t_0> >= <d_1, d_0>
            if (p, t0) >= (d1, d0) {
                // (15) v <- v - 1
                v = v.wrapping_sub(1); // need wrapping?
            }
        }
        // (16) return v
        v
    }

    /// (q, <r_1, r_0>) <- DIV3BY2(<u_2, u_1, u_0>, <d_1, d_0>, v) (Algo. 5 +
    /// Theorem 3) from Moller and Granlund.
    ///
    /// In:
    ///     B/2 <= d_1 < B,
    ///     <u_2, u_1> < <d_1, d_0>,
    ///     v = floor((B^3 - 1) / <d_1, d_0>) - B
    ///
    /// This is correct
    #[inline(always)]
    pub(crate) fn div_3_by_2(
        u2: Digit,
        u1: Digit,
        u0: Digit,
        d: DDigit,
        v: Digit,
    ) -> (Digit, DDigit) {
        let (d1, d0) = ((d >> Digit::BITS) as Digit, d as Digit);

        debug_assert!(d1 >> (Digit::BITS - 1) == 1);
        debug_assert!((((u2 as DDigit) << Digit::BITS) | u1 as DDigit) < d);

        // (1) <q_1, q_0> <- v u_2
        // (2) <q_1, q_0> <- <q_1, q_0> + <u_2, u_1>
        let q: DDigit = (v as DDigit * u2 as DDigit)
            + (((u2 as DDigit) << Digit::BITS) | u1 as DDigit);
        let mut q1 = (q >> Digit::BITS) as Digit;
        let q0 = q as Digit;

        // (3) r_1 <- (u_1 - q_1 d_1) mod B
        let r1 = u1.wrapping_sub(q1.wrapping_mul(d1));

        // (4) <t_1, t_0> <- d_0 q_1
        let t: DDigit = d0 as DDigit * q1 as DDigit;

        // (5) <r_1, r_0> <- (<r_1, u_0> - <t_1, t_0> - <d_1, d_0>) mod B^2
        let mut r: DDigit = (((r1 as DDigit) << Digit::BITS) | u0 as DDigit)
            .wrapping_sub(t)
            .wrapping_sub(d);

        // (6) q_1 <- (q_1 + 1) mod B
        q1 = q1.wrapping_add(1);

        // (7) if r_1 >= q_0
        if (r >> Digit::BITS) as Digit >= q0 {
            // (8) q_1 <- (q_1 - 1) mod B
            q1 = q1.wrapping_sub(1);

            // (9) <r_1, r_0> <- (<r_1, r_0> + <d_1, d_0>) mod B^2
            r = r.wrapping_add(d);
        }

        // (10) if <r_1, r_0> >= <d_1, d_0>
        if r >= d {
            // (11) q_1 <- q_1 + 1
            q1 += 1;
            // (12) <r_1, r_0> <- <r_1, r_0> - <d_1, d_0>
            r -= d;
        }
        // (13) return q_1, <r_1, r_0>
        (q1, r)
    }

    /// (Q, <r_1, r_0>) <- DIV_NBY2(U, <d_1, d_0>). This is not stated in
    /// Moller and Granlund but adapts their DIV_NBY2 (algorithm 7) to the
    /// two-digit divisor case. Uses DIV3BY2 instead of DIV2BY1.
    ///
    /// In: U = <u_{n-1} ... u_0>, B/2 <= d_1 < B (i.e. D =
    ///     <d_1, d_0> normalized)
    /// Out: Q = <q_{n-1} ... q_0>, R = <r_1, r_0>
    /// (1) v <- RECIPROCAL_WORD_3BY2(<d_1, d_0>)
    /// (2) <r_1, r_0> <- 0
    /// (3) for j = n - 1, ..., 0
    /// (4)     (q_j, <r_1, r_0>) <- DIV3BY2(<r_1, r_0, u_j>, <d_1, d_0>, v)
    /// (5) return Q, <r_1, r_0>
    ///
    /// Recall quote for DIV_NBY1 from the paper:
    ///     "To also handle unnormalised divisors, we select a shift count k
    ///      such that B/2 <= 2^k d < B. [The algorithm] can then be applied to
    ///      the shifted operands 2^k U and 2^k d. The quotient is unchanged by
    ///      this transformation, while the resulting remainder has to be
    ///      shifted k bits right at the end. Shifting of U can be done on the
    ///      fly in the main loop."
    ///
    /// That is applied here except that B/2 <= 2^k d < B is replaced by
    /// B^2 / 2 <= 2^k D < B^2.
    ///
    /// This function expects 0 < d_1 < B, q.len() = n if q not `None` (else Q
    /// not stored). Returns R.
    fn div_n_by_2(
        mut q: Option<&mut [Digit]>,
        u: &[Digit],
        d: DDigit,
    ) -> DDigit {
        debug_assert!((d >> Digit::BITS) != 0);

        let n = u.len();
        // B^2 / 2 <= 2^k D < B^2
        let k = d.leading_zeros();
        let d = d << k;
        // (1) v <- RECIPROCAL_WORD_3BY2(<d_1, d_0>)
        let v =
            Self::reciprocal_word_3by2((d >> Digit::BITS) as Digit, d as Digit);
        let mut r: DDigit;
        if k == 0 {
            /* D normalized */
            // Note (2) plus first iteration of (3)-(4) can be moved up to this
            // step as an optimization to avoid one expensive div_3_by_2() call,
            // similarly for the k != 0 case. Future optimization. TODO.
            // (2) <r_1, r_0> <- 0
            r = 0;
            // (3) for j = n - 1, ..., 0
            for j in (0..n).rev() {
                // (4) (q_j, <r_1, r_0>) <- DIV3BY2(<r_1, r_0, u_j>, D, v)
                let (q_j, r_j) = Self::div_3_by_2(
                    (r >> Digit::BITS) as Digit,
                    r as Digit,
                    u[j],
                    d,
                    v,
                );
                if let Some(q) = q.as_deref_mut() {
                    q[j] = q_j;
                }
                r = r_j;
            }
        } else {
            /* D not normalized, apply algorithm to shifted operands 2^k U,
            2^k D */
            let compl_k = Digit::BITS - k;
            r = (u[n - 1] >> compl_k) as DDigit;
            // (3) for j = n - 1, ..., 0
            for j in (0..n).rev() {
                // (2^k U)[j]
                let u_j = if j == 0 {
                    u[0] << k
                } else {
                    (u[j] << k) | (u[j - 1] >> compl_k)
                };
                // (4) (q_j, <r_1, r_0>) <- DIV3BY2(<r_1, r_0, u_j>, D, v)
                let (q_j, r_j) = Self::div_3_by_2(
                    (r >> Digit::BITS) as Digit,
                    r as Digit,
                    u_j,
                    d,
                    v,
                );
                if let Some(q) = q.as_deref_mut() {
                    q[j] = q_j;
                }
                r = r_j;
            }
            r >>= k;
        }
        // (5) return Q, <r_1, r_0>
        r
    }

    /// DIV_NBY2 as in `div_n_by_2()`, with Q stored over U.
    fn div_n_by_2_inplace(u: &mut [Digit], d: DDigit) -> DDigit {
        debug_assert!((d >> Digit::BITS) != 0);

        let n = u.len();
        // B^2 / 2 <= 2^k D < B^2
        let k = d.leading_zeros();
        let d = d << k;
        // (1) v <- RECIPROCAL_WORD_3BY2(<d_1, d_0>)
        let v =
            Self::reciprocal_word_3by2((d >> Digit::BITS) as Digit, d as Digit);
        // (2) <r_1, r_0> <- 0, or the bits of 2^k U above digit n - 1
        let mut r: DDigit = if k == 0 {
            0
        } else {
            (u[n - 1] >> (Digit::BITS - k)) as DDigit
        };
        // (3) for j = n - 1, ..., 0
        for j in (0..n).rev() {
            // (2^k U)[j]
            let u_j = if k == 0 {
                u[j]
            } else if j == 0 {
                u[0] << k
            } else {
                (u[j] << k) | (u[j - 1] >> (Digit::BITS - k))
            };
            // (4) (q_j, <r_1, r_0>) <- DIV3BY2(<r_1, r_0, u_j>, D, v)
            let (q_j, r_j) = Self::div_3_by_2(
                (r >> Digit::BITS) as Digit,
                r as Digit,
                u_j,
                d,
                v,
            );
            u[j] = q_j;
            r = r_j;
        }
        // (5) return <r_1, r_0>
        r >> k
    }

    /// (Q, r) <- DIV_NBY1(U, d), algorithm 7 from Moller and Granlund,
    /// "Improved division by invariant integers".
    /// In: U = <u_{n-1}, ..., u0>, B/2 <= d < B
    /// Out: Q = <q_{n-1}, ..., q0>
    ///
    /// v is step (1) of algorithm 7, taken as input to this function, which
    /// is v <- RECIPROCAL_WORD(d).
    ///
    /// When k is 0, d is normalized.
    ///
    /// "To also handle unnormalised divisors, we select a shift count k such
    /// that B/2 <= 2^k d < B. Alg. 7 can then be applied to the shifted
    /// operands 2^k U and 2^k d. The quotient is unchanged by this
    /// transformation, while the resulting remainder has to be shifted k bits
    /// right at the end. Shifting of U can be done on the fly in the main
    /// loop."
    pub(crate) fn div_n_by_1_inplace(
        u: &mut Self,
        d: Digit,
        v: Digit,
        k: u32,
    ) -> Digit {
        debug_assert!(d >> (Digit::BITS - 1) == 1);
        debug_assert!(k < Digit::BITS);
        debug_assert!((d >> k) << k == d);
        let digits: &mut [Digit] = &mut u.vec;
        let n = digits.len();
        if n == 0 {
            return 0;
        }
        let mut r: Digit;
        if k == 0 {
            // (2) r <- 0
            r = 0;
            // (3) for j = n - 1, ..., 0
            for j in (0..n).rev() {
                // (4) (qj, r) <- DIV2BY1(<r, uj>, d, v)
                let (qj, rj) = Self::div_2_by_1(r, digits[j], d, v);
                digits[j] = qj;
                r = rj;
            }
        } else {
            /* Unnormalized divisor case */
            let compl_k = Digit::BITS - k;
            r = digits[n - 1] >> compl_k;
            // (3) for j = n - 1, ..., 0
            for j in (0..n).rev() {
                let uj = if j == 0 {
                    digits[0] << k
                } else {
                    (digits[j] << k) | (digits[j - 1] >> compl_k)
                };
                // (4) (qj, r) <- DIV2BY1(<r, uj>, d, v)
                let (qj, rj) = Self::div_2_by_1(r, uj, d, v);
                digits[j] = qj;
                r = rj;
            }
            r >>= k;
        }
        u.trim();
        r
    }

    /// In div_algo_binary(), (1) should already have been accounted for and
    /// space (no need for size, but it's okay if it's been set) should already
    /// have been allocated for q, r. Moreover, unlike some multiple-precision
    /// division algorithms, this algorithm works for v.size() == 1 too.
    #[allow(dead_code)]
    fn div_algo_binary(q: &mut Self, r: &mut Self, u: &Self, v: &Self) {
        // (2)
        q.make_zero();
        r.make_zero();
        // (3)
        #[allow(clippy::unnecessary_cast)]
        for i in ((0 as BitCount)..u.size_bits()).rev() {
            // (3)(I)
            *r <<= 1_usize;
            // (3)(II)
            if u.test_bit(i) {
                #[allow(clippy::unnecessary_cast)]
                r.set_bit(0 as BitCount);
            }
            // (3)(III)
            if Arbi::cmp_abs(r, v) != core::cmp::Ordering::Less {
                // (3)(III)(a)
                // *r = &(*r) - v;
                r.isub_with_arbi_like_view(v.into()); // previously, Arbi::sub_abs_inplace(r, v, false); r = |r| - |v|
                                                      // (3)(III)(b)
                q.set_bit(i);
            }
        }
    }

    /// Digits of x 2^e are pushed/extended onto `to`, except for the last digit
    /// (0 possible), which is returned.
    ///
    /// num_digits(x 2^e) <= x.len() + 1
    /// 0 < e < Digit::BITS.
    pub(crate) fn extend_with_shl(
        to: &mut impl Extend<Digit>,
        x: &[Digit],
        e: u32,
    ) -> Digit {
        debug_assert!(e > 0 && e < Digit::BITS);
        let compl_e = Digit::BITS - e;
        let mut carry: Digit = 0;
        to.extend(x.iter().map(|&x_i| {
            let digit = (x_i << e) | carry;
            carry = x_i >> compl_e;
            digit
        }));
        carry
    }

    /// The u.len() + 1 digits of u 2^e are pushed/extended onto `to`.
    ///
    /// 0 <= e < Digit::BITS.
    #[inline(always)]
    fn extend_with_normalized<V: DigitBuf>(to: &mut V, u: &[Digit], e: u32) {
        if e == 0 {
            to.extend_from_slice(u);
            to.push(0);
        } else {
            let carry = Self::extend_with_shl(to, u, e);
            to.push(carry);
        }
    }

    /// Q <- floor(A / B), A <- A mod B, where A = u 2^e (n + m digits, in `a`)
    /// and B = v 2^e (n >= 2 digits) is normalized. Q needs m + 1 digits.
    fn divrem_normalized_dividend(
        q: &mut [Digit],
        a: &mut [Digit],
        v: &[Digit],
        e: u32,
    ) {
        let n = v.len();
        let m = a.len() - n;
        debug_assert_eq!(e, v[n - 1].leading_zeros());

        // B <- v 2^e
        let mut b_on_stack = [0 as Digit; DIV_STACK_DIGITS];
        let mut b_on_heap: Vec<Digit> = Vec::new();
        let b: &[Digit] = if e == 0 {
            v
        } else if n <= DIV_STACK_DIGITS {
            let carry = s_shl(&mut b_on_stack[..n], v, e);
            debug_assert_eq!(carry, 0);
            &b_on_stack[..n]
        } else {
            b_on_heap.reserve_exact(n);
            let carry = Self::extend_with_shl(&mut b_on_heap, v, e);
            debug_assert_eq!(carry, 0);
            &b_on_heap
        };

        if n >= barrett::DIVREM_DIVISOR_CUTOFF
            && m >= barrett::DIVREM_QUOTIENT_CUTOFF
            && barrett::s_divrem(q, a, b)
        {
            return;
        }

        // No allocation if s_divrem_basecase() will be used
        let mut scratch: Vec<Digit> = vec![0; divrem_scratch_size(n, m)];

        s_divrem(q, a, b, &mut scratch);
        debug_assert_eq!(q[m], 0);
    }

    /// First normalizes, then divides using `s_divrem()`, which makes use of
    /// Knuth Algorithm D under DIV_RECURSIVE_CUTOFF and divide and conquer
    /// divisions from Brent and Zimmermann and Burnikel and Ziegler over it.
    ///
    /// Mixes notation with Section 1.4 of Brent and Zimmermann. Dividend A
    /// (n + m digits), divisor B (n digits).
    ///     A = u 2^e, B = v 2^e
    /// with e such that B normalized. B := sum_0^{n-1} b_j β^j normalized
    /// <==> most significant digit b_{n-1} such that b_{n-1} >= β/2.
    fn ddiv_algo_knuth(q: &mut Self, r: &mut Self, u: &[Digit], v: &[Digit]) {
        debug_assert!(u.len() >= v.len() && v.len() >= 2);

        let n = v.len();
        // A has n + m digits
        let m = u.len() - n + 1;

        /* (1) Normalize */
        // Find e such that β > 2^e v_{n-1} >= β / 2
        let e: u32 = v[n - 1].leading_zeros();

        // A <- u 2^e
        r.vec.clear();
        r.vec.reserve(n + m);
        match r.vec.as_mut_vec() {
            Some(vec) => Self::extend_with_normalized(vec, u, e),
            None => Self::extend_with_normalized(&mut r.vec, u, e),
        }
        let a = &mut r.vec;

        /* (2) - (7) */
        q.vec.clear();
        q.vec.resize(m + 1, 0);
        Self::divrem_normalized_dividend(&mut q.vec, a, v, e);

        /* (8) Unnormalize */
        // R <- (A mod B) / 2^e
        a.truncate(n);
        if e != 0 {
            let carry = s_ishr(a, e);
            debug_assert_eq!(carry, 0);
        }
        if m > core::cmp::max(n, DIV_STACK_DIGITS) {
            a.shrink_to(n);
        }

        q.trim();
        r.trim();
    }

    #[allow(dead_code)]
    fn div_algo_knuth(q: &mut Self, r: &mut Self, u: &Self, v: &Self) {
        Self::ddiv_algo_knuth(q, r, &u.vec, &v.vec);
    }

    /// |n|, |d| as double digits, if num_digits(n), num_digits(d) <= 2
    #[inline]
    fn magnitudes_as_ddigits(
        n: &[Digit],
        d: &[Digit],
    ) -> Option<(DDigit, DDigit)> {
        match (s_as_ddigit(n), s_as_ddigit(d)) {
            (Some(n), Some(d)) => Some((n, d)),
            _ => None,
        }
    }

    /// <x_1, x_0> as DDigit
    #[inline]
    fn two_digits_as_ddigit(x: &[Digit]) -> DDigit {
        debug_assert!(x.len() == 2);
        ((x[1] as DDigit) << Digit::BITS) | x[0] as DDigit
    }

    /// |self| <- x
    #[inline]
    fn assign_magnitude_ddigit(&mut self, x: DDigit) {
        let x_0 = x as Digit;
        let x_1 = (x >> Digit::BITS) as Digit;
        self.vec.assign_three([x_0, x_1, 0]);
    }

    /// (floor(n / d), n mod d), for d nonzero.
    #[inline(always)]
    fn divrem_ddigits(n: DDigit, d: DDigit) -> (DDigit, DDigit) {
        if ((n | d) >> Digit::BITS) == 0 {
            let (n, d) = (n as Digit, d as Digit);
            ((n / d) as DDigit, (n % d) as DDigit)
        } else {
            Self::divrem_ddigits_wide(n, d)
        }
    }

    /// `Arbi::divrem_ddigits()`, for when n or d has two digits.
    #[inline(never)]
    fn divrem_ddigits_wide(n: DDigit, d: DDigit) -> (DDigit, DDigit) {
        Self::divrem_ddigits_wide_impl(n, d)
    }

    /// One of the two that `Arbi::divrem_ddigits_wide()` returns.
    #[inline(never)]
    fn div_or_rem_ddigits_wide(
        n: DDigit,
        d: DDigit,
        remainder: bool,
    ) -> DDigit {
        let (q, r) = Self::divrem_ddigits_wide_impl(n, d);
        if remainder {
            r
        } else {
            q
        }
    }

    #[inline(always)]
    fn divrem_ddigits_wide_impl(n: DDigit, d: DDigit) -> (DDigit, DDigit) {
        if (d >> Digit::BITS) == 0 {
            // Two digits by one
            let (u_1, u_0) = ((n >> Digit::BITS) as Digit, n as Digit);
            let (q, r) = Self::div_2_by_1_any(u_1, u_0, d as Digit);
            (q, r as DDigit)
        } else {
            // Division of double digits much slower
            let q = n / d;
            (q, n - q * d)
        }
    }

    /// (floor(<u_1, u_0> / d), <u_1, u_0> mod d), for any d > 0.
    #[inline(always)]
    fn div_2_by_1_any(u_1: Digit, u_0: Digit, d: Digit) -> (DDigit, Digit) {
        let (q_1, r_1) = if u_1 < d {
            (0, u_1)
        } else {
            (u_1 / d, u_1 % d)
        };
        let k = d.leading_zeros();
        let d_k = d << k;
        let v = Self::reciprocal_word(d_k);
        // <r_1, u_0> 2^k, below d_k B as r_1 < d
        let (hi, lo) = if k == 0 {
            (r_1, u_0)
        } else {
            ((r_1 << k) | (u_0 >> (Digit::BITS - k)), u_0 << k)
        };
        let (q_0, r) = Self::div_2_by_1(hi, lo, d_k, v);
        (((q_1 as DDigit) << Digit::BITS) | q_0 as DDigit, r >> k)
    }

    /// The quotient or remainder of the magnitudes of n and d, with the sign
    /// `neg` (unless zero), if both are stored inline with at most two digits
    /// and d not zero. No memory allocation.
    #[inline(always)]
    fn divrem_inline(
        n: &Self,
        d: &Self,
        remainder: bool,
        neg: bool,
    ) -> Option<Self> {
        let (x, y) = (n.vec.as_inline()?, d.vec.as_inline()?);
        if y == 0 {
            return None;
        }
        let z = if ((x | y) >> Digit::BITS) == 0 {
            // Single digits, the usual case
            let (x, y) = (x as Digit, y as Digit);
            (if remainder { x % y } else { x / y }) as DDigit
        } else {
            Self::div_or_rem_ddigits_wide(x, y, remainder)
        };
        Some(Self::from_parts(
            Digits::from_three([z as Digit, (z >> Digit::BITS) as Digit, 0]),
            neg && z != 0,
        ))
    }

    /// N / D, round towards zero. Panic on a zero divisor.
    fn tdivide_quotient(n: &Self, d: &Self) -> Self {
        if let Some(q) =
            Self::divrem_inline(n, d, false, n.is_negative() ^ d.is_negative())
        {
            return q;
        }
        let mut q = Arbi::zero();
        match Self::magnitudes_as_ddigits(&n.vec, &d.vec) {
            Some((n_abs, d_abs)) if d_abs != 0 => {
                q.assign_magnitude_ddigit(Self::divrem_ddigits(n_abs, d_abs).0);
                q.set_negative(
                    q.size() > 0 && (n.is_negative() ^ d.is_negative()),
                );
            }
            // num_digits(n) > 2, num_digits(d) is 1 or 2.
            None if matches!(d.size(), 1 | 2) => {
                // Where the digits are is asked once
                let (n_digits, d_digits): (&[Digit], &[Digit]) =
                    (&n.vec, &d.vec);
                let mut vec = vec![0; n_digits.len()];
                if let [d_0] = *d_digits {
                    Self::div_n_by_1(Some(&mut vec), n_digits, d_0);
                } else {
                    Self::div_n_by_2(
                        Some(&mut vec),
                        n_digits,
                        Self::two_digits_as_ddigit(d_digits),
                    );
                }
                DigitBuf::trim(&mut vec);
                // Not zero, as n has more digits than d
                debug_assert!(!vec.is_empty());
                let neg = n.is_negative() ^ d.is_negative();
                return Self {
                    vec: Digits::on_heap(vec, neg),
                };
            }
            _ => {
                let (mut q, mut r) = Self::with_capacity_for_division(n, d);
                Self::tdivide(&mut q, &mut r, n, d);
                return q;
            }
        }
        q
    }

    fn with_capacity_for_division(n: &Self, d: &Self) -> (Self, Self) {
        if n.size() < d.size() {
            // The quotient is zero, the remainder is n
            return (Arbi::zero(), Arbi::with_capacity(n.size()));
        }
        // As resized/reserved in `ddiv_algo_knuth()`
        (
            Arbi::with_capacity(n.size() - d.size() + 2),
            Arbi::with_capacity(n.size() + 1),
        )
    }

    /// |N| mod |D|, D != 0, num_digits(D) <= 2 (`None` otherwise)
    #[inline]
    fn remainder_magnitude_small_divisor(n: &Self, d: &Self) -> Option<DDigit> {
        match Self::magnitudes_as_ddigits(&n.vec, &d.vec) {
            Some((n_abs, d_abs)) if d_abs != 0 => {
                Some(Self::divrem_ddigits(n_abs, d_abs).1)
            }
            // num_digits(n) > 2, num_digits(d) = 1
            None if d.size() == 1 => {
                Some(Self::div_n_by_1(None, &n.vec, d.vec[0]) as DDigit)
            }
            // num_digits(n) > 2, num_digits(d) = 2
            None if d.size() == 2 => Some(Self::div_n_by_2(
                None,
                &n.vec,
                Self::two_digits_as_ddigit(&d.vec),
            )),
            _ => None,
        }
    }

    /// N % D
    /// Result is negative only when N is negative. Panic on a zero divisor.
    fn tdivide_remainder(n: &Self, d: &Self) -> Self {
        if let Some(r) = Self::divrem_inline(n, d, true, n.is_negative()) {
            return r;
        }
        let mut r = Arbi::zero();
        match Self::remainder_magnitude_small_divisor(n, d) {
            Some(rem) => {
                r.assign_magnitude_ddigit(rem);
                r.set_negative(r.size() > 0 && n.is_negative());
            }
            None => {
                let (mut q, mut r) = Self::with_capacity_for_division(n, d);
                Self::tdivide(&mut q, &mut r, n, d);
                return r;
            }
        }
        r
    }

    /// |N| < |D|, as decided in `ddivide()`.
    #[inline]
    fn magnitude_below_divisor(n: &[Digit], d: &[Digit]) -> bool {
        n.len() < d.len()
            || (n.len() == d.len() && n[n.len() - 1] < d[d.len() - 1])
    }

    /// A <- u 2^e inplace, for `divrem_normalized_dividend()`. Returns e.
    fn normalize_dividend(u: &mut Digits, v: &[Digit]) -> u32 {
        let e = v[v.len() - 1].leading_zeros();
        let carry = if e == 0 { 0 } else { s_ishl(u, e) };
        u.push(carry);
        e
    }

    /// |N| <- floor(|N| / |D|), for the digits d of D, without most
    /// significant zero digits. Sign of N unchanged. Returns true if
    /// |N| mod |D| nonzero. Panic on a zero divisor.
    fn divide_magnitude_assign(n: &mut Self, d: &[Digit]) -> bool {
        if d.is_empty() {
            panic!("Division by zero attempt.");
        }
        if let Some((n_abs, d_abs)) = Self::magnitudes_as_ddigits(&n.vec, d) {
            let (q, r) = Self::divrem_ddigits(n_abs, d_abs);
            n.assign_magnitude_ddigit(q);
            return r != 0;
        }
        if Self::magnitude_below_divisor(&n.vec, d) {
            let inexact = !n.vec.is_empty();
            n.vec.clear();
            return inexact;
        }
        let inexact = match d.len() {
            1 => {
                let k = d[0].leading_zeros();
                let d_k = d[0] << k;
                let v = Self::reciprocal_word(d_k);
                Self::div_n_by_1_inplace(n, d_k, v, k) != 0
            }
            2 => {
                Self::div_n_by_2_inplace(
                    &mut n.vec,
                    Self::two_digits_as_ddigit(d),
                ) != 0
            }
            size_d => {
                let e = Self::normalize_dividend(&mut n.vec, d);
                let mut q: Vec<Digit> = vec![0; n.vec.len() - size_d + 1];
                Self::divrem_normalized_dividend(&mut q, &mut n.vec, d, e);
                let inexact = n.vec[..size_d].iter().any(|&digit| digit != 0);
                n.vec.set_digits(q.into());
                inexact
            }
        };
        while n.vec.last() == Some(&0) {
            n.vec.pop();
        }
        inexact
    }

    /// |N| <- |N| mod |D|. Sign of N unchanged. Panic on a zero divisor.
    fn remainder_magnitude_assign(n: &mut Self, d: &Self) {
        if d.is_zero() {
            panic!("Division by zero attempt.");
        }
        let size_d = d.size();
        match Self::remainder_magnitude_small_divisor(n, d) {
            Some(rem) => n.assign_magnitude_ddigit(rem),
            None if Self::magnitude_below_divisor(&n.vec, &d.vec) => {}
            None => {
                let e = Self::normalize_dividend(&mut n.vec, &d.vec);
                let mut q: Vec<Digit> = vec![0; n.vec.len() - size_d + 1];
                Self::divrem_normalized_dividend(&mut q, &mut n.vec, &d.vec, e);
                n.vec.truncate(size_d);
                if e != 0 {
                    let carry = s_ishr(&mut n.vec, e);
                    debug_assert_eq!(carry, 0);
                }
                while n.vec.last() == Some(&0) {
                    n.vec.pop();
                }
            }
        }
        if n.vec.capacity() > size_d + core::cmp::max(size_d, DIV_STACK_DIGITS)
        {
            n.vec.shrink_to(size_d);
        }
    }

    /// N <- Q, with Q = N / D rounded as given. Panic on a zero divisor.
    pub(crate) fn divide_assign(n: &mut Self, d: &Self, rounding: Rounding) {
        Self::divide_assign_digits(n, &d.vec, d.is_negative(), rounding)
    }

    /// `Arbi::divide_assign()`, for a divisor given by its digits, without
    /// most significant zero digits, and its sign.
    pub(crate) fn divide_assign_digits(
        n: &mut Self,
        d: &[Digit],
        d_is_neg: bool,
        rounding: Rounding,
    ) {
        let n_is_neg = n.is_negative();
        let inexact = Self::divide_magnitude_assign(n, d);
        n.set_negative(false);
        if inexact && rounding.rounds_magnitude_up(n_is_neg, d_is_neg) {
            *n += 1;
        }
        n.set_negative(n_is_neg != d_is_neg && !n.is_zero());
    }

    /// N <- N - D Q, with Q = N / D rounded as given. Panic on a zero divisor.
    pub(crate) fn remainder_assign(n: &mut Self, d: &Self, rounding: Rounding) {
        let (n_is_neg, d_is_neg) = (n.is_negative(), d.is_negative());
        Self::remainder_magnitude_assign(n, d);
        if n.is_zero() {
            n.set_negative(false);
            return;
        }
        // N has the remainder for Q rounded towards zero.
        n.set_negative(n_is_neg);
        if rounding.rounds_magnitude_up(n_is_neg, d_is_neg) {
            // Q is one further from zero... remove one more D Q / |Q|.
            if n_is_neg != d_is_neg {
                *n += d;
            } else {
                *n -= d;
            }
        }
    }

    /// (N, D) <- (Q, N - D Q), with Q = N / D rounded as given. Panic on a
    /// zero divisor.
    pub(crate) fn divide_remainder_assign(
        n: &mut Self,
        d: &mut Self,
        rounding: Rounding,
    ) {
        if d.is_zero() {
            panic!("Division by zero attempt.");
        }
        let (n_is_neg, d_is_neg) = (n.is_negative(), d.is_negative());
        let round_up = rounding.rounds_magnitude_up(n_is_neg, d_is_neg);
        // (N, D) <- (|N|, |D|)
        n.set_negative(false);
        d.set_negative(false);

        // Below, (N, D) <- (floor(N / D), N mod D), or, if that remainder is
        // nonzero and `round_up`, (floor(N / D) + 1, D - N mod D).
        let inexact: bool;
        if let Some((n_abs, d_abs)) =
            Self::magnitudes_as_ddigits(&n.vec, &d.vec)
        {
            let (mut q, mut r) = Self::divrem_ddigits(n_abs, d_abs);
            inexact = r != 0;
            if round_up && inexact {
                q += 1;
                r = d_abs - r;
            }
            n.assign_magnitude_ddigit(q);
            d.assign_magnitude_ddigit(r);
        } else if Self::magnitude_below_divisor(&n.vec, &d.vec) {
            inexact = !n.is_zero();
            if round_up && inexact {
                // (1, D - N)
                *d -= &*n;
                n.make_one(false);
            } else {
                // (0, N)
                n.vec.swap_digits(&mut d.vec);
                n.vec.clear();
            }
        } else if d.size() <= 2 {
            let d_abs: DDigit;
            let mut r: DDigit;
            if d.size() == 1 {
                d_abs = d.vec[0] as DDigit;
                let k = d.vec[0].leading_zeros();
                let d_k = d.vec[0] << k;
                let v = Self::reciprocal_word(d_k);
                r = Self::div_n_by_1_inplace(n, d_k, v, k) as DDigit;
            } else {
                d_abs = Self::two_digits_as_ddigit(&d.vec);
                r = Self::div_n_by_2_inplace(&mut n.vec, d_abs);
                n.trim();
            }
            inexact = r != 0;
            if round_up && inexact {
                *n += 1;
                r = d_abs - r;
            }
            d.assign_magnitude_ddigit(r);
        } else {
            let size_d = d.size();
            let e = Self::normalize_dividend(&mut n.vec, &d.vec);
            let m = n.vec.len() - size_d;
            let mut q: Vec<Digit> = vec![0; m + 1];
            Self::divrem_normalized_dividend(&mut q, &mut n.vec, &d.vec, e);
            // N <- N mod D
            n.vec.truncate(size_d);
            if e != 0 {
                let carry = s_ishr(&mut n.vec, e);
                debug_assert_eq!(carry, 0);
            }
            if m > core::cmp::max(size_d, DIV_STACK_DIGITS) {
                n.vec.shrink_to(size_d);
            }
            n.trim();
            // (N, D) <- (D, N mod D)
            n.vec.swap_digits(&mut d.vec);
            inexact = !d.is_zero();
            if round_up && inexact {
                // D <- D - N mod D
                d.set_negative(true);
                *d += &*n;
            }
            n.vec.set_digits(q.into());
            n.trim();
            if round_up && inexact {
                *n += 1;
            }
        }

        n.set_negative(n_is_neg != d_is_neg && !n.is_zero());
        // The sign of the dividend, unless Q is one further from zero.
        d.set_negative(n_is_neg != (round_up && inexact) && !d.is_zero());
    }

    pub(crate) fn ddivide(
        q: &mut Self,
        r: &mut Self,
        n: &[Digit],
        d: &[Digit],
        n_is_neg: bool,
        d_is_neg: bool,
    ) {
        if d.is_empty() {
            panic!("Division by zero attempt.");
        }

        let size_n = n.len();
        let size_d = d.len();

        // |N| < |D| case
        if (size_n == size_d && n[size_n - 1] < d[size_d - 1])
            || size_n < size_d
        {
            q.make_zero(); // |N| < |D| ==> |N| / |D| < 1 ==> Q computes to 0
            r.vec.clear();
            r.vec.extend_from_slice(n); // Computation (a/b)*b + a%b should equal a ==>
                                        // a%b is a.
            r.set_negative(n_is_neg);
            return;
        }

        // TRUE: size_n >= size_d > 0

        // Unsigned integer division algorithms
        if let Some((n, d)) = Self::magnitudes_as_ddigits(n, d) {
            let (quotient, remainder) = Self::divrem_ddigits(n, d);
            q.assign_magnitude_ddigit(quotient);
            r.assign_magnitude_ddigit(remainder);
        } else if size_d == 1 {
            q.vec.resize(size_n, 0);
            Self::ddiv_algo_single(q, r, n, d);
        } else if size_d == 2 {
            q.vec.resize(size_n, 0);
            let rem = Self::div_n_by_2(
                Some(&mut q.vec),
                n,
                Self::two_digits_as_ddigit(d),
            );
            r.assign_magnitude_ddigit(rem);
            q.trim();
        } else {
            Self::ddiv_algo_knuth(q, r, n, d);
            // Self::div_algo_binary(q, r, n, d);
        }

        q.set_negative(q.size() > 0 && (d_is_neg ^ n_is_neg));
        r.set_negative(r.size() > 0 && n_is_neg);
    }

    pub(crate) fn fddivide(
        q: &mut Self,
        r: &mut Self,
        n: &[Digit],
        d: &[Digit],
        n_sign: i32,
        d_sign: i32,
    ) {
        Self::ddivide(q, r, n, d, false, false);
        if d_sign == -1 {
            r.negate_mut();
        }
        match (n_sign, d_sign) {
            (1, -1) | (-1, 1) => {
                if r.is_zero() {
                    q.negate_mut();
                } else {
                    q.negate_mut();
                    *q -= 1;
                    r.negate_mut();
                    r.iadd_with_arbi_like_view(ArbiLikeView {
                        vec: d,
                        neg: d_sign == -1,
                    }); // *r += d;
                }
            }
            _ => {}
        }
    }

    /// `Q = N / D, R = N % D`, in one pass.
    /// Panics if the divisor is zero.
    ///
    /// (ISO/IEC 2020, 7.6.6, C++):
    /// > The binary / operator yields the quotient, and the binary % operator
    /// > yields the remainder from the division of the first expression by the
    /// > second. If the second operand of / or % is zero the behavior is
    /// > undefined. For integral operands the / operator yields the algebraic
    /// > quotient with any fractional part discarded; if the quotient a/b is
    /// > representable in the type of the result, (a/b)*b + a%b is equal to a;
    /// > otherwise, the behavior of both a/b and a%b is undefined.
    // Truncating Division
    pub(crate) fn tdivide(q: &mut Self, r: &mut Self, n: &Self, d: &Self) {
        Self::ddivide(q, r, &n.vec, &d.vec, n.is_negative(), d.is_negative());
    }

    // Floor Division
    pub(crate) fn fdivide(q: &mut Self, r: &mut Self, n: &Self, d: &Self) {
        Self::fddivide(q, r, &n.vec, &d.vec, n.signum(), d.signum());
    }
}

/// See the [`div()`](#method.div) method.
impl Div<Arbi> for Arbi {
    type Output = Arbi;

    #[inline]
    fn div(mut self, rhs: Arbi) -> Arbi {
        if let Some(small) = Arbi::divrem_inline(
            &self,
            &rhs,
            false,
            self.is_negative() != rhs.is_negative(),
        ) {
            return small;
        }
        Arbi::divide_assign(&mut self, &rhs, Rounding::Trunc);
        self
    }
}

/// See the [`div()`](#method.div) method.
impl<'a> Div<&'a Arbi> for Arbi {
    type Output = Arbi;

    #[inline]
    fn div(mut self, rhs: &'a Arbi) -> Arbi {
        if let Some(small) = Arbi::divrem_inline(
            &self,
            rhs,
            false,
            self.is_negative() != rhs.is_negative(),
        ) {
            return small;
        }
        Arbi::divide_assign(&mut self, rhs, Rounding::Trunc);
        self
    }
}

/// See the [`div()`](#method.div) method.
impl<'a> Div<&'a Arbi> for &Arbi {
    type Output = Arbi;

    fn div(self, rhs: &'a Arbi) -> Arbi {
        Arbi::tdivide_quotient(self, rhs)
    }
}

/// See the [`div()`](#method.div) method.
impl DivAssign<Arbi> for Arbi {
    fn div_assign(&mut self, rhs: Arbi) {
        Arbi::divide_assign(self, &rhs, Rounding::Trunc);
    }
}

/// See the [`div()`](#method.div) method.
impl<'a> DivAssign<&'a Arbi> for Arbi {
    fn div_assign(&mut self, rhs: &'a Arbi) {
        Arbi::divide_assign(self, rhs, Rounding::Trunc);
    }
}

/// See the [`div()`](#method.div) method.
impl Rem<Arbi> for Arbi {
    type Output = Arbi;

    #[inline]
    fn rem(mut self, rhs: Arbi) -> Arbi {
        if let Some(small) =
            Arbi::divrem_inline(&self, &rhs, true, self.is_negative())
        {
            return small;
        }
        Arbi::remainder_assign(&mut self, &rhs, Rounding::Trunc);
        self
    }
}

/// See the [`div()`](#method.div) method.
impl<'a> Rem<&'a Arbi> for Arbi {
    type Output = Arbi;

    #[inline]
    fn rem(mut self, rhs: &'a Arbi) -> Arbi {
        if let Some(small) =
            Arbi::divrem_inline(&self, rhs, true, self.is_negative())
        {
            return small;
        }
        Arbi::remainder_assign(&mut self, rhs, Rounding::Trunc);
        self
    }
}

/// See the [`div()`](#method.div) method.
impl<'a> Rem<&'a Arbi> for &Arbi {
    type Output = Arbi;

    fn rem(self, rhs: &'a Arbi) -> Arbi {
        Arbi::tdivide_remainder(self, rhs)
    }
}

/// See the [`div()`](#method.div) method.
impl RemAssign<Arbi> for Arbi {
    fn rem_assign(&mut self, rhs: Arbi) {
        Arbi::remainder_assign(self, &rhs, Rounding::Trunc);
    }
}

/// See the [`div()`](#method.div) method.
impl<'a> RemAssign<&'a Arbi> for Arbi {
    fn rem_assign(&mut self, rhs: &'a Arbi) {
        Arbi::remainder_assign(self, rhs, Rounding::Trunc);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The division algorithms that `ddivide()` does not (or does not
    /// directly) use, against `divrem()` and n = q d + r, 0 <= r < d.
    #[test]
    fn alternative_division_algorithms() {
        use crate::util::test::random_arbi;

        let bits = Digit::BITS as usize;
        let sizes = [
            1,
            bits,
            bits + 1,
            2 * bits,
            2 * bits + 1,
            3 * bits + 7,
            5 * bits,
        ];
        for &size_u in &sizes {
            for &size_v in &sizes {
                for _ in 0..4 {
                    let (u, v) = (random_arbi(size_u), random_arbi(size_v));
                    if v.is_zero() {
                        continue;
                    }
                    let (expected_q, expected_r) = u.divrem(&v);
                    assert_eq!(&expected_q * &v + &expected_r, u);
                    assert!(expected_r >= 0 && expected_r < v);

                    let (mut q, mut r) = (Arbi::zero(), Arbi::zero());
                    Arbi::div_algo_binary(&mut q, &mut r, &u, &v);
                    assert_eq!((&q, &r), (&expected_q, &expected_r));

                    if v.size() == 1 && !u.is_zero() {
                        let (mut q, mut r) = (Arbi::zero(), Arbi::zero());
                        q.vec.resize(u.size(), 0);
                        Arbi::div_algo_single(&mut q, &mut r, &u, &v);
                        assert_eq!((&q, &r), (&expected_q, &expected_r));

                        let mut q = Arbi::zero();
                        q.vec.resize(u.size(), 0);
                        let rem = Arbi::div_algo_digit(&mut q, &u, v.vec[0]);
                        assert_eq!(q, expected_q);
                        assert_eq!(expected_r, rem);
                    } else if u.size() >= v.size() {
                        let (mut q, mut r) = (Arbi::zero(), Arbi::zero());
                        Arbi::div_algo_knuth(&mut q, &mut r, &u, &v);
                        assert_eq!((&q, &r), (&expected_q, &expected_r));
                    }
                }
            }
        }
    }

    #[test]
    fn test_division_small() {
        let a = Arbi::from(10);
        let b = Arbi::from(-5);
        let c = Arbi::from(2);

        assert_eq!(&a / &c, 5);
        assert_eq!(&b / &c, -2);
        assert_eq!(&a / &b, -2);
    }

    #[test]
    fn test_division_assignment_small() {
        let mut a = Arbi::from(10);
        let b = Arbi::from(-5);

        a /= &b;
        assert_eq!(a, -2);

        let mut c = Arbi::from(49);
        c /= c.clone();
        assert_eq!(c, 1);
    }

    #[test]
    fn test_modulus_small() {
        let a = Arbi::from(10);
        let b = Arbi::from(3);

        assert_eq!(a % b, 1);
    }

    #[test]
    fn test_modulus_assignment_small() {
        let mut a = Arbi::from(10);
        let b = Arbi::from(3);
        a %= &b;
        assert_eq!(a, 1);

        let mut c = 49;
        c %= c;
        assert_eq!(c, 0);
    }
}

impl Arbi {
    /// Computes both the quotient and remainder of division of this `Arbi`
    /// object by another `Arbi` object and returns both the quotient and the
    /// remainder as a pair.
    ///
    /// In Rust, [integer division rounds towards zero](https://doc.rust-lang.org/reference/expressions/operator-expr.html#arithmetic-and-logical-binary-operators)
    /// and given `remainder = dividend % divisor`, `remainder` will have the
    /// same sign as the `dividend`. The behavior of division in this crate is
    /// consistent with that of division of integer primitive types.
    ///
    /// Generally speaking, division algorithms calculate both the quotient and
    /// remainder simultaneously. If you need both, it is best to ask for both
    /// in one step rather than use the / and % operators in turn.
    ///
    /// # Parameters
    /// - `other`: The divisor.
    ///
    /// # Panic
    ///
    /// <div class="warning">
    /// Panics if a division by zero attempt is detected, consistent with the
    /// built-in behavior of dividing a primitive integer value by zero.
    /// </div>
    ///
    /// # Return
    /// A pair of `Arbi` integers where the first element is the quotient and
    /// the second element is the remainder.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Assign};
    ///
    /// let num = Arbi::from_str_radix(
    ///     "100000000000000000000000000000000000000000000000000",
    ///     16,
    /// )
    /// .unwrap();
    /// let mut den =
    ///     Arbi::from_str_radix("40000000000000000000000000000000000000", 16)
    ///         .unwrap();
    ///
    /// let (quo, rem) = num.divrem(&den);
    /// assert_eq!(quo, 1125899906842624_u64);
    /// assert_eq!(rem, 0);
    ///
    /// if let Err(e) = den.assign_str_radix(
    ///     "-10b67ec03f7d363506c60c8c877b6f92be8f41518c16aa3187",
    ///     16,
    /// ) {
    ///     panic!("Parse error: {}", e);
    /// }
    ///
    /// let (quo, rem) = num.divrem(&den);
    /// let expected_rem = Arbi::from_str_radix(
    ///     "54e92bc47a9d2e49a6543c40fc47666d59b2c38caac071917",
    ///     16,
    /// )
    /// .unwrap();
    /// assert_eq!(quo, -15);
    /// assert_eq!(rem, expected_rem);
    ///
    /// // We can also use the / and % operators in turn to get the same result,
    /// // but that would involve two passes through the division algorithm.
    /// assert_eq!(&num / &den, -15);
    /// assert_eq!(&num % &den, expected_rem);
    /// ```
    ///
    /// Dividing an `Arbi` integer by zero panics:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let x = Arbi::from_str_radix("123456789", 10).unwrap();
    /// let (quo, rem) = x.divrem(&Arbi::zero());
    /// ```
    ///
    /// Dividing a primitive integer value by zero panics:
    /// ```should_panic
    /// #![allow(unconditional_panic)]
    /// let zero = 0;
    /// let x = -123456789 / zero;
    /// ```
    ///
    /// ## Complexity
    /// \\( O(m \cdot n) \\)
    pub fn divrem(&self, other: &Arbi) -> (Arbi, Arbi) {
        let mut quot: Arbi = Arbi::zero();
        let mut rem: Arbi = Arbi::zero();
        Self::tdivide(&mut quot, &mut rem, self, other);
        (quot, rem)
    }

    /// Computes both the quotient and remainder of division of this `Arbi`
    /// object by another `Arbi` object inplace, storing the quotient in `self`
    /// and the remainder in `other`.
    ///
    /// The quotient is rounded towards zero and the remainder has the same
    /// sign as the dividend, as with [`Arbi::divrem()`].
    ///
    /// # Panic
    /// Panics if `other` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let (mut a, mut b) = (Arbi::from(-8), Arbi::from(3));
    /// a.divrem_mut(&mut b);
    /// assert_eq!(a, -2);
    /// assert_eq!(b, -2);
    ///
    /// let (mut a, mut b) = (Arbi::from(8), Arbi::from(-3));
    /// a.divrem_mut(&mut b);
    /// assert_eq!(a, -2);
    /// assert_eq!(b, 2);
    /// ```
    ///
    /// Panics if `other` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    ///
    /// let mut x = Arbi::from(123456789);
    /// x.divrem_mut(&mut Arbi::zero());
    /// ```
    pub fn divrem_mut(&mut self, other: &mut Arbi) {
        Self::divide_remainder_assign(self, other, Rounding::Trunc);
    }
}

#[cfg(test)]
mod test_operand_sizes {
    use super::*;
    use crate::ops::div::DIV_RECURSIVE_CUTOFF;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};

    /// (dividend is negative, divisor is negative)
    const SIGNS: [(bool, bool); 4] =
        [(false, false), (true, true), (true, false), (false, true)];

    fn signed(magnitude: DDigit, negative: bool) -> Arbi {
        let x = Arbi::from(magnitude);
        if negative {
            -x
        } else {
            x
        }
    }

    fn assert_all_forms(n: &Arbi, d: &Arbi, q: &Arbi, r: &Arbi) {
        let (mut q_assign_ref, mut q_assign) = (n.clone(), n.clone());
        q_assign_ref /= d;
        q_assign /= d.clone();
        let (mut r_assign_ref, mut r_assign) = (n.clone(), n.clone());
        r_assign_ref %= d;
        r_assign %= d.clone();
        let (q_both, r_both) = n.divrem(d);

        let quotients = [
            q_both,
            q_assign,
            q_assign_ref,
            n.clone() / d.clone(),
            n.clone() / d,
            n / d,
        ];
        let remainders = [
            r_both,
            r_assign,
            r_assign_ref,
            n.clone() % d.clone(),
            n.clone() % d,
            n % d,
        ];
        for form in 0..quotients.len() {
            assert_eq!(&quotients[form], q, "form {}: {} / {}", form, n, d);
            assert_eq!(&remainders[form], r, "form {}: {} % {}", form, n, d);
        }
    }

    #[test]
    fn at_most_two_digits() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(0, DDigit::MAX);
        let mut magnitudes: Vec<DDigit> = vec![
            0,
            1,
            2,
            Digit::MAX as DDigit - 1,
            Digit::MAX as DDigit,
            Digit::MAX as DDigit + 1,
            Digit::MAX as DDigit + 2,
            DDigit::MAX >> 1,
            (DDigit::MAX >> 1) + 1,
            DDigit::MAX - 1,
            DDigit::MAX,
        ];
        for _ in 0..36 {
            let x = die.sample(&mut rng);
            magnitudes.push(x);
            magnitudes.push(x >> Digit::BITS);
            magnitudes.push(x >> (Digit::BITS + Digit::BITS / 2));
        }
        let divisors: Vec<DDigit> =
            magnitudes.iter().copied().filter(|&d| d != 0).collect();
        for &n in &magnitudes {
            for &d in &divisors {
                for (n_negative, d_negative) in SIGNS {
                    let q = signed(n / d, n_negative != d_negative);
                    let r = signed(n % d, n_negative);
                    assert_all_forms(
                        &signed(n, n_negative),
                        &signed(d, d_negative),
                        &q,
                        &r,
                    );
                }
            }
        }
    }

    /// random (n + m)-digit dividends / random n-digit divisors.
    fn check_divisor_size(n: usize, m: usize) {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(0, Digit::MAX);
        for leading_zeros in [0, 1, Digit::BITS / 2, Digit::BITS - 1] {
            for (a_negative, b_negative) in SIGNS {
                let mut b: Vec<Digit> =
                    (0..n).map(|_| die.sample(&mut rng)).collect();
                b[n - 1] |= 1 << (Digit::BITS - 1);
                b[n - 1] >>= leading_zeros;
                let mut a: Vec<Digit> =
                    (0..n + m).map(|_| die.sample(&mut rng)).collect();
                a[n + m - 1] |= 1;
                let a = Arbi::from_digits(a, a_negative);
                let b = Arbi::from_digits(b, b_negative);

                let (q, r) = a.divrem(&b);
                assert_eq!(&q * &b + &r, a, "{} {}", a, b);
                assert!(
                    Arbi::cmp_abs(&r, &b) == core::cmp::Ordering::Less,
                    "{} {}",
                    a,
                    b
                );
                assert_eq!(r.is_negative(), a.is_negative() && !r.is_zero());
                assert_all_forms(&a, &b, &q, &r);
            }
        }
    }

    #[test]
    fn divisors_with_and_without_leading_zeros() {
        for n in 2..=5_usize {
            for m in 0..=6_usize {
                check_divisor_size(n, m);
            }
        }
    }

    #[test]
    fn divisors_that_just_fit_or_exceed_the_stack_copy() {
        for n in DIV_STACK_DIGITS - 1..=DIV_STACK_DIGITS + 1 {
            for m in [0, 1, 2, DIV_RECURSIVE_CUTOFF + 3, n + 3] {
                check_divisor_size(n, m);
            }
        }
    }

    #[test]
    fn two_digit_divisors() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(0, Digit::MAX);
        for n in 1..=9_usize {
            for leading_zeros in [0, 1, Digit::BITS / 2, Digit::BITS - 1] {
                for pattern in 0..4 {
                    for (a_negative, b_negative) in SIGNS {
                        let d1 = match pattern {
                            0 | 3 => {
                                die.sample(&mut rng) | (1 << (Digit::BITS - 1))
                            }
                            1 => Digit::MAX,
                            _ => 1 << (Digit::BITS - 1),
                        } >> leading_zeros;
                        let d0 = match pattern {
                            0 => die.sample(&mut rng),
                            1 => Digit::MAX,
                            _ => 0,
                        };
                        let mut a: Vec<Digit> = (0..n)
                            .map(|_| match pattern {
                                0 | 3 => die.sample(&mut rng),
                                1 => Digit::MAX,
                                _ => 0,
                            })
                            .collect();
                        a[n - 1] |= 1;
                        let a = Arbi::from_digits(a, a_negative);
                        let b = Arbi::from_digits(vec![d0, d1], b_negative);

                        let (q, r) = a.divrem(&b);
                        assert_eq!(&q * &b + &r, a, "{} {}", a, b);
                        assert!(
                            Arbi::cmp_abs(&r, &b) == core::cmp::Ordering::Less,
                            "{} {}",
                            a,
                            b
                        );
                        assert_eq!(
                            r.is_negative(),
                            a.is_negative() && !r.is_zero()
                        );
                        assert_all_forms(&a, &b, &q, &r);

                        let multiple = &a * &b;
                        let (q, r) = multiple.divrem(&b);
                        assert_eq!(q, a);
                        assert!(r.is_zero());
                        assert_all_forms(&multiple, &b, &q, &r);
                        let below = &multiple.abs_ref() - Arbi::one();
                        let (q, r) = below.divrem(&b);
                        assert_eq!(&q * &b + &r, below, "{} {}", below, b);
                        assert!(
                            Arbi::cmp_abs(&r, &b) == core::cmp::Ordering::Less
                        );
                        assert_all_forms(&below, &b, &q, &r);
                    }
                }
            }
        }
    }

    #[test]
    fn one_digit_divisors() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(0, Digit::MAX);
        for n in 1..=9_usize {
            for leading_zeros in [0, 1, Digit::BITS / 2, Digit::BITS - 1] {
                for pattern in 0..3 {
                    for (a_negative, b_negative) in SIGNS {
                        let d = match pattern {
                            0 => {
                                die.sample(&mut rng) | (1 << (Digit::BITS - 1))
                            }
                            1 => Digit::MAX,
                            _ => 1 << (Digit::BITS - 1),
                        } >> leading_zeros;
                        let mut a: Vec<Digit> = (0..n)
                            .map(|_| match pattern {
                                0 => die.sample(&mut rng),
                                1 => Digit::MAX,
                                _ => 0,
                            })
                            .collect();
                        a[n - 1] |= 1;
                        let a = Arbi::from_digits(a, a_negative);
                        let b = Arbi::from_digits(vec![d], b_negative);

                        let (q, r) = a.divrem(&b);
                        assert_eq!(&q * &b + &r, a, "{} {}", a, b);
                        assert!(
                            Arbi::cmp_abs(&r, &b) == core::cmp::Ordering::Less,
                            "{} {}",
                            a,
                            b
                        );
                        assert_eq!(
                            r.is_negative(),
                            a.is_negative() && !r.is_zero()
                        );
                        assert_all_forms(&a, &b, &q, &r);
                    }
                }
            }
        }
    }

    #[test]
    fn remainder_of_long_dividend_is_not_left_with_its_capacity() {
        let d: Arbi = (Arbi::one() << (3 * Digit::BITS as usize)) - 1;
        for digits in [4_usize, 7, 50, 51, 52, 700] {
            let n: Arbi = (Arbi::one() << (digits * Digit::BITS as usize)) - 5;
            let (q, r) = n.divrem(&d);
            assert_eq!(&q * &d + &r, n);
            let max = d.size() + core::cmp::max(d.size(), DIV_STACK_DIGITS);
            assert!(r.capacity() <= max, "{}", r.capacity());
            assert!((&n % &d).capacity() <= max);
        }
    }

    #[test]
    fn owned_remainder_reuses_only_a_small_dividend() {
        for d_digits in 1..=2_usize {
            let d: Arbi =
                (Arbi::one() << (d_digits * Digit::BITS as usize)) - 3;
            let max = d.size() + core::cmp::max(d.size(), DIV_STACK_DIGITS);
            for capacity in [3, 10, max - 1, max, max + 1, max + 2, 4 * max] {
                for digits in [3, capacity.min(7), capacity] {
                    for negative in [false, true] {
                        let mut n = Arbi::with_capacity(capacity);
                        n += (Arbi::one() << (digits * Digit::BITS as usize))
                            - 5;
                        if negative {
                            n = -n;
                        }
                        let capacity = n.capacity();
                        let expected = &n % &d;
                        assert_eq!(&(&n / &d) * &d + &expected, n);

                        let mut assigned = n.clone();
                        assigned
                            .vec
                            .try_reserve_exact(capacity - assigned.size())
                            .unwrap();
                        let before = assigned.capacity();
                        assigned %= &d;
                        assert_eq!(assigned, expected);
                        assert_eq!(
                            assigned.is_negative(),
                            expected.is_negative()
                        );
                        if before <= max {
                            assert_eq!(assigned.capacity(), before);
                        } else {
                            assert!(assigned.capacity() <= max);
                        }

                        let owned = n % &d;
                        assert_eq!(owned, expected);
                        assert!(owned.capacity() <= max);
                    }
                }
            }
        }
    }

    #[test]
    fn in_place_forms_match_divrem() {
        for (a, b) in crate::util::test::division_operands() {
            let (q, r) = a.divrem(&b);
            assert_eq!(&q * &b + &r, a);

            let mut x = a.clone();
            x /= &b;
            assert_eq!(x, q, "a = {}, b = {}", a, b);
            assert!(!x.is_zero() || !x.is_negative());
            assert_eq!(a.clone() / &b, q);
            assert_eq!(a.clone() / b.clone(), q);

            let mut x = a.clone();
            x %= &b;
            assert_eq!(x, r, "a = {}, b = {}", a, b);
            assert!(!x.is_zero() || !x.is_negative());
            assert_eq!(a.clone() % &b, r);

            let (mut x, mut y) = (a.clone(), b.clone());
            x.divrem_mut(&mut y);
            assert_eq!(x, q, "a = {}, b = {}", a, b);
            assert_eq!(y, r, "a = {}, b = {}", a, b);
            assert!(!x.is_zero() || !x.is_negative());
            assert!(!y.is_zero() || !y.is_negative());
        }
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn divrem_mut_by_zero_panics() {
        Arbi::from(7).divrem_mut(&mut Arbi::zero());
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn quotient_assign_of_long_dividend_by_zero_panics() {
        let mut n: Arbi = Arbi::one() << (5 * Digit::BITS as usize);
        n /= Arbi::zero();
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn quotient_by_zero_panics() {
        let _ = Arbi::from(7) / Arbi::zero();
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn remainder_by_zero_panics() {
        let _ = Arbi::from(7) % Arbi::zero();
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn quotient_of_long_dividend_by_zero_panics() {
        let _ = (Arbi::one() << (5 * Digit::BITS as usize)) / Arbi::zero();
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn remainder_of_long_dividend_by_zero_panics() {
        let _ = -(Arbi::one() << (5 * Digit::BITS as usize)) % Arbi::zero();
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn quotient_of_short_dividend_ref_by_zero_ref_panics() {
        let _ = &Arbi::from(5) / &Arbi::zero();
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn remainder_of_short_dividend_ref_by_zero_ref_panics() {
        let _ = &Arbi::from(-5) % &Arbi::zero();
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn quotient_of_long_dividend_ref_by_zero_ref_panics() {
        let n = Arbi::one() << (5 * Digit::BITS as usize);
        let _ = &n / &Arbi::zero();
    }

    #[test]
    #[should_panic(expected = "Division by zero attempt.")]
    fn remainder_of_long_dividend_ref_by_zero_ref_panics() {
        let n = Arbi::one() << (5 * Digit::BITS as usize);
        let _ = &n % &Arbi::zero();
    }
}

#[cfg(test)]
mod test_div_by_reciprocal {
    use super::*;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use alloc::vec::Vec;

    const B_HALF: Digit = 1 << (Digit::BITS - 1);

    fn assert_div_2_by_1(u1: Digit, u0: Digit, d: Digit) {
        let v = Arbi::reciprocal_word(d);
        let u = ((u1 as DDigit) << Digit::BITS) | u0 as DDigit;
        let expected = ((u / d as DDigit) as Digit, (u % d as DDigit) as Digit);
        assert_eq!(
            Arbi::div_2_by_1(u1, u0, d, v),
            expected,
            "u1 = {}, u0 = {}, d = {}",
            u1,
            u0,
            d
        );
    }

    fn reciprocal_word_reference(d: Digit) -> Digit {
        (DDigit::MAX / d as DDigit) as Digit
    }

    #[test]
    fn reciprocal_word_matches_definition() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(Digit::MIN, Digit::MAX);
        let check = |d: Digit| {
            assert_eq!(
                Arbi::reciprocal_word(d),
                reciprocal_word_reference(d),
                "d = {}",
                d
            );
        };
        for top in 256..512 as Digit {
            let low_bits = Digit::BITS - 9;
            let base = top << low_bits;
            let mask = (1 << low_bits) - 1;
            for low in [0, 1, 2, mask / 2, mask / 2 + 1, mask - 1, mask] {
                check(base | low);
            }
            for _ in 0..200 {
                check(base | (die.sample(&mut rng) & mask));
            }
        }
        for shift in 0..Digit::BITS - 1 {
            for d in [
                B_HALF | (1 << shift),
                (B_HALF | (1 << shift)).wrapping_sub(1) | B_HALF,
                (B_HALF | (1 << shift)) + 1,
                Digit::MAX - (1 << shift),
            ] {
                check(d);
            }
        }
        for _ in 0..1000000 {
            check(die.sample(&mut rng) | B_HALF);
        }
    }

    #[test]
    fn reciprocal_word_extremes() {
        assert_eq!(Arbi::reciprocal_word(B_HALF), Digit::MAX);
        assert_eq!(Arbi::reciprocal_word(Digit::MAX), 1);
    }

    #[test]
    fn div_2_by_1_extremes() {
        for d in [B_HALF, B_HALF + 1, Digit::MAX - 1, Digit::MAX] {
            for u1 in [0, 1, d / 2, d - 2, d - 1] {
                for u0 in [0, 1, d - 1, d, d.wrapping_add(1), Digit::MAX] {
                    assert_div_2_by_1(u1, u0, d);
                }
            }
        }
    }

    #[test]
    fn div_2_by_1_smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(Digit::MIN, Digit::MAX);
        for _ in 0..100000 {
            let d = die.sample(&mut rng) | B_HALF;
            let u1 = die.sample(&mut rng) % d;
            let u0 = die.sample(&mut rng);
            assert_div_2_by_1(u1, u0, d);
        }
    }

    fn assert_is_reciprocal_word_3by2(v: Digit, d: DDigit) {
        let b_cubed_minus_1 = (Arbi::one() << (3 * Digit::BITS)) - Arbi::one();
        let b_plus_v = (Arbi::one() << Digit::BITS) + Arbi::from(v);
        let d = Arbi::from(d);
        assert!(&b_plus_v * &d <= b_cubed_minus_1, "v = {}, d = {}", v, d);
        assert!(
            (&b_plus_v + Arbi::one()) * &d > b_cubed_minus_1,
            "v = {}, d = {}",
            v,
            d
        );
    }

    fn assert_div_3_by_2(u2: Digit, u1: Digit, u0: Digit, d: DDigit) {
        let v =
            Arbi::reciprocal_word_3by2((d >> Digit::BITS) as Digit, d as Digit);
        assert_is_reciprocal_word_3by2(v, d);
        let u = Arbi::from_digits(vec![u0, u1, u2], false);
        let (q_actual, r_actual) = Arbi::div_3_by_2(u2, u1, u0, d, v);
        assert!(r_actual < d, "{} {} {} {}", u2, u1, u0, d);
        assert_eq!(
            Arbi::from(q_actual) * Arbi::from(d) + Arbi::from(r_actual),
            u,
            "{} {} {} {}",
            u2,
            u1,
            u0,
            d
        );
        let (q, r) = u.divrem(&Arbi::from(d));
        assert_eq!(q, q_actual);
        assert_eq!(r, r_actual);
    }

    #[test]
    fn reciprocal_word_3by2_extremes() {
        let b_half = (B_HALF as DDigit) << Digit::BITS;
        assert_eq!(Arbi::reciprocal_word_3by2(B_HALF, 0), Digit::MAX);
        assert_eq!(Arbi::reciprocal_word_3by2(Digit::MAX, Digit::MAX), 0);
        for d in [
            b_half,
            b_half + 1,
            b_half + Digit::MAX as DDigit,
            b_half + Digit::MAX as DDigit + 1,
            DDigit::MAX - Digit::MAX as DDigit - 1,
            DDigit::MAX - Digit::MAX as DDigit,
            DDigit::MAX - 1,
            DDigit::MAX,
        ] {
            assert_is_reciprocal_word_3by2(
                Arbi::reciprocal_word_3by2(
                    (d >> Digit::BITS) as Digit,
                    d as Digit,
                ),
                d,
            );
        }
    }

    #[test]
    fn div_3_by_2_extremes() {
        let b_half = (B_HALF as DDigit) << Digit::BITS;
        for d in [
            b_half,
            b_half + 1,
            b_half + Digit::MAX as DDigit,
            DDigit::MAX - Digit::MAX as DDigit,
            DDigit::MAX - 1,
            DDigit::MAX,
        ] {
            for high in [0, 1, d / 2, d - 2, d - 1] {
                for u0 in [0, 1, Digit::MAX - 1, Digit::MAX, d as Digit] {
                    assert_div_3_by_2(
                        (high >> Digit::BITS) as Digit,
                        high as Digit,
                        u0,
                        d,
                    );
                }
            }
        }
    }

    #[test]
    fn div_3_by_2_smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(DDigit::MIN, DDigit::MAX);
        let digit_die = get_uniform_die(Digit::MIN, Digit::MAX);
        for i in 0..100000_u32 {
            let mut d =
                die.sample(&mut rng) | ((B_HALF as DDigit) << Digit::BITS);
            if i % 8 == 0 {
                d = (d >> Digit::BITS) << Digit::BITS;
                if i % 16 == 0 {
                    d |= Digit::MAX as DDigit;
                }
            }
            let high = match i % 5 {
                0 => d - 1 - (die.sample(&mut rng) % d) % 4,
                _ => die.sample(&mut rng) % d,
            };
            let u0 = digit_die.sample(&mut rng);
            assert_div_3_by_2(
                (high >> Digit::BITS) as Digit,
                high as Digit,
                u0,
                d,
            );
        }
    }

    #[test]
    fn div_n_by_1_inplace_smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(Digit::MIN, Digit::MAX);
        let die_size = get_uniform_die(0usize, 12);
        let die_shift = get_uniform_die(0u32, Digit::BITS - 1);
        for i in 0..20000 {
            let divisor = ((die.sample(&mut rng)
                >> die_shift.sample(&mut rng))
                & !(i % 2))
                .max(1);
            let digits: Vec<Digit> = (0..die_size.sample(&mut rng))
                .map(|_| die.sample(&mut rng))
                .collect();
            let u = Arbi::from_digits(digits, false);
            let mut expected_q = u.clone();
            let expected_r =
                Arbi::div_algo_digit_inplace(&mut expected_q, divisor);
            let k = divisor.leading_zeros();
            let d = divisor << k;
            let mut q = u.clone();
            let r = Arbi::div_n_by_1_inplace(
                &mut q,
                d,
                Arbi::reciprocal_word(d),
                k,
            );
            assert_eq!(q, expected_q, "u = {}, divisor = {}", u, divisor);
            assert_eq!(r, expected_r, "u = {}, divisor = {}", u, divisor);
        }
    }
}

#[cfg(test)]
mod test_divrem {
    use super::*;
    use crate::base::BASE10;
    #[cfg(not(target_pointer_width = "64"))]
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::SDDigit;
    #[cfg(not(target_pointer_width = "64"))]
    use crate::{SDigit, SQDigit};

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn test_div_by_zero() {
        Arbi::from(10).divrem(&Arbi::zero());
    }

    #[test]
    fn test_misc() {
        let (quot, rem) = Arbi::from(10).divrem(&Arbi::from(-2));
        assert_eq!(quot, -5);
        assert_eq!(rem, 0);

        let (quot, rem) = Arbi::from(SDDigit::MIN).divrem(&Arbi::neg_one());
        assert_eq!(quot, 1 as DDigit + SDDigit::MAX as DDigit);
        assert_eq!(rem, 0);

        let (quot, rem) = Arbi::from(10).divrem(&Arbi::from(3));
        assert_eq!(quot, 3);
        assert_eq!(rem, 1);

        let (a_in, b_in) =
            (13565672763181344623_u128, 10964129492588451979_u128);
        let (quot, rem) = Arbi::from(a_in).divrem(&Arbi::from(b_in));
        assert_eq!(quot, a_in / b_in);
        assert_eq!(rem, a_in % b_in);
    }

    /* If Digit::BITS == 32, TRUE:
     * q_hat * vpp > Arbi::BASE * r_hat + u_norm[j+n-2]) and q_hat < Arbi::BASE */
    #[test]
    fn test_branch_a() {
        let a = Arbi::from_str_base("237634993259031120016359157450036169713011146626949272664357175750540350033099851627590", BASE10).unwrap();
        let b = Arbi::from_str_base("62391207566730956436059735556895094403209083705277492693463432131493682000515", BASE10).unwrap();

        let (quot, rem) = a.divrem(&b);

        assert_eq!(quot, 3808789772_i64);
        assert_eq!(rem, Arbi::from_str_base("16137245666917264679909410073093944632796496071688924192091054946917820895010", BASE10).unwrap());
    }

    /* If Digit::BITS == 32, TRUE:
     * q_hat * vpp > Arbi::BASE * r_hat + u_norm[j+n-2]) and q_hat == Arbi::BASE */
    #[test]
    fn test_branch_b() {
        let a =
            Arbi::from_str_base("1208925820177561948258300", BASE10).unwrap();
        let b = Arbi::from_str_base("281474976841724", BASE10).unwrap();

        let (quot, rem) = a.divrem(&b);

        assert_eq!(quot, 4294967295_u64);
        assert_eq!(rem, 281474976841720_u64);
    }

    #[test]
    fn test_negative_dividend_smaller_than_divisor() {
        let a = Arbi::from_digits(alloc::vec![1, 0, 0, 5], true);
        let b = Arbi::from_digits(alloc::vec![2, 0, 0, 5], false);
        let (quot, rem) = a.divrem(&b);
        assert_eq!(quot, Arbi::zero());
        assert!(!quot.is_negative());
        assert_eq!(rem, a);
    }

    #[test]
    fn test_add_back_step_of_knuth_algo_d() {
        let a = Arbi::from_str_base("1188654551471331072704702840834", BASE10)
            .unwrap();
        let b =
            Arbi::from_str_base("77371252455336267181195265", BASE10).unwrap();

        let (quot, rem) = a.divrem(&b);

        assert_eq!(quot, 15362);
        assert_eq!(rem, 77371252455336267181179904_u128);
    }

    #[cfg(not(target_pointer_width = "64"))]
    #[test]
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();

        let udist_sd =
            get_uniform_die(SDigit::MIN as SQDigit, SDigit::MAX as SQDigit);
        let udist_sdd =
            get_uniform_die(SDDigit::MIN as SQDigit, SDDigit::MAX as SQDigit);
        let udist_sqd = get_uniform_die(SQDigit::MIN, SQDigit::MAX);

        for _ in 0..i16::MAX {
            for (udist, mn) in &[
                (udist_sd, SDigit::MIN as SQDigit),
                (udist_sdd, SDDigit::MIN as SQDigit),
                (udist_sqd, SQDigit::MIN),
            ] {
                let (a_in, b_in) =
                    (udist.sample(&mut rng), udist.sample(&mut rng));
                let (a, b) = (Arbi::from(a_in), Arbi::from(b_in));

                if b == 0 {
                    // assert panic
                    continue;
                }
                if a == *mn && b == -1 {
                    continue;
                }

                let (quot, rem) = a.divrem(&b);

                assert_eq!(
                    quot,
                    a_in / b_in,
                    "Quot mismatch for a_in: {}, b_in: {}",
                    a_in,
                    b_in
                );
                assert_eq!(
                    rem,
                    a_in % b_in,
                    "Rem mismatch for a_in: {}, b_in: {}",
                    a_in,
                    b_in
                );
            }
        }
    }
}

/* !impl_arbi_div_for_primitive */
macro_rules! impl_arbi_div_for_primitive {
    ($(($signed_type:ty, $test_module:ident)),*) => {
        $(

impl Div<$signed_type> for Arbi {
    type Output = Self;
    #[allow(unused_comparisons)]
    fn div(mut self, other: $signed_type) -> Self {
        self /= other;
        self
    }
}

impl Div<&$signed_type> for Arbi {
    type Output = Self;
    fn div(self, other: &$signed_type) -> Self {
        self / (*other)
    }
}

impl Div<$signed_type> for &Arbi {
    type Output = Arbi;
    fn div(self, other: $signed_type) -> Arbi {
        self.clone() / other
    }
}

impl Div<&$signed_type> for &Arbi {
    type Output = Arbi;
    fn div(self, other: &$signed_type) -> Arbi {
        self.clone() / (*other)
    }
}

impl DivAssign<&$signed_type> for Arbi {
    fn div_assign(&mut self, other: &$signed_type) {
        (*self) /= *other;
    }
}

impl DivAssign<$signed_type> for Arbi {
    #[allow(unused_comparisons)]
    fn div_assign(&mut self, other: $signed_type) {
        match other.to_digits() {
            None => panic!("Division by zero attempt."),
            Some(v) => {
                let v_len: usize = length_digits(&v);
                Self::divide_assign_digits(
                    self,
                    &v[..v_len],
                    other < 0,
                    Rounding::Trunc,
                );
            }
        }
    }
}

impl Rem<$signed_type> for Arbi {
    type Output = Self;
    #[allow(unused_comparisons)]
    fn rem(self, other: $signed_type) -> Self {
        match other.to_digits() {
            None => panic!("Division by zero attempt."),
            Some(v) => {
                let v_len: usize = length_digits(&v);
                let mut quo = Arbi::zero();
                let mut rem = Arbi::zero();
                Self::ddivide(
                    &mut quo,
                    &mut rem,
                    &self.vec,
                    &v[..v_len],
                    self.is_negative(),
                    other < 0,
                );
                rem
            }
        }
    }
}

impl Rem<&$signed_type> for Arbi {
    type Output = Self;
    fn rem(self, other: &$signed_type) -> Self {
        self % (*other)
    }
}

impl Rem<$signed_type> for &Arbi {
    type Output = Arbi;
    fn rem(self, other: $signed_type) -> Arbi {
        self.clone() % other
    }
}

impl Rem<&$signed_type> for &Arbi {
    type Output = Arbi;
    fn rem(self, other: &$signed_type) -> Arbi {
        self.clone() % (*other)
    }
}

impl RemAssign<&$signed_type> for Arbi {
    fn rem_assign(&mut self, other: &$signed_type) {
        (*self) %= *other;
    }
}

impl RemAssign<$signed_type> for Arbi {
    #[allow(unused_comparisons)]
    fn rem_assign(&mut self, other: $signed_type) {
        match other.to_digits() {
            None => panic!("Division by zero attempt."),
            Some(v) => {
                let v_len: usize = length_digits(&v);
                let mut quo = Arbi::zero();
                let mut rem = Arbi::zero();
                Self::ddivide(
                    &mut quo,
                    &mut rem,
                    &self.vec,
                    &v[..v_len],
                    self.is_negative(),
                    other < 0,
                );
                *self = rem;
            }
        }
    }
}

impl Div<Arbi> for $signed_type {
    type Output = Arbi;
    fn div(self, other: Arbi) -> Self::Output {
        self / &other
    }
}

impl Div<&Arbi> for $signed_type {
    type Output = Arbi;
    fn div(self, other: &Arbi) -> Self::Output {
        let num = Arbi::from(self);
        num / other
    }
}

impl Div<Arbi> for &$signed_type {
    type Output = Arbi;
    fn div(self, other: Arbi) -> Self::Output {
        (*self) / other
    }
}

impl Div<&Arbi> for &$signed_type {
    type Output = Arbi;
    fn div(self, other: &Arbi) -> Self::Output {
        (*self) / other
    }
}

impl Rem<Arbi> for $signed_type {
    type Output = Arbi;
    fn rem(self, other: Arbi) -> Self::Output {
        self % &other
    }
}

impl Rem<&Arbi> for $signed_type {
    type Output = Arbi;
    fn rem(self, other: &Arbi) -> Self::Output {
        let num = Arbi::from(self);
        num % other
    }
}

impl Rem<Arbi> for &$signed_type {
    type Output = Arbi;
    fn rem(self, other: Arbi) -> Self::Output {
        (*self) % other
    }
}

impl Rem<&Arbi> for &$signed_type {
    type Output = Arbi;
    fn rem(self, other: &Arbi) -> Self::Output {
        (*self) % other
    }
}

#[cfg(test)]
mod $test_module {
    use super::*;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::{SDDigit, SDigit};

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn test_div_by_zero() {
        let zero = 0 as $signed_type;
        let n = Arbi::from(-123456789);
        let _ = n / zero;
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn test_rem_by_zero() {
        let zero = 0 as $signed_type;
        let n = Arbi::from(-123456789);
        let _ = n % zero;
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn test_div_by_zero_ref() {
        let zero = 0 as $signed_type;
        let n = Arbi::from(-123456789);
        let _ = &n / zero;
    }

    #[test]
    #[should_panic = "Division by zero attempt."]
    fn test_rem_by_zero_ref() {
        let zero = 0 as $signed_type;
        let n = Arbi::from(-123456789);
        let _ = &n % zero;
    }

    macro_rules! test_div_rem {
        ($lhs:expr, $r:expr) => {{
            if ($lhs as i128 == i128::MIN) && ($r as i128 == -1) {
                continue;
            }

            let mut lhs_arbi = Arbi::from($lhs);
            let expected_div = $lhs as SDDigit / $r as SDDigit;
            let expected_rem = $lhs as SDDigit % $r as SDDigit;

            assert_eq!(&lhs_arbi / $r, expected_div);
            assert_eq!(&lhs_arbi % $r, expected_rem);
            assert_eq!(lhs_arbi.clone() / $r, expected_div);
            assert_eq!(lhs_arbi.clone() % $r, expected_rem);

            let mut lhs_arbi_clone = lhs_arbi.clone();
            lhs_arbi_clone /= $r;
            assert_eq!(lhs_arbi_clone, expected_div);
            lhs_arbi %= $r;
            assert_eq!(lhs_arbi, expected_rem);
        }};
    }

    #[test]
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die_sdigit = get_uniform_die(SDigit::MIN, SDigit::MAX);
        let die_sddigit = get_uniform_die(SDDigit::MIN, SDDigit::MAX);
        // let die_sqdigit = get_uniform_die(SQDigit::MIN, SQDigit::MAX);
        let die = get_uniform_die(<$signed_type>::MIN, <$signed_type>::MAX);
        for _ in 0..i16::MAX {
            let r = die.sample(&mut rng);
            if !fits_in_i64(r) {
                continue;
            }
            if r == 0 {
                continue;
            }

            let lhs = die_sdigit.sample(&mut rng);
            test_div_rem!(lhs, r);

            let lhs = die_sddigit.sample(&mut rng);
            test_div_rem!(lhs, r);

            // let lhs = die_sqdigit.sample(&mut rng);
            // test_div_rem!(lhs, r);
        }
    }

    macro_rules! test_div_rem_prim_lhs {
        ($lhs:expr, $rhs:expr) => {{
            if $rhs == 0 {
                continue;
            }
            let rhs_arbi = Arbi::from($rhs);
            let expected_div = $lhs as SDDigit / $rhs as SDDigit;
            let expected_rem = $lhs as SDDigit % $rhs as SDDigit;
            assert_eq!($lhs / &rhs_arbi, expected_div);
            assert_eq!($lhs % &rhs_arbi, expected_rem);
            assert_eq!($lhs / rhs_arbi.clone(), expected_div);
            assert_eq!($lhs % rhs_arbi, expected_rem);
        }};
    }

    #[test]
    fn smoke_primitive_on_lhs() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(<$signed_type>::MIN, <$signed_type>::MAX);
        let die_sdigit = get_uniform_die(SDigit::MIN, SDigit::MAX);
        let die_sddigit = get_uniform_die(SDDigit::MIN, SDDigit::MAX);
        // let die_sqdigit = get_uniform_die(SQDigit::MIN, SQDigit::MAX);
        for _ in 0..i16::MAX {
            let lhs = die.sample(&mut rng);
            if !fits_in_i64(lhs) {
                continue;
            }

            // let rhs = die_sqdigit.sample(&mut rng);
            // test_div_rem_prim_lhs!(lhs, rhs);

            let rhs = die_sddigit.sample(&mut rng);
            test_div_rem_prim_lhs!(lhs, rhs);

            let rhs = die_sdigit.sample(&mut rng);
            test_div_rem_prim_lhs!(lhs, rhs);
        }
    }
}

        )*
    }
}
/* impl_arbi_div_for_primitive! */

impl_arbi_div_for_primitive![
    (i8, test_i8),
    (u8, test_u8),
    (i16, test_i16),
    (u16, test_u16),
    (i32, test_i32),
    (u32, test_u32),
    (i64, test_i64),
    (u64, test_u64),
    (i128, test_i128),
    (u128, test_u128),
    (isize, test_isize),
    (usize, test_usize)
];

#[allow(dead_code)]
pub(crate) fn fits_in_i128<T>(num: T) -> bool
where
    T: PartialOrd + Copy + core::convert::TryInto<i128>,
{
    num.try_into().is_ok()
}

#[allow(dead_code)]
pub(crate) fn fits_in_i64<T>(num: T) -> bool
where
    T: PartialOrd + Copy + core::convert::TryInto<i64>,
{
    num.try_into().is_ok()
}
