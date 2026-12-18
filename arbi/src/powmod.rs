//! Modular exponentiation.
//!
//! In the comments below, MCA denotes Modern Computer Arithmetic by Brent and
//! Zimmermann. HAC denotes Handbook of Applied Cryptography by Menezes et al.

#![allow(non_snake_case)]

use crate::comparisons::s_cmp_aligned;
use crate::ops::add::impls::{
    s_iadd, s_iadd_digit, s_isub_aligned, s_sub_aligned,
};
use crate::ops::div::divrem_scratch_size;
use crate::ops::div::impls::s_divrem;
use crate::ops::mul::impls::{
    s_add_muldigit_aligned, s_mul_aligned, s_mul_general,
};
use crate::ops::mul::square::s_square;
use crate::ops::mul::{
    aligned_scratch_size, scratch_size, square_scratch_size,
};
use crate::ops::shl::impls::s_ishl;
use crate::ops::shr::impls::{s_ishr, s_shr};
use crate::{Arbi, BitCount, DDigit, Digit};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

/*
Cutoff unit = `Digit`
*/
pub(crate) const POWMOD_REDC_CUTOFF: usize = 140;
pub(crate) const POWMOD_INTERLEAVED_CUTOFF: usize = 12;
/// Max window size `k` used by sliding window exponentiation. Precomputed
/// table of odd powers has `2^(k - 1)` residues.
const POWMOD_MAX_WINDOW: u32 = 8;

/// Arithmetic on residues modulo a fixed modulus with `n` digits. A residue is
/// stored in exactly `n` digits.
pub(crate) trait ResidueMul {
    /// r <- a * b
    fn mul(&mut self, r: &mut [Digit], a: &[Digit], b: &[Digit]);
    /// r <- a^2
    fn square(&mut self, r: &mut [Digit], a: &[Digit]);
}

/* Montgomery */

/*
See MCA Section 2.5 Modular Division and Inversion: "To compute 1/b mod N, we
use a p-adic version of the iteration (4.5):

    x_{j+1} = x_j + x_j (1 - b x_j) mod p^k.    (2.3)

...
"

Below, p = 2, and iterate until k hits Digit::BITS.
*/
/// Return `1 / b mod 2^Digit::BITS`. Assumes `b` odd.
fn inverse_mod_base(b: Digit) -> Digit {
    debug_assert!(b & 1 == 1);
    // x_1 = b approximates 1/b to 2-adic precision l = 2
    let mut x = b;
    let mut l = 2;
    while l < Digit::BITS {
        // x_{j+1} <- x_j (2 - b x_j) mod 2^k, k = 2l
        x = x.wrapping_mul((2 as Digit).wrapping_sub(b.wrapping_mul(x)));
        l *= 2;
    }
    debug_assert_eq!(b.wrapping_mul(x), 1);
    x
}

/// µ = -N^{-1} mod β (m' in HAC), for odd N.
pub(crate) fn s_montgomery_mu(N: &[Digit]) -> Digit {
    // µ = -N^{-1} mod β only depends on N mod β
    inverse_mod_base(N[0]).wrapping_neg()
}

/// Montgomery arithmetic modulo an odd N with n digits, for λ = β^n. See MCA
/// Section 2.4.2.
///
/// Residues in Montgomery form: A' = λ A mod N, fully reduced.
pub(crate) struct Montgomery<'a> {
    /// N, odd, n digits
    N: &'a [Digit],
    /// µ = -N^{-1} mod β (m' in HAC)
    mu: Digit,
    /// C, 2n digits
    C: Vec<Digit>,
    scratch: Vec<Digit>,
    /// Multiply and square with `mul_interleaved()`
    interleaved: bool,
}

impl<'a> Montgomery<'a> {
    pub(crate) fn new(N: &'a [Digit], interleaved: bool) -> Self {
        Self::with_mu(N, s_montgomery_mu(N), interleaved)
    }

    /// `new()`, with µ = `s_montgomery_mu(N)` already computed.
    pub(crate) fn with_mu(
        N: &'a [Digit],
        mu: Digit,
        interleaved: bool,
    ) -> Self {
        let n = N.len();
        debug_assert!(n >= 1 && N[0] & 1 == 1 && N[n - 1] != 0);
        debug_assert_eq!(mu, s_montgomery_mu(N));
        Self {
            N,
            interleaved,
            mu,
            C: vec![0; 2 * n],
            scratch: vec![
                0;
                core::cmp::max(
                    aligned_scratch_size(n),
                    square_scratch_size(n)
                )
            ],
        }
    }

    /*
    MCA Algorithm 2.6 REDC (quadratic non-interleaved version). The c_i form the
    current base-β decomposition of C, i.e., they are defined by
    C = sum_{0}^{2n-1} c_i β^i.
    Input: 0 <= C < β^{2n}, N < β^n, µ <- -N^{-1} mod β, (β, N) = 1
    Output: 0 <= R < β^n such that R = C β^{-n} mod N
        1:  for i from 0 to n - 1 do
        2:      q_i <- µ c_i mod β
        3:      C <- C + q_i N β^i
        4:  R <- C β^{-n}
        5:  if R >= β^n then return R - N else return R.

    MCA Algoritm 2.6 corresponds to HAC Algorithm 14.32 Montgomery reduction,
    which assumes C < β^n N and has last steps
        4. If A >= m then A <- A − m.
        5. Return(A).
    such that the output is fully reduced.
    */
    /// In: C = self.C, 0 <= C < β^n N
    /// Out: R = C β^{-n} mod N, 0 <= R < N
    fn redc(&mut self, R: &mut [Digit]) {
        let N = self.N;
        let mu = self.mu;
        let n = N.len();
        let C = &mut self.C[..];
        // "Still at step 4, we have
        // C < β^{2n} + (β - 1) N (1 + β + ... + β^{n-1}) = β^{2n} +
        // N (β^n - 1)". carry is out of c_{i+n-1}, later added to c_{i+n};
        // after all this, carry is digit 2n of C. After (3), C might need
        // 2n + 1 digits.
        let mut carry = false;
        // 1:  for i from 0 to n - 1 do
        for i in 0..n {
            // 2: q_i <- µ c_i mod β
            let q_i = mu.wrapping_mul(C[i]);
            // 3: C <- C + q_i N β^i
            let k = s_add_muldigit_aligned(&mut C[i..i + n], N, q_i);
            let (sum, overflow_1) = C[i + n].overflowing_add(k);
            let (sum, overflow_2) = sum.overflowing_add(carry as Digit);
            C[i + n] = sum;
            carry = overflow_1 | overflow_2;
        }
        // 4: R <- C β^{-n}
        // R = carry β^n + (c_{2n-1} ... c_n)
        let R_low = &C[n..];
        // 5: if R >= N then Return(R - N) else Return(R) (HAC 14.32, steps
        // 4-5)
        if carry || s_cmp_aligned(R_low, N) != Ordering::Less {
            let borrow = s_sub_aligned(R, R_low, N);
            debug_assert_eq!(borrow, carry);
        } else {
            R.copy_from_slice(R_low);
        }
    }

    /// In: A, n digits, 0 <= A < N
    /// Out: R = A β^{-n} mod N, 0 <= R < N
    pub(crate) fn redc_residue(&mut self, R: &mut [Digit], A: &[Digit]) {
        let n = self.N.len();
        self.C[..n].copy_from_slice(A);
        self.C[n..].fill(0);
        self.redc(R);
    }
}

impl Montgomery<'_> {
    /*
    HAC Algorithm 14.36 Montgomery multiplication

    INPUT: integers m = (m_{n-1} ... m_1 m_0)_b, x = (x_{n-1} ... x_1 x_0)_b,
    y = (y_{n-1} ... y_1 y_0)_b with 0 <= x, y < m, R = b^n with gcd(m, b) = 1,
    and m' = -m^{-1} mod b.
    OUTPUT: x y R^{-1} mod m.
        1.  A <- 0. (Notation: A = (a_n a_{n-1} ... a_1 a_0)_b.)
        2.  For i from 0 to (n - 1) do the following:
                2.1 u_i <- (a_0 + x_i y_0) m' mod b.
                2.2 A <- (A + x_i y + u_i m) / b.
        3.  If A >= m then A <- A - m.
        4.  Return(A).

    14.37 Note: "Suppose at the ith iteration of step 2 that 0 <= A < 2m - 1.
    Step 2.2 replaces A with (A + x_i y + u_i m) / b; ... Hence, A < 2m - 1,
    justifying step 3."

    Koc, Acar, and Kaliski: "Analyzing and Comparing Montgomery Multiplication
    Algorithms". Their FIOS Method (Section 6) aids steps 2.1 and 2.2. "This
    method integrates the two inner loops of the CIOS method into one by
    computing the multiplications and additions in the same loop... In this
    case, t_0 must be computed before entering into the loop since m depends on
    this value which corresponds to unrolling the rst iteration of the loop for
    j = 0".
        for i=0 to s-1
            (C,S) := t[0] + a[0]*b[i]
            ADD(t[1],C)
            m := S*n'[0] mod W
            (C,S) := S + m*n[0]
            for j=1 to s-1
                (C,S) := t[j] + a[j]*b[i] + C
                ADD(t[j+1],C)
                (C,S) := S + m*n[j]
                t[j-1] := S
            (C,S) := t[s] + C
            t[s-1] := S
            t[s] := t[s+1] + C
            t[s+1] := 0

    In the notation of Algorithm 14.36, t is A, a[j]*b[i] is x_i y_j, m is u_i,
    n is m, n'[0] is m', s is n, and W is b.

    "The use of the ADD function is required in the inner j-loop since there are
    two distinct carries, one arising from the multiplication of a_j b_i and the
    other from the multiplication of m n_j."

    Loop from FIOS except body step 2.2 computed from its def'n, digit-by-digit.
    */
    /// In: 0 <= x, y < m, m = self.N, m' = self.mu
    /// Out: r = A = x y R^{-1} mod m, 0 <= A < m
    fn mul_interleaved(&mut self, r: &mut [Digit], x: &[Digit], y: &[Digit]) {
        let n = self.N.len();
        let A = &mut self.C[..=n];
        s_mul_interleaved(A, x, y, self.N, self.mu);
        r.copy_from_slice(&A[..n]);
    }
}

/// HAC Algorithm 14.36 Montgomery multiplication.
///
/// In: 0 <= x, y < m, each with n digits, m' = -m^{-1} mod b. A has n + 1
/// digits.
/// Out: A = x y R^{-1} mod m, 0 <= A < m, a_n = 0
pub(crate) fn s_mul_interleaved(
    A: &mut [Digit],
    x: &[Digit],
    y: &[Digit],
    m: &[Digit],
    m_prime: Digit,
) {
    let n = m.len();
    debug_assert!(x.len() == n && y.len() == n && A.len() == n + 1);
    // 1. A <- 0. (Notation: A = (a_n a_{n-1} ... a_1 a_0)_b.)
    A.fill(0);
    // 2. For i from 0 to (n - 1) do the following:
    for &x_i in x {
        let x_i = x_i as DDigit;
        // 2.1 u_i <- (a_0 + x_i y_0) m' mod b.
        let t = A[0] as DDigit + x_i * y[0] as DDigit;
        let u_i = (t as Digit).wrapping_mul(m_prime) as DDigit;
        // 2.2 A <- (A + x_i y + u_i m) / b.
        // With j as digit index
        // k1 is the carry of a_j + x_i y_j + k1 (the carry "arising from
        // the multiplication of a_j b_i")
        // k2 is the carry of its low digit + u_i m_j + k2 (the carry "from
        // the multiplication of m n_j").
        // Each sum <= (b - 1) + (b - 1)^2 + (b - 1) = b^2 - 1.
        // Digit j of A + x_i y + u_i m stored via a_{j-1} ("t[j-1] := S")
        // (the division by b).
        let mut k1 = (t >> Digit::BITS) as Digit;
        let t = (t as Digit) as DDigit + u_i * m[0] as DDigit;
        debug_assert_eq!(t as Digit, 0);
        let mut k2 = (t >> Digit::BITS) as Digit;
        for j in 1..n {
            let t = A[j] as DDigit + x_i * y[j] as DDigit + k1 as DDigit;
            k1 = (t >> Digit::BITS) as Digit;
            let t =
                (t as Digit) as DDigit + u_i * m[j] as DDigit + k2 as DDigit;
            k2 = (t >> Digit::BITS) as Digit;
            A[j - 1] = t as Digit;
        }
        let t = A[n] as DDigit + k1 as DDigit + k2 as DDigit;
        A[n - 1] = t as Digit;
        A[n] = (t >> Digit::BITS) as Digit;
    }
    // 3. If A >= m then A <- A - m.
    // From note 14.37, A < 2m - 1 ==> a_n <= 1
    if A[n] != 0 || s_cmp_aligned(&A[..n], m) != Ordering::Less {
        let borrow = s_isub_aligned(&mut A[..n], m);
        debug_assert_eq!(borrow as Digit, A[n]);
        A[n] = 0;
    }
    // 4. Return(A).
}

// MontgomeryMul(A', B') = (A' B') / λ mod N from MCA Section 2.4.2. Either
// REDC is used or 14.36 from HAC.
//
// MontgomeryMul(A', B') = A' B' / λ mod N (MCA Section 2.4.2), computed either
// as REDC(A' B'), or by HAC Algorithm 14.36.
//
// From HAC 14.40 Remark:
// "Algorithm 14.36 (Montgomery multiplication) takes as input two n-digit
// numbers and then proceeds to interleave the multiplication and reduction
// steps. Because of this, Algorithm 14.36 is not able to take advantage of the
// special case where the input integers are equal (i.e., squaring). On the
// other hand, Algorithm 14.32 (Montgomery reduction) assumes as input the
// product of two integers, each of which has at most n digits. Since Algorithm
// 14.32 is independent of multiple-precision multiplication, a faster squaring
// algorithm such as Algorithm 14.16 may be used prior to the reduction step."
//
// However, for a small number of digits, the more basic loop from 14.36
// appears to measure faster.
impl ResidueMul for Montgomery<'_> {
    fn mul(&mut self, r: &mut [Digit], a: &[Digit], b: &[Digit]) {
        if self.interleaved {
            self.mul_interleaved(r, a, b);
        } else {
            s_mul_aligned(&mut self.C, a, b, &mut self.scratch);
            self.redc(r);
        }
    }

    fn square(&mut self, r: &mut [Digit], a: &[Digit]) {
        if self.interleaved {
            self.mul_interleaved(r, a, a);
        } else {
            s_square(&mut self.C, a, &mut self.scratch);
            self.redc(r);
        }
    }
}

/* Reduction by division */

/// Residues are fully reduced. Modulus N has n >= 2 digits.
struct Classical {
    /// 2^shift N, MSB set
    N_shifted: Vec<Digit>,
    shift: u32,
    /// C, 2n digits
    C: Vec<Digit>,
    /// n + 1 digits
    q: Vec<Digit>,
    mul_scratch: Vec<Digit>,
    div_scratch: Vec<Digit>,
}

impl Classical {
    fn new(N: &[Digit]) -> Self {
        let n = N.len();
        debug_assert!(n >= 2 && N[n - 1] != 0);
        let (N_shifted, shift) = s_normalized_modulus(N);
        Self {
            N_shifted,
            shift,
            C: vec![0; 2 * n],
            q: vec![0; n + 1],
            mul_scratch: vec![
                0;
                core::cmp::max(
                    aligned_scratch_size(n),
                    square_scratch_size(n)
                )
            ],
            div_scratch: vec![0; divrem_scratch_size(n, n)],
        }
    }

    /// In: C = self.C, with 0 <= C < N^2
    /// Out: r = C mod N.
    fn reduce(&mut self, r: &mut [Digit]) {
        s_reduce_by_division(
            r,
            &mut self.C,
            &mut self.q,
            &self.N_shifted,
            self.shift,
            &mut self.div_scratch,
        );
    }
}

/// 2^shift N with MSB set, and shift, for N with nonzero MSD
pub(crate) fn s_normalized_modulus(N: &[Digit]) -> (Vec<Digit>, u32) {
    let shift = N[N.len() - 1].leading_zeros();
    let mut N_shifted = N.to_vec();
    if shift > 0 {
        s_ishl(&mut N_shifted, shift);
    }
    (N_shifted, shift)
}

/// In: C (2n digits), with 0 <= C < N^2. N_shifted = 2^shift N (n >= 2 digits,
///     MSB set). q has n + 1 digit, div_scratch has `divrem_scratch_size(n, n)`
///     digits.
/// Out: r = C mod N (n digits).
pub(crate) fn s_reduce_by_division(
    r: &mut [Digit],
    C: &mut [Digit],
    q: &mut [Digit],
    N_shifted: &[Digit],
    shift: u32,
    div_scratch: &mut [Digit],
) {
    let n = N_shifted.len();
    // C < N^2 ==> 2^shift C < (2^shift N) N < β^n (2^shift N) ==> shifted
    // C has 2n digits and the quotient has n digits (by normalized
    // modulus).
    if shift > 0 {
        let out = s_ishl(C, shift);
        debug_assert_eq!(out, 0);
    }
    s_divrem(q, C, N_shifted, div_scratch);
    // (2^shift C) mod (2^shift N) = 2^shift (C mod N)
    if shift > 0 {
        s_shr(r, &C[..n], shift);
    } else {
        r.copy_from_slice(&C[..n]);
    }
}

impl ResidueMul for Classical {
    fn mul(&mut self, r: &mut [Digit], a: &[Digit], b: &[Digit]) {
        s_mul_aligned(&mut self.C, a, b, &mut self.mul_scratch);
        self.reduce(r);
    }

    fn square(&mut self, r: &mut [Digit], a: &[Digit]) {
        s_square(&mut self.C, a, &mut self.mul_scratch);
        self.reduce(r);
    }
}

/* Single-digit modulus */

/// Residues are fully reduced. Modulus N has one digit.
///
/// Reductions using DIV2BY1, which expects normalized divisor d (B/2 <= d < B).
/// "To also handle unnormalised divisors, we select a shift count k such that
/// B/2 <= 2^k d < B. Alg. 7 can then be applied to the shifted operands 2^k U
/// and 2^k d. The quotient is unchanged by this transformation, while the
/// resulting remainder has to be shifted k bits right at the end."
#[derive(Clone, Copy)]
pub(crate) struct SingleDigit {
    /// d = 2^k N, B/2 <= d < B
    d: Digit,
    /// v = RECIPROCAL_WORD(d)
    v: Digit,
    /// Shift count k
    k: u32,
}

impl SingleDigit {
    pub(crate) fn new(N: Digit) -> Self {
        debug_assert!(N != 0);
        let k = N.leading_zeros();
        let d = N << k;
        Self {
            d,
            v: Arbi::reciprocal_word(d),
            k,
        }
    }

    /// a b mod N, for a, b < N
    #[inline]
    pub(crate) fn mulmod(&self, a: Digit, b: Digit) -> Digit {
        // <u_1, u_0> = 2^k a b. a b < N^2 ==> 2^k a b < d N < d B ==>
        // u_1 < d (which DIV2BY1 needs).
        let u = ((a as DDigit) * (b as DDigit)) << self.k;
        let (_, r) = Arbi::div_2_by_1(
            (u >> Digit::BITS) as Digit,
            u as Digit,
            self.d,
            self.v,
        );
        r >> self.k
    }

    /*
    MCA Algorithm 2.12 LeftToRightBinaryExp
    Input: a, e, N positive integers
    Output: x = a^e mod N
        1: let (e_l e_{l-1} ... e_1 e_0) be the binary representation of e,
           with e_l = 1
        2: x <- a
        3: for i from l - 1 downto 0 do
        4:     x <- x^2 mod N
        5:     if e_i = 1 then x <- a x mod N.
    */
    /// a^e mod N, for e >= 1 and a < N.
    fn pow(&self, a: Digit, e: Digit) -> Digit {
        debug_assert!(e != 0);
        // 1: let (e_l e_{l-1} ... e_1 e_0) be the binary representation of e,
        // with e_l = 1
        let l = Digit::BITS - 1 - e.leading_zeros();
        // 2: x <- a
        let mut x = a;
        // 3: for i from l - 1 downto 0 do
        for i in (0..l).rev() {
            // 4: x <- x^2 mod N
            x = self.mulmod(x, x);
            // 5: if e_i = 1 then x <- a x mod N
            if (e >> i) & 1 != 0 {
                x = self.mulmod(a, x);
            }
        }
        x
    }
}

impl ResidueMul for SingleDigit {
    fn mul(&mut self, r: &mut [Digit], a: &[Digit], b: &[Digit]) {
        r[0] = self.mulmod(a[0], b[0]);
    }

    fn square(&mut self, r: &mut [Digit], a: &[Digit]) {
        r[0] = self.mulmod(a[0], a[0]);
    }
}

/* Modulus a power of two */

/// Residues modulo 2^s are fully reduced, in
/// w = ceil(s / Digit::BITS) digits.
/// Reduction masks off bits at and above bit `s`.
struct PowerOfTwo {
    /// Masks the MSD to keep only bits below s.
    mask: Digit,
    /// 2w digits
    c: Vec<Digit>,
    scratch: Vec<Digit>,
}

impl PowerOfTwo {
    /// s = digits * Digit::BITS + bits >= 1, with bits < Digit::BITS
    fn new(digits: usize, bits: u32) -> Self {
        debug_assert!(bits < Digit::BITS && (digits > 0 || bits > 0));
        let w = digits + (bits > 0) as usize;
        Self {
            mask: s_top_mask(bits),
            c: vec![0; 2 * w],
            scratch: vec![
                0;
                core::cmp::max(
                    aligned_scratch_size(w),
                    square_scratch_size(w)
                )
            ],
        }
    }
}

impl ResidueMul for PowerOfTwo {
    fn mul(&mut self, r: &mut [Digit], a: &[Digit], b: &[Digit]) {
        let w = r.len();
        if w == 1 {
            r[0] = a[0].wrapping_mul(b[0]) & self.mask;
        } else {
            s_mul_aligned(&mut self.c, a, b, &mut self.scratch);
            r.copy_from_slice(&self.c[..w]);
            r[w - 1] &= self.mask;
        }
    }

    fn square(&mut self, r: &mut [Digit], a: &[Digit]) {
        let w = r.len();
        if w == 1 {
            r[0] = a[0].wrapping_mul(a[0]) & self.mask;
        } else {
            s_square(&mut self.c, a, &mut self.scratch);
            r.copy_from_slice(&self.c[..w]);
            r[w - 1] &= self.mask;
        }
    }
}

/// Mask for MSD of a residue modulo.
/// 2^(k Digit::BITS + bits).
#[inline]
fn s_top_mask(bits: u32) -> Digit {
    debug_assert!(bits < Digit::BITS);
    if bits == 0 {
        Digit::MAX
    } else {
        ((1 as Digit) << bits) - 1
    }
}

/// Return x mod 2^(digits * Digit::BITS + bits), in exactly w digits.
/// w = digits + (bits > 0) digits.
fn s_low_bits(x: &[Digit], digits: usize, bits: u32) -> Vec<Digit> {
    let w = digits + (bits > 0) as usize;
    let mut r: Vec<Digit> = vec![0; w];
    let len = core::cmp::min(x.len(), w);
    r[..len].copy_from_slice(&x[..len]);
    if w > 0 {
        r[w - 1] &= s_top_mask(bits);
    }
    r
}

/// Return a b mod β^k, in exactly k digits.
/// a and b assumed nonempty.
fn s_mul_low(a: &[Digit], b: &[Digit], k: usize) -> Vec<Digit> {
    let mut r: Vec<Digit> = vec![0; a.len() + b.len()];
    let mut scratch: Vec<Digit> = vec![0; scratch_size(a.len(), b.len())];
    s_mul_general(&mut r, a, b, &mut scratch);
    r.resize(k, 0);
    r
}

/// Return 1 / b mod β^w, for odd b, in precisely w >= 1 digits.
///
/// See Section 2.5 of MCA, (2.3), with p = 2 with x approximating 1/b to
/// 2-adic precision l = Digit::BITS (i.e., one digit). Precision here in
/// digits (doubles per iteration).
fn s_inverse_mod_base_pow(b: &[Digit], w: usize) -> Vec<Digit> {
    debug_assert!(w >= 1 && b[0] & 1 == 1);
    let mut x: Vec<Digit> = vec![inverse_mod_base(b[0])];
    // Precision of x in digits
    let mut l = 1;
    while l < w {
        // Precision of next iteration; k = 2l or w if less
        let k = core::cmp::min(2 * l, w);
        // x_{j+1} <- x_j (2 - b x_j) mod β^k
        let mut t = s_mul_low(&b[..core::cmp::min(b.len(), k)], &x, k);
        // t <- 2 - t mod β^k. As -t = !t + 1, same as !t + 3.
        for digit in t.iter_mut() {
            *digit = !*digit;
        }
        s_iadd_digit(&mut t, 3);
        x = s_mul_low(&x, &t, k);
        l = k;
    }
    x
}

/// Return x_2 = a^e mod 2^j (trimmed), where j = digits * Digit::BITS + bits,
/// j >= 1, a, e >= 1, with nonzero MSDs.
fn s_powmod_power_of_two(
    a: &[Digit],
    e: &[Digit],
    digits: usize,
    bits: u32,
) -> Vec<Digit> {
    let g = s_low_bits(a, digits, bits);
    let exponent: Vec<Digit> = if a[0] & 1 == 0 {
        // a even
        // 2^e divides a^e ==> (if e >= j, a^e = 0 mod 2^j)
        let j = digits as BitCount * Digit::BITS as BitCount + bits as BitCount;
        // If e does not fit in a BitCount, e >= 2^BitCount::BITS > j. Else,
        // e fits in a BitCount and is compared against j.
        let e_ge_j = e.len() > (BitCount::BITS / Digit::BITS) as usize
            || e.iter().rev().fold(0 as BitCount, |acc, &digit| {
                (acc << Digit::BITS) | digit as BitCount
            }) >= j;
        if e_ge_j {
            return Vec::new();
        }
        e.to_vec()
    } else {
        // From Koc, we know "[i]n Step 3, one can reduce e modulo φ(2^j), since
        // φ(2^j) = 2^{j-1}." a must be odd. See also MCA Section 2.6:
        // "When e is large and (a, N) = 1, then e might be reduced modulo φ(N),
        // where φ(N) is Euler's totient function, i.e., the number of integers
        // in [1, N] which are relatively prime to N."
        let mut reduced = if bits > 0 {
            s_low_bits(e, digits, bits - 1)
        } else {
            s_low_bits(e, digits - 1, Digit::BITS - 1)
        };
        while reduced.last() == Some(&0) {
            reduced.pop();
        }
        if reduced.is_empty() {
            // a^0 = 1
            return vec![1];
        }
        reduced
    };
    let mut x =
        s_pow_sliding_window(&mut PowerOfTwo::new(digits, bits), &g, &exponent);
    while x.last() == Some(&0) {
        x.pop();
    }
    x
}

/*
Koc, "Montgomery reduction with even modulus", IEE Proceedings - Computers and
Digital Techniques, 141(5):314-316, September 1994, Section 2 (Case of even
modulus):

"Let n be factored such that

    n = q 2^j

where q is an odd integer. This can easily be accomplished by shifting the even
number n to the right until its least-significant bit becomes one. Then, by the
application of the Chinese remainder theorem, the computation of

    x = a^e (mod n)

is broken into two independent parts such that

    x_1 = a^e (mod q)
    x_2 = a^e (mod 2^j)

...

According to the mixed-radix conversion algorithm, the number whose residues are
x_1 and x_2 modulo q and 2^j, respectively, is equal to

    x = x_1 + q y

where

    y = (x_2 - x_1) q^{-1} (mod 2^j)

The inverse q^{-1} (mod 2^j) exists since q is odd...

One thus has the following algorithm

    function NewModExp(a, e, n) {n is even}
    Step 1 Shift n to the right obtain the factorisation n = q 2^j
    Step 2 Compute x_1 := a^e (mod q) using ModExp routine
    Step 3 Compute x_2 := a^e (mod 2^j) using binary method and modulo 2^j
           arithmetic
    Step 4 Compute q^{-1} (mod 2^j) and y := (x_2 - x_1) q^{-1} (mod 2^j)
    Step 5 Compute x := x_1 + q y and return x

...

In Step 3, one can reduce e modulo φ(2^j), since φ(2^j) = 2^{j-1}."

In this file:
    s_powmod() <-> Step 2 (q odd modulus),
    s_powmod_power_of_two() <-> Step 3
    s_inverse_mod_base_pow() <-> Step 4
*/
/// Return x = a^e mod n (trimmed), for even n.
/// a, e, n >= 1, with nonzero MSDs.
fn s_powmod_even(a: &[Digit], e: &[Digit], n: &[Digit]) -> Vec<Digit> {
    debug_assert!(n[0] & 1 == 0);
    // Step 1 Shift n to the right obtain the factorisation n = q 2^j
    // j = j_digits * Digit::BITS + j_bits, j_bits < Digit::BITS
    let j_digits = n.iter().take_while(|&&digit| digit == 0).count();
    let j_bits = n[j_digits].trailing_zeros();
    let mut q: Vec<Digit> = n[j_digits..].to_vec();
    if j_bits > 0 {
        s_ishr(&mut q, j_bits);
        if q.last() == Some(&0) {
            q.pop();
        }
    }
    // Integers modulo 2^j have w digits.
    // mask reduces MSD.
    let w = j_digits + (j_bits > 0) as usize;
    let mask = s_top_mask(j_bits);

    if q.len() == 1 && q[0] == 1 {
        // n = 2^j. x_1 = 0, q^{-1} = 1 ==> y = x_2, x = x_2. Jump to step 3.
        // This case is not in Koc but clear we can jump to step 3 if these
        // conditions are met.
        return s_powmod_power_of_two(a, e, j_digits, j_bits);
    }

    // Step 2 Compute x_1 := a^e (mod q) using ModExp routine
    let x_1 = s_powmod(a, e, &q, Reduction::choose(&q));

    // Step 3 Compute x_2 := a^e (mod 2^j) using binary method and modulo 2^j
    // arithmetic
    // Here, use HAC 14.85 of HAC instead of binary method.
    let x_2 = s_powmod_power_of_two(a, e, j_digits, j_bits);

    // Step 4 Compute q^{-1} (mod 2^j) and y := (x_2 - x_1) q^{-1} (mod 2^j)
    let mut q_inverse = s_inverse_mod_base_pow(&q, w);
    q_inverse[w - 1] &= mask;
    let mut difference = s_low_bits(&x_2, j_digits, j_bits);
    s_isub_aligned(&mut difference, &s_low_bits(&x_1, j_digits, j_bits));
    difference[w - 1] &= mask;
    let mut y = s_mul_low(&difference, &q_inverse, w);
    y[w - 1] &= mask;
    while y.last() == Some(&0) {
        y.pop();
    }
    if y.is_empty() {
        return x_1;
    }

    // Step 5 Compute x := x_1 + q y and return x
    // x_1 <= q - 1, y <= 2^j - 1 ==>
    // x <= q 2^j - 1 < n, num_digits(q y) <= q.len() + y.len().
    let mut x: Vec<Digit> = vec![0; q.len() + y.len()];
    let mut scratch: Vec<Digit> = vec![0; scratch_size(q.len(), y.len())];
    s_mul_general(&mut x, &q, &y, &mut scratch);
    let carry = s_iadd(&mut x, &x_1);
    debug_assert!(!carry);
    while x.last() == Some(&0) {
        x.pop();
    }
    x
}

/* Exponentiation */

/// Bit `i` of `e`.
#[inline]
pub(crate) fn s_test_bit(e: &[Digit], i: BitCount) -> bool {
    let digit_idx = (i / Digit::BITS as BitCount) as usize;
    (e[digit_idx] >> (i % Digit::BITS as BitCount) as u32) & 1 != 0
}

/// Window size k for an exponent e with `n` bits.
///
/// From step (1) of HAC 14.85, the precomputation, one square, 2^{k-1} - 1
/// multiplications = 2^{k - 1} operations (for k = 1, no operations).
/// Afterwards, for each window, there is one multiplication. From
/// Section 2.6.3 of MCA, "[o]n average, the sliding window base 2^k algorithm
/// leads to about n/(k + 1) windows".
///
/// Thus, cost is
///     for k = 1:
///          n / 2 (from MCA)
///     for k >= 2:
///          2^{k-1} + n/(k+1)
///
/// Choose k of min cost:
/// (*) Choose k = 2 instead of k = 1 if 2 + n/3 < n / 2
/// (*) Choose k + 1 instead of k if
///     2^k + n/(k+2) < 2^{k-1} + n/(k+1)
fn window_size(n: BitCount) -> u32 {
    // Cost of window size k... as (i, r, d), for i + r / d with r < d.
    let cost = |k: u32| -> (BitCount, BitCount, BitCount) {
        let precomputation: BitCount = if k == 1 { 0 } else { 1 << (k - 1) };
        let d = k as BitCount + 1;
        (precomputation + n / d, n % d, d)
    };
    let mut k = 1;
    let mut least = cost(k);
    for candidate in 2..=POWMOD_MAX_WINDOW {
        let (i, r, d) = cost(candidate);
        // i + r / d < least.0 + least.1 / least.2 with both fractions < 1
        if i < least.0 || (i == least.0 && r * least.2 < least.1 * d) {
            least = (i, r, d);
            k = candidate;
        }
    }
    k
}

/*
HAC 14.85 Algorithm Sliding-window exponentiation
INPUT: g, e = (e_t e_{t-1} ... e_1 e_0)_2 with e_t = 1, and an integer k >= 1.
OUTPUT: g^e.
    1. Precomputation.
        1.1 g_1 <- g, g_2 <- g^2.
        1.2 For i from 1 to (2^{k-1} - 1) do: g_{2i+1} <- g_{2i-1} g_2.
    2. A <- 1, i <- t.
    3. While i >= 0 do the following:
        3.1 If e_i = 0 then do: A <- A^2, i <- i - 1.
        3.2 Otherwise (e_i != 0), find the longest bitstring e_i e_{i-1} ... e_l
            such that i - l + 1 <= k and e_l = 1, and do the following:
            A <- A^{2^{i-l+1}} g_{(e_i e_{i-1} ... e_l)_2}, i <- l - 1.
    4. Return(A).

MCA Section 2.6.3 also useful.

Deviation: The first bitstring, we know A = 1, ==>
A^{2^{i-l+1}} g_{(e_i e_{i-1} ... e_l)_2} is g_{(e_i ... e_l)_2}. So the first
can be assigned to directly avoiding expensive operations. MCA BaseKExpOdd
(Algorithm 2.14 in Section 2.6.3) step 4, x <- t[d], does the same.
*/
/// In: residue g (n digits), exponent e >= 1 with MSD != 0, window size k >= 1.
/// Out: g^e (n digits).
fn s_pow_sliding_window_with<M: ResidueMul>(
    ctx: &mut M,
    g: &[Digit],
    e: &[Digit],
    k: u32,
) -> Vec<Digit> {
    debug_assert!(!e.is_empty() && e[e.len() - 1] != 0);
    debug_assert!(k >= 1);
    let n = g.len();
    // e = (e_t e_{t-1} ... e_1 e_0)_2 with e_t = 1
    let t: BitCount = e.len() as BitCount * Digit::BITS as BitCount
        - e[e.len() - 1].leading_zeros() as BitCount
        - 1;

    // 1. Precomputation.
    // odd_powers[i n..(i + 1) n] = g_{2i+1}, for 0 <= i < 2^{k-1}
    let table_size =
        n.checked_mul(1usize << (k - 1)).expect("capacity overflow");
    let mut odd_powers: Vec<Digit> = vec![0; table_size];
    // 1.1 g_1 <- g, g_2 <- g^2.
    odd_powers[..n].copy_from_slice(g);
    if k > 1 {
        let mut g_2: Vec<Digit> = vec![0; n];
        ctx.square(&mut g_2, g);
        // 1.2 For i from 1 to (2^{k-1} - 1) do: g_{2i+1} <- g_{2i-1} g_2.
        for i in 1..(1usize << (k - 1)) {
            let (lower, upper) = odd_powers.split_at_mut(i * n);
            ctx.mul(&mut upper[..n], &lower[(i - 1) * n..], &g_2);
        }
    }

    // 2. A <- 1, i <- t.
    // First iteration of step 3 in pseudocode done before (see above).
    let (l, bitstring) = s_longest_bitstring(e, t, k);
    let mut A: Vec<Digit> = odd_powers[(bitstring >> 1) * n..][..n].to_vec();
    let mut i: Option<BitCount> = l.checked_sub(1);
    let mut tmp: Vec<Digit> = vec![0; n];
    // 3. While i >= 0 do the following:
    while let Some(i_) = i {
        if !s_test_bit(e, i_) {
            // 3.1 If e_i = 0 then do: A <- A^2, i <- i - 1.
            ctx.square(&mut tmp, &A);
            core::mem::swap(&mut A, &mut tmp);
            i = i_.checked_sub(1);
        } else {
            // 3.2 Otherwise (e_i != 0), find the longest bitstring
            // e_i e_{i-1} ... e_l such that i - l + 1 <= k and e_l = 1, and do
            // the following:
            // A <- A^{2^{i-l+1}} g_{(e_i e_{i-1} ... e_l)_2}, i <- l - 1.
            let (l, bitstring) = s_longest_bitstring(e, i_, k);
            for _ in l..=i_ {
                ctx.square(&mut tmp, &A);
                core::mem::swap(&mut A, &mut tmp);
            }
            ctx.mul(&mut tmp, &A, &odd_powers[(bitstring >> 1) * n..][..n]);
            core::mem::swap(&mut A, &mut tmp);
            i = l.checked_sub(1);
        }
    }
    // 4. Return(A).
    A
}

/// `s_pow_sliding_window_with()` but with window size k selected via
/// `window_size()` with number of bits of e as the argument.
pub(crate) fn s_pow_sliding_window<M: ResidueMul>(
    ctx: &mut M,
    g: &[Digit],
    e: &[Digit],
) -> Vec<Digit> {
    debug_assert!(!e.is_empty() && e[e.len() - 1] != 0);
    let bits: BitCount = e.len() as BitCount * Digit::BITS as BitCount
        - e[e.len() - 1].leading_zeros() as BitCount;
    s_pow_sliding_window_with(ctx, g, e, window_size(bits))
}

/// Step 3.2 of HAC 14.85 Sliding-window exponentiation.
/// "3.2 Otherwise (e_i != 0), find the longest bitstring e_i e_{i-1} ... e_l
/// such that i-l+1 <= k and e_l = 1"
/// Return (l, odd integer (e_i e_{i-1} ... e_l)_2).
fn s_longest_bitstring(e: &[Digit], i: BitCount, k: u32) -> (BitCount, usize) {
    debug_assert!(s_test_bit(e, i));
    let mut l = (i + 1).saturating_sub(k as BitCount);
    while !s_test_bit(e, l) {
        l += 1;
    }
    let mut bitstring: usize = 0;
    for j in (l..=i).rev() {
        bitstring = (bitstring << 1) | s_test_bit(e, j) as usize;
    }
    (l, bitstring)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reduction {
    SingleDigit,
    /// `interleaved` uses HAC 14.36 Montgomery multiplication then REDC.
    Montgomery {
        interleaved: bool,
    },
    Classical,
    /// Even moduli, NewModExp(a, e, n) of Koc (see `s_powmod_even()`).
    EvenSplit,
}

impl Reduction {
    pub(crate) fn choose(modulus: &[Digit]) -> Self {
        let n = modulus.len();
        if n == 1 {
            Reduction::SingleDigit
        } else if modulus[0] & 1 == 1 {
            if n <= POWMOD_REDC_CUTOFF {
                Reduction::Montgomery {
                    interleaved: n <= POWMOD_INTERLEAVED_CUTOFF,
                }
            } else {
                Reduction::Classical
            }
        } else {
            let zeros = modulus.iter().take_while(|&&d| d == 0).count();
            if n - zeros <= POWMOD_REDC_CUTOFF {
                Reduction::EvenSplit
            } else {
                Reduction::Classical
            }
        }
    }
}

/// r = u mod v, with v.len() digits.
pub(crate) fn s_rem_padded(u: &[Digit], v: &[Digit]) -> Vec<Digit> {
    let mut q = Arbi::zero();
    let mut r = Arbi::zero();
    Arbi::ddivide(&mut q, &mut r, u, v, false, false);
    r.vec.resize(v.len(), 0);
    r.vec.into()
}

/// Return a^e mod N (trimmed)
/// Assumed a, e, N >= 1, each with nonzero MSD
pub(crate) fn s_powmod(
    a: &[Digit],
    e: &[Digit],
    modulus: &[Digit],
    reduction: Reduction,
) -> Vec<Digit> {
    debug_assert!(!a.is_empty() && !e.is_empty() && !modulus.is_empty());
    let n = modulus.len();
    let mut x = match reduction {
        Reduction::EvenSplit => return s_powmod_even(a, e, modulus),
        Reduction::SingleDigit => {
            debug_assert_eq!(n, 1);
            let mut ctx = SingleDigit::new(modulus[0]);
            let a = Arbi::div_n_by_1(None, a, modulus[0]);
            if e.len() == 1 {
                vec![ctx.pow(a, e[0])]
            } else {
                s_pow_sliding_window(&mut ctx, &[a], e)
            }
        }
        Reduction::Classical => {
            debug_assert!(n >= 2);
            let g = s_rem_padded(a, modulus);
            s_pow_sliding_window(&mut Classical::new(modulus), &g, e)
        }
        Reduction::Montgomery { interleaved } => {
            /*
            HAC 14.94 Algorithm Montgomery exponentiation
            In:
                m = (m_{l-1} ... m_0)_b, R = b^l, m' = -m^{-1} mod b,
                e = (e_t ... e_0)_2 with e_t = 1, and an integer x, 1 <= x < m.
            Out:
                x^e mod m.

                1. xtilde <- Mont(x, R^2 mod m), A <- R mod m (R mod m and R^2
                   mod m may be provided as inputs).
                2. For i from t down to 0 do the following:
                    2.1 A <- Mont(A, A).
                    2.2 If e_i = 1 then A <- Mont(A, xtilde).
                3. A <- Mont(A, 1).
                4. Return(A).

            14.96 Note (iii): "Any of the other exponentiation algorithms
            discussed in §14.6.1 can be combined with Montgomery reduction to
            give other Montgomery exponentiation algorithms."

            Below, step 2 is replaced with 14.85 Algorithm Sliding-window
            exponentiation.

            Note, for integers u and v where 0 <= u, v < m, Mont(u, v) :=
            uvR^-1 mod m.
            */
            let mut ctx = Montgomery::new(modulus, interleaved);
            // 1. xtilde <- Mont(x, R^2 mod m), A <- R mod m.
            let mut x_r: Vec<Digit> = vec![0; n + a.len()];
            x_r[n..].copy_from_slice(a);
            let x_tilde = s_rem_padded(&x_r, modulus);
            // 2.
            let A = s_pow_sliding_window(&mut ctx, &x_tilde, e);
            // 3. A <- Mont(A, 1).
            // Mont(A, 1) = REDC(A)
            ctx.C[..n].copy_from_slice(&A);
            ctx.C[n..].fill(0);
            let mut A: Vec<Digit> = vec![0; n];
            ctx.redc(&mut A);
            // 4. Return(A).
            A
        }
    };
    while x.last() == Some(&0) {
        x.pop();
    }
    x
}

impl Arbi {
    /// Return `self` raised to the power `exponent`, modulo `modulus`.
    ///
    /// The result, \\( r \\), is such that
    /// \\( 0 \leq r \lt |\text{modulus}| \\). That is, \\( r \\) is the
    /// remainder of the Euclidean division of
    /// \\( \text{self}^{\text{exponent}} \\) by `modulus` (see
    /// [`Arbi::rem_euclid_ref()`]).
    ///
    /// # Panics
    /// This function panics if `exponent` is negative or if `modulus` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::Arbi;
    ///
    /// let a = Arbi::from(271828);
    /// let e = Arbi::from(314159);
    /// let m = Arbi::from(161803);
    /// assert_eq!(a.powmod_ref(&e, &m), 105922);
    ///
    /// // 2^(2^127 - 2) mod (2^127 - 1) = 1 (2^127 - 1 is prime)
    /// let p = Arbi::from(i128::MAX);
    /// assert_eq!(Arbi::from(2).powmod_ref(&(&p - 1), &p), 1);
    ///
    /// // The result is in [0, |modulus|).
    /// let (three, m3) = (Arbi::from(3), Arbi::from(-3));
    /// let (seven, m7) = (Arbi::from(7), Arbi::from(-7));
    /// // 3^3 = 27 = 3 * 7 + 6, (-3)^3 = -27 = -4 * 7 + 1
    /// assert_eq!(three.powmod_ref(&three, &seven), 6);
    /// assert_eq!(m3.powmod_ref(&three, &seven), 1);
    /// assert_eq!(three.powmod_ref(&three, &m7), 6);
    /// assert_eq!(m3.powmod_ref(&three, &m7), 1);
    ///
    /// // Anything to the power zero is one.
    /// assert_eq!(Arbi::zero().powmod_ref(&Arbi::zero(), &seven), 1);
    /// assert_eq!(three.powmod_ref(&Arbi::zero(), &Arbi::one()), 0);
    /// assert_eq!(three.powmod_ref(&Arbi::zero(), &Arbi::neg_one()), 0);
    /// ```
    ///
    /// Panics if `modulus` is zero:
    /// ```should_panic
    /// use arbi::Arbi;
    /// Arbi::from(2).powmod_ref(&Arbi::from(3), &Arbi::zero());
    /// ```
    ///
    /// Panics if `exponent` is negative:
    /// ```should_panic
    /// use arbi::Arbi;
    /// Arbi::from(2).powmod_ref(&Arbi::from(-1), &Arbi::from(5));
    /// ```
    pub fn powmod_ref(&self, exponent: &Self, modulus: &Self) -> Self {
        if exponent.is_negative() {
            panic!("Negative exponents are not allowed.");
        }
        if modulus.is_zero() {
            panic!("Division by zero: modulus cannot be zero");
        }

        if exponent.is_zero() {
            if modulus == 1 || modulus == -1 {
                return Self::zero();
            }
            return Self::one();
        }
        if self.is_zero() {
            return Self::zero();
        }

        // Compute x = |self|^exponent mod |modulus|, 0 <= x < |modulus|. Adjust
        // for sign at the end.
        let x = Arbi::from_digits(
            s_powmod(
                &self.vec,
                &exponent.vec,
                &modulus.vec,
                Reduction::choose(&modulus.vec),
            ),
            false,
        );

        if x.is_zero() {
            return x;
        }

        // Handle sign
        if self.is_negative() && exponent.is_odd() {
            modulus.abs_ref() - x
        } else {
            x
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::test::{get_seedable_rng, random_arbi, Rng};
    use crate::Pow;

    #[test]
    #[should_panic(expected = "Division by zero")]
    fn powmod_zero_modulus() {
        Arbi::powmod_ref(&Arbi::from(2), &Arbi::from(3), &Arbi::zero());
    }

    #[test]
    #[should_panic(expected = "Negative exponents are not allowed.")]
    fn powmod_negative_exponent() {
        Arbi::powmod_ref(&Arbi::from(2), &Arbi::from(-1), &Arbi::from(5));
    }

    #[test]
    fn powmod_edge_cases() {
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(123), &Arbi::zero(), &Arbi::from(1)),
            0
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(123), &Arbi::zero(), &Arbi::from(456)),
            1
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::zero(), &Arbi::from(5), &Arbi::from(7)),
            0
        );
        assert_eq!(
            Arbi::powmod_ref(
                &Arbi::from(123),
                &Arbi::from(456),
                &Arbi::from(1)
            ),
            0
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::one(), &Arbi::from(999), &Arbi::from(13)),
            1
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(123), &Arbi::one(), &Arbi::from(10)),
            3
        );
    }

    #[test]
    fn powmod_known_values() {
        assert_eq!(
            Arbi::powmod_ref(
                &Arbi::from(2),
                &Arbi::from(10),
                &Arbi::from(1000)
            ),
            24
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(3), &Arbi::from(4), &Arbi::from(7)),
            4
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(5), &Arbi::from(13), &Arbi::from(13)),
            5
        );
    }

    #[test]
    fn powmod_negative_base() {
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(-3), &Arbi::from(4), &Arbi::from(7)),
            4
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(-3), &Arbi::from(3), &Arbi::from(7)),
            1
        );
    }

    #[test]
    fn powmod_negative_modulus() {
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(3), &Arbi::from(4), &Arbi::from(-7)),
            4
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(2), &Arbi::from(3), &Arbi::from(-5)),
            3
        );
    }

    #[test]
    fn powmod_both_negative() {
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(-2), &Arbi::from(3), &Arbi::from(-5)),
            2
        );
        assert_eq!(
            Arbi::powmod_ref(&Arbi::from(-2), &Arbi::from(4), &Arbi::from(-5)),
            1
        );
    }

    /// |a|^e mod |m|, variant of MCA Algorithm 2.12
    fn naive(a: &Arbi, e: &Arbi, m: &Arbi) -> Arbi {
        let (a, m) = (a.abs_ref(), m.abs_ref());
        let mut x = Arbi::one() % &m;
        for i in (0..e.size_bits()).rev() {
            x = &x * &x % &m;
            if e.test_bit(i) {
                x = &x * &a % &m;
            }
        }
        x
    }

    fn reductions_for(m: &Arbi) -> Vec<Reduction> {
        let mut ret = vec![Reduction::choose(&m.vec)];
        if m.size() >= 2 {
            ret.push(Reduction::Classical);
        }
        if m.is_odd() {
            ret.push(Reduction::Montgomery { interleaved: true });
            ret.push(Reduction::Montgomery { interleaved: false });
        } else {
            ret.push(Reduction::EvenSplit);
        }
        ret
    }

    fn assert_all_reductions(a: &Arbi, e: &Arbi, m: &Arbi) {
        let expected = naive(a, e, m);
        for reduction in reductions_for(m) {
            let x = Arbi::from_digits(
                s_powmod(&a.vec, &e.vec, &m.vec, reduction),
                false,
            );
            assert_eq!(
                x, expected,
                "{:?}: a = {}, e = {}, m = {}",
                reduction, a, e, m
            );
        }
        assert_eq!(a.powmod_ref(e, m), expected);
    }

    #[test]
    fn inverse_mod_base_smoke() {
        let (mut rng, _) = get_seedable_rng();
        assert_eq!(inverse_mod_base(1), 1);
        assert_eq!(inverse_mod_base(Digit::MAX), Digit::MAX);
        for _ in 0..10000 {
            let b: Digit = rng.gen::<Digit>() | 1;
            assert_eq!(b.wrapping_mul(inverse_mod_base(b)), 1);
        }
    }

    #[test]
    fn inverse_mod_base_pow_smoke() {
        let (mut rng, _) = get_seedable_rng();
        for w in 1..=40_usize {
            for _ in 0..5 {
                let mut b = random_arbi(
                    rng.gen_range(1..=2 * w) * Digit::BITS as usize,
                );
                b.set_bit(0);
                let x =
                    Arbi::from_digits(s_inverse_mod_base_pow(&b.vec, w), false);
                assert!(x.size() <= w);
                let mut product = (&b * &x).vec;
                product.truncate(w);
                assert_eq!(Arbi::from_digits(product.to_vec(), false), 1);
            }
        }
    }

    #[test]
    fn even_moduli_with_many_trailing_zeros() {
        let (mut rng, _) = get_seedable_rng();
        let bits = Digit::BITS as usize;
        let shifts = [
            1,
            2,
            bits - 1,
            bits,
            bits + 1,
            2 * bits - 1,
            2 * bits,
            2 * bits + 1,
            5 * bits + 3,
            12 * bits,
        ];
        for &shift in &shifts {
            for q_bits in [1, 2, 7, bits, bits + 1, 3 * bits, 9 * bits] {
                let mut q = random_arbi(q_bits);
                q.set_bit(0);
                let m: Arbi = &q << shift;
                for _ in 0..2 {
                    let mut a: Arbi =
                        random_arbi(rng.gen_range(1..=2 * shift + 70)) + 1;
                    for e in [
                        Arbi::from(1),
                        Arbi::from(2),
                        Arbi::from(rng.gen_range(1..=shift)),
                        Arbi::from(shift - 1) + 1,
                        Arbi::from(shift + 1),
                        random_arbi(rng.gen_range(1..=300)) + 1,
                        Arbi::one() << shift,
                    ] {
                        a.set_bit(0);
                        assert_all_reductions(&a, &e, &m);
                        a.clear_bit(0);
                        if !a.is_zero() {
                            assert_all_reductions(&a, &e, &m);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn koc_example() {
        let (a, e, n) = (Arbi::from(375), Arbi::from(249), Arbi::from(388));
        assert_eq!(a.powmod_ref(&e, &Arbi::from(97)), 78);
        assert_eq!(a.powmod_ref(&e, &Arbi::from(4)), 3);
        assert_eq!(a.powmod_ref(&e, &n), 175);
        assert_all_reductions(&a, &e, &n);
    }

    #[test]
    fn window_sizes() {
        assert_eq!(window_size(1), 1);
        assert_eq!(window_size(6), 1);
        assert!(window_size(64) > 1);
        assert_eq!(window_size(12), 1);
        assert_eq!(window_size(13), 2);
        assert_eq!(window_size(24), 2);
        assert_eq!(window_size(25), 3);
        for k in 2..POWMOD_MAX_WINDOW {
            let n = ((1 as BitCount) << (k - 1))
                * (k as BitCount + 1)
                * (k as BitCount + 2);
            assert_eq!(window_size(n), k);
            assert_eq!(window_size(n + 1), k + 1);
        }
        let mut previous = 1;
        for bits in 1..20000 {
            let k = window_size(bits);
            assert!((1..=POWMOD_MAX_WINDOW).contains(&k));
            assert!(k >= previous);
            previous = k;
        }
        assert_eq!(window_size(BitCount::MAX), POWMOD_MAX_WINDOW);
    }

    #[test]
    fn smoke_small() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..3000 {
            let m_bits = rng.gen_range(1..=4 * Digit::BITS as usize);
            let m = random_arbi(m_bits);
            if m.is_zero() {
                continue;
            }
            let a = random_arbi(rng.gen_range(1..=6 * Digit::BITS as usize));
            let e = random_arbi(rng.gen_range(1..=3 * Digit::BITS as usize));
            if a.is_zero() || e.is_zero() {
                continue;
            }
            assert_all_reductions(&a, &e, &m);
        }
    }

    #[test]
    fn smoke_every_small_modulus() {
        let (mut rng, _) = get_seedable_rng();
        for m in 1..300 {
            let m = Arbi::from(m);
            for _ in 0..20 {
                let a = Arbi::from(rng.gen_range(1..1000));
                let e = Arbi::from(rng.gen_range(1..1000));
                assert_all_reductions(&a, &e, &m);
            }
        }
    }

    #[test]
    fn smoke_medium() {
        let (mut rng, _) = get_seedable_rng();
        for &digits in &[5, 11, 12, 23, 27, 32, 40, 64] {
            for _ in 0..4 {
                let mut m = random_arbi(
                    digits * Digit::BITS as usize - rng.gen_range(0..40),
                );
                if rng.gen::<bool>() {
                    m.vec[0] |= 1;
                }
                if m.is_zero() {
                    continue;
                }
                let a = random_arbi(rng.gen_range(1..=2 * digits) * 32 + 1) + 1;
                let e = random_arbi(rng.gen_range(1..=700)) + 1;
                assert_all_reductions(&a, &e, &m);
            }
        }
    }

    #[test]
    fn extreme_digits() {
        let e = Arbi::from(0x1_0001_u32);
        for digits in 1..=6_u32 {
            let all_ones: Arbi = (Arbi::one() << (digits * Digit::BITS)) - 1;
            let top_bit: Arbi = Arbi::one() << (digits * Digit::BITS - 1);
            for m in [
                all_ones.clone(),
                top_bit.clone(),
                &top_bit + 1,
                &all_ones - 1,
            ] {
                for a in [
                    all_ones.clone(),
                    &m - 1,
                    &m + 1,
                    m.clone(),
                    Arbi::from(2),
                    &all_ones * &all_ones,
                ] {
                    if a.is_zero() {
                        continue;
                    }
                    if &a % &m == 0 {
                        assert_eq!(a.powmod_ref(&e, &m), 0);
                    }
                    assert_all_reductions(&a, &e, &m);
                    assert_all_reductions(&a, &all_ones, &m);
                }
            }
        }
    }

    #[test]
    fn signs_match_euclidean_remainder() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..2000 {
            let a = Arbi::from(rng.gen_range(-50_i64..50));
            let e = Arbi::from(rng.gen_range(0_u32..12));
            let m = Arbi::from(rng.gen_range(-50_i64..50));
            if m.is_zero() {
                continue;
            }
            let expected = (&a).pow(&e).rem_euclid_ref(&m);
            assert!(!expected.is_negative() && expected < m.abs_ref());
            assert_eq!(a.powmod_ref(&e, &m), expected, "{} {} {}", a, e, m);
        }
    }

    /// ```text
    /// cargo test --release --features "std,rand" -p arbi powmod::tests::tune_redc_cutoff -- --ignored --nocapture
    /// ```
    #[test]
    #[ignore]
    fn tune_redc_cutoff() {
        extern crate std;
        use crate::util::test::min_secs;
        use std::println;

        let mut sink: Digit = 0;
        println!("digits\tmontgomery (s)\tclassical (s)\tratio");
        for digits in [
            2usize, 4, 8, 16, 32, 64, 100, 110, 120, 130, 140, 150, 160, 170,
            180, 200, 225, 250, 300, 400, 600, 800, 1200, 1800, 2500,
        ] {
            let mut m = random_arbi(digits * Digit::BITS as usize);
            m.vec.resize(digits, 1);
            m.vec[0] |= 1;
            m.vec[digits - 1] |= 1;
            let a: Arbi = random_arbi(digits * Digit::BITS as usize) + 1;
            let e: Arbi = random_arbi(64) + 1;
            let mut time = |reduction: Reduction| {
                min_secs(
                    5,
                    || {
                        sink ^= s_powmod(&a.vec, &e.vec, &m.vec, reduction)
                            .first()
                            .copied()
                            .unwrap_or(0);
                    },
                    1 + 2000 / (digits * digits),
                )
            };
            let montgomery = time(Reduction::Montgomery { interleaved: false });
            let classical = time(Reduction::Classical);
            let ratio = montgomery / classical;
            println!("{digits}\t{montgomery:.3e}\t{classical:.3e}\t{ratio:.3}");
        }
        println!("checksum: {sink}");
    }

    /// ```text
    /// cargo test --release --features "std,rand" -p arbi powmod::tests::tune_interleaved_cutoff -- --ignored --nocapture
    /// ```
    #[test]
    #[ignore]
    fn tune_interleaved_cutoff() {
        extern crate std;
        use crate::util::test::min_secs;
        use std::println;

        let mut sink: Digit = 0;
        println!("digits\tinterleaved (s)\tseparate (s)\tratio");
        for digits in [
            1usize, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20,
            24, 32, 48,
        ] {
            let mut m = random_arbi(digits * Digit::BITS as usize);
            m.vec.resize(digits, 1);
            m.vec[0] |= 1;
            m.vec[digits - 1] |= 1;
            let a: Arbi = random_arbi(digits * Digit::BITS as usize) + 1;
            let e: Arbi = random_arbi(digits * Digit::BITS as usize) + 1;
            let mut time = |interleaved: bool| {
                min_secs(
                    7,
                    || {
                        sink ^= s_powmod(
                            &a.vec,
                            &e.vec,
                            &m.vec,
                            Reduction::Montgomery { interleaved },
                        )
                        .first()
                        .copied()
                        .unwrap_or(0);
                    },
                    1 + 20000 / (digits * digits * digits),
                )
            };
            let interleaved = time(true);
            let separate = time(false);
            let ratio = interleaved / separate;
            println!("{digits}\t{interleaved:.3e}\t{separate:.3e}\t{ratio:.3}");
        }
        println!("checksum: {sink}");
    }

    /// ```text
    /// cargo test --release --features "std,rand" -p arbi powmod::tests::tune_max_window -- --ignored --nocapture
    /// ```
    #[test]
    #[ignore]
    fn tune_max_window() {
        extern crate std;
        use crate::util::test::min_secs;
        use std::println;

        let ks = [6u32, 7, 8, 9, 10, 11];
        let mut sink: Digit = 0;
        std::print!("digits\tbits\tmodel");
        for k in ks {
            std::print!("\tk={k}");
        }
        println!("\tbest");
        for digits in [4usize, 16, 64] {
            let mut m = random_arbi(digits * Digit::BITS as usize);
            m.vec.resize(digits, 1);
            m.vec[0] |= 1;
            m.vec[digits - 1] |= 1;
            let a: Arbi = random_arbi(digits * Digit::BITS as usize) + 1;
            let g = s_rem_padded(&a.vec, &m.vec);
            for bits in [
                2048usize, 4096, 6144, 8192, 12288, 16384, 24576, 32768, 49152,
                65536, 131072,
            ] {
                let mut e = random_arbi(bits);
                e.set_bit(bits as BitCount - 1);
                let model = window_size(bits as BitCount);
                std::print!("{digits}\t{bits}\t{model}");
                let mut best = (f64::INFINITY, 0);
                for k in ks {
                    let mut ctx = Montgomery::new(
                        &m.vec,
                        digits <= POWMOD_INTERLEAVED_CUTOFF,
                    );
                    let reps = 1 + 40_000_000 / (bits * digits * digits);
                    let secs = min_secs(
                        5,
                        || {
                            sink ^= s_pow_sliding_window_with(
                                &mut ctx, &g, &e.vec, k,
                            )[0];
                        },
                        reps,
                    ) / reps as f64;
                    if secs < best.0 {
                        best = (secs, k);
                    }
                    std::print!("\t{secs:.3e}");
                }
                println!("\t{}", best.1);
            }
        }
        println!("checksum: {sink}");
    }

    /// MCA Algorithm 2.12. Returns |a|^e mod |m|, for e > 0
    fn binary_with_division(a: &Arbi, e: &Arbi, m: &Arbi) -> Arbi {
        let mut tmp_q = Arbi::zero();
        let mut prod = Arbi::zero();
        let mut x = Arbi::zero();
        Arbi::ddivide(&mut tmp_q, &mut x, &a.vec, &m.vec, false, false);
        for i in (0..e.size_bits() - 1).rev() {
            Arbi::mul_(&mut prod, &x, &x);
            Arbi::ddivide(&mut tmp_q, &mut x, &prod.vec, &m.vec, false, false);
            if s_test_bit(&e.vec, i) {
                Arbi::mul_with_arbi_like_view(
                    &mut prod,
                    (&x).into(),
                    crate::util::ArbiLikeView {
                        vec: &a.vec,
                        neg: false,
                    },
                );
                Arbi::ddivide(
                    &mut tmp_q, &mut x, &prod.vec, &m.vec, false, false,
                );
            }
        }
        x
    }

    #[test]
    fn binary_with_division_agrees() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..300 {
            let m: Arbi = random_arbi(rng.gen_range(1..=400)) + 1;
            let a: Arbi = random_arbi(rng.gen_range(1..=600)) + 1;
            let e: Arbi = random_arbi(rng.gen_range(1..=200)) + 1;
            assert_eq!(binary_with_division(&a, &e, &m), a.powmod_ref(&e, &m));
        }
    }

    /// ```text
    /// cargo test --release --features "std,rand" -p arbi powmod::tests::compare_with_binary -- --ignored --nocapture
    /// ```
    #[test]
    #[ignore]
    fn compare_with_binary() {
        extern crate std;
        use crate::util::test::min_secs;
        use std::println;

        let mut sink = Arbi::zero();
        println!("bits\tmodulus\tbinary (s)\tpowmod (s)\tspeedup");
        for bits in [
            16usize, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768,
        ] {
            for odd in [true, false] {
                let mut m = random_arbi(bits);
                m.set_bit(bits as BitCount - 1);
                if odd {
                    m.set_bit(0);
                } else {
                    m.clear_bit(0);
                }
                let a: Arbi = random_arbi(bits) + 1;
                let mut e = random_arbi(bits);
                e.set_bit(bits as BitCount - 1);
                let reps = 1 + 200_000_000 / (bits * bits * bits);
                let binary = min_secs(
                    3,
                    || sink ^= binary_with_division(&a, &e, &m),
                    reps,
                ) / reps as f64;
                let powmod =
                    min_secs(3, || sink ^= a.powmod_ref(&e, &m), reps * 2)
                        / (reps * 2) as f64;
                let parity = if odd { "odd" } else { "even" };
                let speedup = binary / powmod;
                println!(
                    "{bits}\t{parity}\t{binary:.3e}\t{powmod:.3e}\t{speedup:.2}"
                );
            }
        }
        println!("checksum: {}", sink.size());
    }
}
