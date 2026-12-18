//! Arithmetic on residues modulo a fixed modulus.

use crate::comparisons::s_cmp_aligned;
use crate::ops::add::impls::{
    s_iadd_aligned, s_isub_aligned, s_isub_aligned_from_other,
};
use crate::ops::div::divrem_scratch_size;
use crate::ops::mul::aligned_scratch_size;
use crate::ops::mul::impls::{s_add_muldigit_aligned, s_mul_aligned};
use crate::ops::mul::MUL_KARATSUBA_CUTOFF;
use crate::powmod::{
    s_montgomery_mu, s_mul_interleaved, s_normalized_modulus,
    s_pow_sliding_window, s_powmod, s_reduce_by_division, s_rem_padded,
    s_test_bit, Montgomery, Reduction, ResidueMul, SingleDigit,
    POWMOD_INTERLEAVED_CUTOFF,
};
use crate::{Arbi, BitCount, DDigit, Digit};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// Storage form and multiplication method for residues modulo N. In all forms,
/// a residue < N and has exactly n digits.
#[derive(Clone)]
enum Form {
    /// N = 2^s, s >= 1. A residue is stored in w = ceil(s / Digit::BITS)
    /// digits (n = w + 1 when Digit::BITS divides s).
    PowerOfTwo {
        /// w
        width: usize,
        /// Masks the MSD of a residue.
        mask: Digit,
    },
    /// n = 1, N even. A residue A is stored as A.
    SingleDigit(SingleDigit),
    /// n = 1, N odd. A residue A is stored in Montgomery form, A' = β A mod N.
    DigitMontgomery {
        /// µ = -N^{-1} mod β
        mu: Digit,
        /// β mod N
        lambda: Digit,
        /// β^2 mod N
        lambda_squared: Digit,
    },
    /// n = 2, N odd. A residue A is stored in Montgomery form,
    /// A' = β^2 A mod N.
    TwoDigitMontgomery {
        /// µ = -N^{-1} mod β
        mu: Digit,
        /// β^2 mod N
        lambda: [Digit; 2],
        /// β^4 mod N
        lambda_squared: [Digit; 2],
    },
    /// n = 2, N even. A residue A is stored as A.
    TwoDigitDivision(TwoDigitDivisor),
    /// N odd. A residue A is stored in Montgomery form, A' = λ A mod N, where
    /// λ = β^n (MCA Section 2.4.2).
    Montgomery {
        interleaved: bool,
        /// µ = -N^{-1} mod β
        mu: Digit,
        /// λ mod N (R mod m in HAC 14.94)
        lambda: Vec<Digit>,
        /// λ^2 mod N (R^2 mod m in HAC 14.94)
        lambda_squared: Vec<Digit>,
    },
    /// n >= 2. A residue A is stored as A. Products are reduced by division.
    Division {
        /// 2^shift N, MSB set
        shifted: Vec<Digit>,
        shift: u32,
    },
}

/// A modulus, prepared for repeated arithmetic on residues modulo it.
///
/// Create residues with [`Modulus::residue()`]. See [`Residue`] for the
/// operations available.
///
/// # Examples
/// ```
/// use arbi::{Arbi, Modulus};
///
/// let m = Modulus::new(&Arbi::from(999983));
/// let x = m.residue(&Arbi::from(20261213));
/// let y = m.residue(&Arbi::from(-17));
///
/// let z = &x * &y + &x;
/// assert_eq!(z.to_arbi(), 815067);
/// ```
///
/// With power-of-two moduli, residues behave like fixed-width unsigned integers
/// with wrapping arithmetic:
/// ```
/// use arbi::{Arbi, Modulus};
///
/// // Arithmetic modulo 2^64
/// let m = Modulus::new(&(Arbi::one() << 64usize));
/// let max = m.residue(&Arbi::from(u64::MAX));
/// let three = m.residue(&Arbi::from(3));
///
/// assert_eq!((&max + &three).to_arbi(), u64::MAX.wrapping_add(3));
/// assert_eq!((&three - &max).to_arbi(), 3u64.wrapping_sub(u64::MAX));
/// assert_eq!((&max * &three).to_arbi(), u64::MAX.wrapping_mul(3));
/// assert_eq!((-&three).to_arbi(), 3u64.wrapping_neg());
/// ```
#[derive(Clone)]
pub struct Modulus {
    /// N = |modulus|, n >= 1 digits, nonzero MSD
    n: Vec<Digit>,
    form: Form,
}

/// An integer modulo a [`Modulus`].
///
/// A `Residue` borrows the [`Modulus`] it was created from. It supports `+`,
/// `-`, `*`, and unary `-` (and `+=`, `-=`, `*=`), as well as
/// [`Residue::square()`], [`Residue::pow()`], [`Residue::invert()`], and
/// [`Residue::div()`].
///
/// # Panics
/// If the operands have different-valued moduli, binary operations panic.
///
/// # Examples
/// ```
/// use arbi::{Arbi, Modulus};
///
/// let m = Modulus::new(&Arbi::from(7));
/// let (a, b) = (m.residue(&Arbi::from(5)), m.residue(&Arbi::from(6)));
///
/// assert_eq!((&a + &b).to_arbi(), 4);
/// assert_eq!((&a - &b).to_arbi(), 6);
/// assert_eq!((&a * &b).to_arbi(), 2);
/// assert_eq!((-&a).to_arbi(), 2);
/// assert_eq!(a.div(&b).unwrap().to_arbi(), 2);
/// ```
#[derive(Clone)]
pub struct Residue<'a> {
    modulus: &'a Modulus,
    /// n digits, in the form given by `modulus.form`
    digits: Vec<Digit>,
}

// In digits
const SHORT_PRODUCT_CUTOFF: usize = 4 * MUL_KARATSUBA_CUTOFF;

// In digits
const DIVISION_STACK_DIGITS: usize = 64;

/*
MCA Algorithm 2.6 REDC for n = 1 applied to product C = x y = c_1 β + c_0:
    2:  q_0 <- µ c_0 mod β
    3:  C <- C + q_0 N
    4:  R <- C β^{-1}
    5:  if R >= N then return R - N else return R (HAC 14.32, steps 4-5)

Also from correctness proof of REDC in MCA: "Since q_i = -c_i/N mod β, we have
C + q_i N β^i = 0 mod β^{i+1} at the next step, so the next value of c_i is 0."
*/
/// In: 0 <= x, y < N, N odd, µ = -N^{-1} mod β
/// Out: R = x y β^{-1} mod N, 0 <= R < N
#[inline]
#[allow(non_snake_case)]
fn s_single_digit_montgomery_mul(
    x: Digit,
    y: Digit,
    N: Digit,
    mu: Digit,
) -> Digit {
    let C = x as DDigit * y as DDigit;
    let (c_1, c_0) = ((C >> Digit::BITS) as Digit, C as Digit);
    // 2: q_0 <- µ c_0 mod β
    let q_0 = mu.wrapping_mul(c_0);
    // 3: C <- C + q_0 N
    // 4: R <- C β^{-1}
    let h = ((q_0 as DDigit * N as DDigit) >> Digit::BITS) as Digit;
    let (R, overflow) = c_1.overflowing_add(h + (c_0 != 0) as Digit);
    // 5: if R >= N then return R - N else return R
    if overflow || R >= N {
        R.wrapping_sub(N)
    } else {
        R
    }
}

/// MCA Algorithm 2.12 LeftToRightBinaryExp, like `SingleDigit::pow()`, on a
/// residue in Montgomery form modulo an odd single digit N, and for an exponent
/// `e`.
///
/// In: a = A β mod N, e >= 1 with nonzero MSD
/// Out: A^e β mod N
fn s_single_digit_montgomery_pow(
    a: Digit,
    e: &[Digit],
    m: Digit,
    m_prime: Digit,
) -> Digit {
    // 1: let (e_l e_{l-1} ... e_1 e_0) be the binary representation of e, with
    // e_l = 1
    let l: BitCount = e.len() as BitCount * Digit::BITS as BitCount
        - e[e.len() - 1].leading_zeros() as BitCount
        - 1;
    // 2: x <- a
    let mut x = a;
    // 3: for i from l - 1 downto 0 do
    for i in (0..l).rev() {
        // 4: x <- x^2 mod N
        x = s_single_digit_montgomery_mul(x, x, m, m_prime);
        // 5: if e_i = 1 then x <- a x mod N
        if s_test_bit(e, i) {
            x = s_single_digit_montgomery_mul(a, x, m, m_prime);
        }
    }
    x
}

/// (a_1 a_0)_β as a double digit.
#[inline]
fn s_ddigit(a: &[Digit]) -> DDigit {
    ((a[1] as DDigit) << Digit::BITS) | a[0] as DDigit
}

/// The digits [a_0, a_1] of a double digit.
#[inline]
fn s_digits(a: DDigit) -> [Digit; 2] {
    [a as Digit, (a >> Digit::BITS) as Digit]
}

/// (high, low) double digits of the product a b.
#[inline]
fn ddigit_mul(a: DDigit, b: DDigit) -> (DDigit, DDigit) {
    #[cfg(target_pointer_width = "64")]
    {
        crate::util::mul::u128_impl::mul2(a, b)
    }
    #[cfg(not(target_pointer_width = "64"))]
    {
        let product = a as u128 * b as u128;
        ((product >> DDigit::BITS) as DDigit, product as DDigit)
    }
}

/// A two-digit modulus N, for a b mod N by division.
///
/// Divisor is normalized, as in `powmod.rs`, leveraging Moller and Grandlund
/// "Improved division by invariant integers".
#[derive(Clone, Copy)]
struct TwoDigitDivisor {
    /// <d_1, d_0> = 2^k N
    d: DDigit,
    /// v = RECIPROCAL_WORD_3BY2(<d_1, d_0>)
    v: Digit,
    /// Shift count k
    k: u32,
}

impl TwoDigitDivisor {
    /// N has two digits, with MSD != 0.
    fn new(modulus: DDigit) -> Self {
        let k = modulus.leading_zeros();
        let d = modulus << k;
        Self {
            d,
            v: Arbi::reciprocal_word_3by2(
                (d >> Digit::BITS) as Digit,
                d as Digit,
            ),
            k,
        }
    }

    /// a b mod N, with a, b < N
    fn mulmod(&self, a: DDigit, b: DDigit) -> DDigit {
        // U = <u_3, u_2, u_1, u_0> = 2^k a b. a b < N^2 ==> 2^k a b < d N <
        // d B^2 ==> U has four digits and <u_3, u_2> < d (required by DIV3BY2)
        let (mut high, mut low) = ddigit_mul(a, b);
        if self.k > 0 {
            high = (high << self.k) | (low >> (DDigit::BITS - self.k));
            low <<= self.k;
        }
        // Standard division of four digits of U by two of d
        let (_, r) = Arbi::div_3_by_2(
            (high >> Digit::BITS) as Digit,
            high as Digit,
            (low >> Digit::BITS) as Digit,
            self.d,
            self.v,
        );
        let (_, r) = Arbi::div_3_by_2(
            (r >> Digit::BITS) as Digit,
            r as Digit,
            low as Digit,
            self.d,
            self.v,
        );
        // (2^k U) mod (2^k N) = 2^k (U mod N)
        r >> self.k
    }
}

/// HAC Algorithm 14.36 for n = 2. Loop over j of `s_mul_interleaved()` in
/// `powmod.rs` written out for j = 1, with A = (a_2 a_1 a_0)_b in three
/// digits.
///
/// In: 0 <= x, y < m, m odd with two digits, m' = -m^{-1} mod b
/// Out: x y R^{-1} mod m, for R = b^2
#[inline]
fn s_two_digit_montgomery_mul(
    x: [Digit; 2],
    y: [Digit; 2],
    m: [Digit; 2],
    m_prime: Digit,
) -> [Digit; 2] {
    // 1. A <- 0.
    let (mut a_0, mut a_1, mut a_2): (Digit, Digit, Digit) = (0, 0, 0);
    // 2. For i from 0 to 1 do the following:
    for x_i in x {
        let x_i = x_i as DDigit;
        // 2.1 u_i <- (a_0 + x_i y_0) m' mod b.
        let t = a_0 as DDigit + x_i * y[0] as DDigit;
        let u_i = (t as Digit).wrapping_mul(m_prime) as DDigit;
        // 2.2 A <- (A + x_i y + u_i m) / b.
        // k1 and k2 are the two carries of `s_mul_interleaved()`.
        let k1 = (t >> Digit::BITS) as Digit;
        let t = (t as Digit) as DDigit + u_i * m[0] as DDigit;
        debug_assert_eq!(t as Digit, 0);
        let k2 = (t >> Digit::BITS) as Digit;
        // j = 1
        let t = a_1 as DDigit + x_i * y[1] as DDigit + k1 as DDigit;
        let k1 = (t >> Digit::BITS) as Digit;
        let t = (t as Digit) as DDigit + u_i * m[1] as DDigit + k2 as DDigit;
        let k2 = (t >> Digit::BITS) as Digit;
        a_0 = t as Digit;
        let t = a_2 as DDigit + k1 as DDigit + k2 as DDigit;
        a_1 = t as Digit;
        a_2 = (t >> Digit::BITS) as Digit;
    }
    // 3. If A >= m then A <- A - m.
    // From note 14.37, A < 2m - 1 ==> a_2 <= 1
    let (a, m) = (s_ddigit(&[a_0, a_1]), s_ddigit(&m));
    // 4. Return(A).
    if a_2 != 0 || a >= m {
        s_digits(a.wrapping_sub(m))
    } else {
        s_digits(a)
    }
}

/// `s_two_digit_montgomery_mul()` as a `ResidueMul`, for
/// `s_pow_sliding_window()`.
struct TwoDigitMontgomery {
    modulus: [Digit; 2],
    mu: Digit,
}

impl ResidueMul for TwoDigitMontgomery {
    fn mul(&mut self, r: &mut [Digit], a: &[Digit], b: &[Digit]) {
        r.copy_from_slice(&s_two_digit_montgomery_mul(
            [a[0], a[1]],
            [b[0], b[1]],
            self.modulus,
            self.mu,
        ));
    }

    fn square(&mut self, r: &mut [Digit], a: &[Digit]) {
        let a = [a[0], a[1]];
        r.copy_from_slice(&s_two_digit_montgomery_mul(
            a,
            a,
            self.modulus,
            self.mu,
        ));
    }
}

fn s_is_zero(a: &[Digit]) -> bool {
    a.iter().all(|&digit| digit == 0)
}

impl Modulus {
    /// Prepare `|modulus|` for arithmetic on residues.
    ///
    /// The sign of `modulus` is ignored.
    ///
    /// # Panics
    /// This function panics if `modulus` is zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(-7));
    /// assert_eq!(m.to_arbi(), 7);
    /// ```
    ///
    /// Panics if `modulus` is zero:
    /// ```should_panic
    /// use arbi::{Arbi, Modulus};
    /// Modulus::new(&Arbi::zero());
    /// ```
    pub fn new(modulus: &Arbi) -> Self {
        if modulus.is_zero() {
            panic!("Division by zero: modulus cannot be zero");
        }
        let n = modulus.vec.to_vec();
        if modulus.is_power_of_two() && !(n.len() == 1 && n[0] == 1) {
            // N = 2^s, s = (n - 1) Digit::BITS + bits
            let top = n[n.len() - 1];
            let form = if top == 1 {
                // bits = 0
                Form::PowerOfTwo {
                    width: n.len() - 1,
                    mask: Digit::MAX,
                }
            } else {
                Form::PowerOfTwo {
                    width: n.len(),
                    mask: top - 1,
                }
            };
            return Self { n, form };
        }
        if n.len() == 2 {
            let divisor = TwoDigitDivisor::new(s_ddigit(&n));
            let form = if n[0] & 1 == 0 {
                Form::TwoDigitDivision(divisor)
            } else {
                // N is odd with two digits ==> β < N and β^2 mod N is the
                // product of β and β modulo N.
                let beta = (1 as DDigit) << Digit::BITS;
                let lambda = divisor.mulmod(beta, beta);
                Form::TwoDigitMontgomery {
                    mu: s_montgomery_mu(&n),
                    lambda: s_digits(lambda),
                    lambda_squared: s_digits(divisor.mulmod(lambda, lambda)),
                }
            };
            return Self { n, form };
        }
        let form = match Reduction::choose(&n) {
            Reduction::SingleDigit if n[0] & 1 == 0 => {
                Form::SingleDigit(SingleDigit::new(n[0]))
            }
            Reduction::SingleDigit => {
                let modulus = n[0];
                // β mod N, from (β - 1) mod N
                let lambda = (Digit::MAX % modulus + 1) % modulus;
                let square = lambda as DDigit * lambda as DDigit;
                Form::DigitMontgomery {
                    mu: s_montgomery_mu(&n),
                    lambda,
                    lambda_squared: (square % modulus as DDigit) as Digit,
                }
            }
            Reduction::Montgomery { interleaved } => {
                // λ mod N and λ^2 mod N, for λ = β^n. HAC 14.94, step 1... "R
                // mod m and R^2 mod m may be provided as inputs".
                let len = n.len();
                let mut power: Vec<Digit> = vec![0; 2 * len + 1];
                power[len] = 1;
                let lambda = s_rem_padded(&power[..=len], &n);
                power[len] = 0;
                power[2 * len] = 1;
                let lambda_squared = s_rem_padded(&power, &n);
                Form::Montgomery {
                    interleaved,
                    mu: s_montgomery_mu(&n),
                    lambda,
                    lambda_squared,
                }
            }
            Reduction::Classical | Reduction::EvenSplit => {
                let (shifted, shift) = s_normalized_modulus(&n);
                Form::Division { shifted, shift }
            }
        };
        Self { n, form }
    }

    /// Return the modulus, a positive integer.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(-12));
    /// assert_eq!(m.to_arbi(), 12);
    /// ```
    pub fn to_arbi(&self) -> Arbi {
        Arbi::from_digits(self.n.clone(), false)
    }

    /// Return the residue of `x` modulo this modulus.
    ///
    /// `x` may be any integer.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(7));
    /// // -20 = (-3) * 7 + 1
    /// assert_eq!(m.residue(&Arbi::from(-20)).to_arbi(), 1);
    /// assert_eq!(m.residue(&Arbi::from(15)), m.residue(&Arbi::from(1)));
    /// ```
    pub fn residue(&self, x: &Arbi) -> Residue<'_> {
        let mut digits = self.s_rem(&x.vec);
        if x.is_negative() && !s_is_zero(&digits) {
            // 0 < |x| mod N < N ==> x mod N = N - (|x| mod N)
            self.s_neg_assign(&mut digits);
        }
        Residue {
            modulus: self,
            digits: self.s_into_form(digits),
        }
    }

    /// Return the residue of zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(7));
    /// assert!(m.zero().is_zero());
    /// ```
    pub fn zero(&self) -> Residue<'_> {
        Residue {
            modulus: self,
            digits: vec![0; self.width()],
        }
    }

    /// Return the residue of one.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(7));
    /// assert_eq!(m.one().to_arbi(), 1);
    ///
    /// // Every integer is congruent to zero modulo one.
    /// let m = Modulus::new(&Arbi::from(1));
    /// assert!(m.one().is_zero());
    /// ```
    pub fn one(&self) -> Residue<'_> {
        Residue {
            modulus: self,
            digits: self.s_one(),
        }
    }

    fn width(&self) -> usize {
        match &self.form {
            Form::PowerOfTwo { width, .. } => *width,
            _ => self.n.len(),
        }
    }

    fn is_same(&self, other: &Self) -> bool {
        core::ptr::eq(self, other) || self.n == other.n
    }

    fn assert_same(&self, other: &Self) {
        if !self.is_same(other) {
            panic!("Residues have different moduli");
        }
    }

    /// Return u mod N, n digits. `u` allowed to have any number of digits.
    fn s_rem(&self, u: &[Digit]) -> Vec<Digit> {
        let mut len = u.len();
        while len > 0 && u[len - 1] == 0 {
            len -= 1;
        }
        if len == 0 {
            vec![0; self.width()]
        } else if let Form::PowerOfTwo { width, mask } = &self.form {
            // w LSDs of u, reduced.
            let mut r = vec![0; *width];
            let low = core::cmp::min(len, *width);
            r[..low].copy_from_slice(&u[..low]);
            r[*width - 1] &= *mask;
            r
        } else if self.n.len() == 1 {
            vec![Arbi::div_n_by_1(None, &u[..len], self.n[0])]
        } else {
            s_rem_padded(&u[..len], &self.n)
        }
    }

    /// In: a, n digits, 0 <= a < N
    /// Out: a in the form given by `self.form`
    fn s_into_form(&self, a: Vec<Digit>) -> Vec<Digit> {
        match &self.form {
            Form::Montgomery { lambda_squared, .. } => {
                // MCA Section 2.4.2... "to convert an integer A to Montgomery
                // form", compute MontgomeryMul(A, λ^2 mod N) = A λ mod N.
                self.s_mul(&a, lambda_squared)
            }
            Form::DigitMontgomery {
                mu, lambda_squared, ..
            } => {
                let mut a = a;
                a[0] = s_single_digit_montgomery_mul(
                    a[0],
                    *lambda_squared,
                    self.n[0],
                    *mu,
                );
                a
            }
            Form::TwoDigitMontgomery {
                mu, lambda_squared, ..
            } => {
                let modulus = [self.n[0], self.n[1]];
                let x = [a[0], a[1]];
                s_two_digit_montgomery_mul(x, *lambda_squared, modulus, *mu)
                    .to_vec()
            }
            Form::PowerOfTwo { .. }
            | Form::SingleDigit(_)
            | Form::TwoDigitDivision(_)
            | Form::Division { .. } => a,
        }
    }

    /// In: a, n digits, in the form given by `self.form`
    /// Out: the residue as an integer in [0, N), n digits
    fn s_from_form(&self, a: &[Digit]) -> Vec<Digit> {
        match &self.form {
            Form::Montgomery {
                interleaved, mu, ..
            } => {
                // Mont(A, 1) = REDC(A). HAC 14.94 (3)
                let mut r = vec![0; self.n.len()];
                Montgomery::with_mu(&self.n, *mu, *interleaved)
                    .redc_residue(&mut r, a);
                r
            }
            Form::DigitMontgomery { mu, .. } => {
                vec![s_single_digit_montgomery_mul(a[0], 1, self.n[0], *mu)]
            }
            Form::TwoDigitMontgomery { mu, .. } => {
                // Mont(A, 1). HAC 14.94 (3)
                let modulus = [self.n[0], self.n[1]];
                s_two_digit_montgomery_mul([a[0], a[1]], [1, 0], modulus, *mu)
                    .to_vec()
            }
            Form::PowerOfTwo { .. }
            | Form::SingleDigit(_)
            | Form::TwoDigitDivision(_)
            | Form::Division { .. } => a.to_vec(),
        }
    }

    /// One, in the form given by `self.form`.
    fn s_one(&self) -> Vec<Digit> {
        match &self.form {
            Form::Montgomery { lambda, .. } => lambda.clone(),
            Form::DigitMontgomery { lambda, .. } => vec![*lambda],
            Form::TwoDigitMontgomery { lambda, .. } => lambda.to_vec(),
            Form::PowerOfTwo { .. }
            | Form::SingleDigit(_)
            | Form::TwoDigitDivision(_)
            | Form::Division { .. } => {
                let mut one = vec![0; self.width()];
                if !(self.n.len() == 1 && self.n[0] == 1) {
                    one[0] = 1;
                }
                one
            }
        }
    }

    /// a <- (a + b) mod N
    fn s_add_assign(&self, a: &mut [Digit], b: &[Digit]) {
        if let Form::PowerOfTwo { width, mask } = &self.form {
            // N divides β^w ==> (a + b) mod β^w reduces to (a + b) mod N
            s_iadd_aligned(a, b);
            a[*width - 1] &= *mask;
            return;
        }
        // MCA Algorithm 2.1
        let carry = s_iadd_aligned(a, b);
        if carry || s_cmp_aligned(a, &self.n) != Ordering::Less {
            s_isub_aligned(a, &self.n);
        }
    }

    /// a <- (a - b) mod N
    fn s_sub_assign(&self, a: &mut [Digit], b: &[Digit]) {
        if let Form::PowerOfTwo { width, mask } = &self.form {
            // N divides β^w ==> (a - b) mod β^w reduces to (a - b) mod N
            s_isub_aligned(a, b);
            a[*width - 1] &= *mask;
            return;
        }
        // a, b < N ==> -N < a - b < N. Borrow means a - b < 0; adding
        // N modulo β^n ==> a - b + N.
        if s_isub_aligned(a, b) {
            s_iadd_aligned(a, &self.n);
        }
    }

    /// a <- -a mod N
    fn s_neg_assign(&self, a: &mut [Digit]) {
        if let Form::PowerOfTwo { width, mask } = &self.form {
            // Two's complement of a in w digits, as in
            // `to_twos_complement.rs`, then reduced... β^w - a = -a (mod N).
            let mut carry = true;
            for digit in a.iter_mut() {
                let sum = (!*digit).wrapping_add(carry as Digit);
                carry = sum < (carry as Digit);
                *digit = sum;
            }
            a[*width - 1] &= *mask;
            return;
        }
        // 0 < a < N ==> 0 < N - a < N. Otherwise, a = 0, N - a = N, and the
        // result is 0.
        s_isub_aligned_from_other(a, &self.n);
        if s_cmp_aligned(a, &self.n) == Ordering::Equal {
            a.fill(0);
        }
    }

    /// a <- a b, for residues a and b in the form given by `self.form`
    fn s_mul_assign(&self, a: &mut Vec<Digit>, b: &[Digit]) {
        let n = self.width();
        match &self.form {
            Form::PowerOfTwo { mask, .. } if n == 1 => {
                a[0] = a[0].wrapping_mul(b[0]) & *mask;
            }
            Form::PowerOfTwo { mask, .. } if n <= SHORT_PRODUCT_CUTOFF => {
                let mut stack = [0 as Digit; SHORT_PRODUCT_CUTOFF];
                let c = &mut stack[..n];
                for (i, &x_i) in a.iter().enumerate() {
                    s_add_muldigit_aligned(&mut c[i..], &b[..n - i], x_i);
                }
                a.copy_from_slice(c);
                a[n - 1] &= *mask;
            }
            Form::PowerOfTwo { mask, .. } => {
                // The n LSDs of the full product, reduced
                let mul_scratch = aligned_scratch_size(n);
                let mut buffer: Vec<Digit> = vec![0; 2 * n + mul_scratch];
                let (c, mul_scratch) = buffer.split_at_mut(2 * n);
                s_mul_aligned(c, a, b, mul_scratch);
                a.copy_from_slice(&c[..n]);
                a[n - 1] &= *mask;
            }
            Form::SingleDigit(single) => a[0] = single.mulmod(a[0], b[0]),
            Form::DigitMontgomery { mu, .. } => {
                a[0] =
                    s_single_digit_montgomery_mul(a[0], b[0], self.n[0], *mu);
            }
            Form::TwoDigitMontgomery { mu, .. } => {
                let modulus = [self.n[0], self.n[1]];
                let r = s_two_digit_montgomery_mul(
                    [a[0], a[1]],
                    [b[0], b[1]],
                    modulus,
                    *mu,
                );
                a.copy_from_slice(&r);
            }
            Form::TwoDigitDivision(divisor) => {
                let r = divisor.mulmod(s_ddigit(a), s_ddigit(b));
                a.copy_from_slice(&s_digits(r));
            }
            Form::Montgomery {
                interleaved: true,
                mu,
                ..
            } => {
                // HAC Algorithm 14.36... Its A has
                // n + 1 <= POWMOD_INTERLEAVED_CUTOFF + 1 digits, using stack
                let mut buffer = [0 as Digit; POWMOD_INTERLEAVED_CUTOFF + 1];
                let acc = &mut buffer[..=n];
                s_mul_interleaved(acc, a, b, &self.n, *mu);
                a.copy_from_slice(&acc[..n]);
            }
            Form::Montgomery {
                interleaved: false,
                mu,
                ..
            } => {
                let mut r = vec![0; n];
                Montgomery::with_mu(&self.n, *mu, false).mul(&mut r, a, b);
                *a = r;
            }
            Form::Division { shifted, shift } => {
                // HAC Algorithm 14.28 w/ product C (2n digits), quotient
                // (n + 1 digits), plus buffer for scratch space
                let mul_scratch = aligned_scratch_size(n);
                let div_scratch = divrem_scratch_size(n, n);
                let total = 3 * n + 1 + mul_scratch + div_scratch;
                let mut stack = [0 as Digit; DIVISION_STACK_DIGITS];
                let mut heap: Vec<Digit>;
                let buffer: &mut [Digit] = if total <= DIVISION_STACK_DIGITS {
                    &mut stack[..total]
                } else {
                    heap = vec![0; total];
                    &mut heap
                };
                let (c, buffer) = buffer.split_at_mut(2 * n);
                let (q, buffer) = buffer.split_at_mut(n + 1);
                let (mul_scratch, div_scratch) =
                    buffer.split_at_mut(mul_scratch);
                // 1. Compute x * y.
                s_mul_aligned(c, a, b, mul_scratch);
                // 2. Compute the remainder r when x * y is divided by m.
                s_reduce_by_division(a, c, q, shifted, *shift, div_scratch);
            }
        }
    }

    /// The product of two residues, in the form given by `self.form`.
    fn s_mul(&self, a: &[Digit], b: &[Digit]) -> Vec<Digit> {
        let mut r = a.to_vec();
        self.s_mul_assign(&mut r, b);
        r
    }

    /// The square of a residue, in the form given by `self.form`.
    fn s_square(&self, a: &[Digit]) -> Vec<Digit> {
        match &self.form {
            Form::Montgomery {
                interleaved: false,
                mu,
                ..
            } => {
                // REDC of a square (HAC 14.40 Remark)
                let mut r = vec![0; self.n.len()];
                Montgomery::with_mu(&self.n, *mu, false).square(&mut r, a);
                r
            }
            _ => self.s_mul(a, a),
        }
    }

    /// In: a residue a in the form given by `self.form`, e >= 0 (trimmed)
    /// Out: a^e, in the form given by `self.form`
    fn s_pow(&self, a: &[Digit], e: &[Digit]) -> Vec<Digit> {
        if e.is_empty() {
            return self.s_one();
        }
        if s_is_zero(a) {
            return a.to_vec();
        }
        match &self.form {
            Form::Montgomery {
                interleaved, mu, ..
            } => {
                // Step 2 of HAC 14.94, as in `s_powmod()`
                let mut ctx = Montgomery::with_mu(&self.n, *mu, *interleaved);
                s_pow_sliding_window(&mut ctx, a, e)
            }
            Form::DigitMontgomery { mu, .. } => {
                vec![s_single_digit_montgomery_pow(a[0], e, self.n[0], *mu)]
            }
            Form::TwoDigitMontgomery { mu, .. } => {
                let mut ctx = TwoDigitMontgomery {
                    modulus: [self.n[0], self.n[1]],
                    mu: *mu,
                };
                s_pow_sliding_window(&mut ctx, a, e)
            }
            Form::PowerOfTwo { .. }
            | Form::SingleDigit(_)
            | Form::TwoDigitDivision(_)
            | Form::Division { .. } => {
                let mut len = a.len();
                while a[len - 1] == 0 {
                    len -= 1;
                }
                let mut r =
                    s_powmod(&a[..len], e, &self.n, Reduction::choose(&self.n));
                r.resize(self.width(), 0);
                r
            }
        }
    }
}

impl PartialEq for Modulus {
    fn eq(&self, other: &Self) -> bool {
        self.is_same(other)
    }
}

impl Eq for Modulus {}

impl fmt::Debug for Modulus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Modulus({})", self.to_arbi())
    }
}

impl<'a> Residue<'a> {
    /// The [`Modulus`] this residue was created from.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(7));
    /// let x = m.residue(&Arbi::from(3));
    /// assert_eq!(x.modulus().to_arbi(), 7);
    /// ```
    pub fn modulus(&self) -> &'a Modulus {
        self.modulus
    }

    /// Return the integer \\( r \\) in this residue class such that
    /// \\( 0 \leq r \lt \text{modulus} \\).
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(7));
    /// assert_eq!(m.residue(&Arbi::from(-1)).to_arbi(), 6);
    /// ```
    pub fn to_arbi(&self) -> Arbi {
        Arbi::from_digits(self.modulus.s_from_form(&self.digits), false)
    }

    /// Return `true` if this is the residue of zero.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(7));
    /// assert!(m.residue(&Arbi::from(14)).is_zero());
    /// assert!(!m.residue(&Arbi::from(15)).is_zero());
    /// ```
    pub fn is_zero(&self) -> bool {
        s_is_zero(&self.digits)
    }

    /// Return the square of this residue.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(7));
    /// assert_eq!(m.residue(&Arbi::from(5)).square().to_arbi(), 4);
    /// ```
    pub fn square(&self) -> Self {
        Self {
            modulus: self.modulus,
            digits: self.modulus.s_square(&self.digits),
        }
    }

    /// Return this residue raised to the power `exponent`.
    ///
    /// Any residue to the power zero is the residue of one.
    ///
    /// # Panics
    /// This function panics if `exponent` is negative.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(161803));
    /// let x = m.residue(&Arbi::from(271828));
    /// assert_eq!(x.pow(&Arbi::from(314159)).to_arbi(), 105922);
    /// assert_eq!(x.pow(&Arbi::zero()), m.one());
    /// ```
    ///
    /// Panics if `exponent` is negative:
    /// ```should_panic
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(5));
    /// m.residue(&Arbi::from(2)).pow(&Arbi::from(-1));
    /// ```
    pub fn pow(&self, exponent: &Arbi) -> Self {
        if exponent.is_negative() {
            panic!("Negative exponents are not allowed.");
        }
        Self {
            modulus: self.modulus,
            digits: self.modulus.s_pow(&self.digits, &exponent.vec),
        }
    }

    /// Return the residue whose product with this one is the residue of one,
    /// if such a residue exists.
    ///
    /// If this residue and the modulus have a common factor greater than one
    /// (i.e. no such residue exists), returns `None`.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(11));
    /// let x = m.residue(&Arbi::from(3));
    /// let inverse = x.invert().unwrap();
    /// assert_eq!(inverse.to_arbi(), 4);
    /// assert_eq!(&x * &inverse, m.one());
    ///
    /// assert!(m.zero().invert().is_none());
    /// ```
    pub fn invert(&self) -> Option<Self> {
        let n = self.modulus.to_arbi();
        let inverse = self.to_arbi().invert_ref(&n)?;
        Some(self.modulus.residue(&inverse))
    }

    /// Return this residue divided by `other`, provided `other` is invertible.
    /// Otherwise, return `None`.
    ///
    /// This is the product of `self` and the inverse of `other` (see
    /// [`Residue::invert()`]).
    ///
    /// # Panics
    /// This function panics if `self` and `other` have different moduli.
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Modulus};
    ///
    /// let m = Modulus::new(&Arbi::from(7));
    /// let (a, b) = (m.residue(&Arbi::from(3)), m.residue(&Arbi::from(4)));
    /// // 6 * 4 = 24 = 3 * 7 + 3
    /// assert_eq!(a.div(&b).unwrap().to_arbi(), 6);
    /// assert!(a.div(&m.zero()).is_none());
    /// ```
    pub fn div(&self, other: &Self) -> Option<Self> {
        self.modulus.assert_same(other.modulus);
        let mut quotient = other.invert()?;
        quotient *= self;
        Some(quotient)
    }
}

impl PartialEq for Residue<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.modulus.is_same(other.modulus) && self.digits == other.digits
    }
}

impl Eq for Residue<'_> {}

impl fmt::Debug for Residue<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Residue({} mod {})",
            self.to_arbi(),
            self.modulus.to_arbi()
        )
    }
}

impl<'a> AddAssign<&Residue<'a>> for Residue<'a> {
    fn add_assign(&mut self, rhs: &Residue<'a>) {
        self.modulus.assert_same(rhs.modulus);
        self.modulus.s_add_assign(&mut self.digits, &rhs.digits);
    }
}

impl<'a> SubAssign<&Residue<'a>> for Residue<'a> {
    fn sub_assign(&mut self, rhs: &Residue<'a>) {
        self.modulus.assert_same(rhs.modulus);
        self.modulus.s_sub_assign(&mut self.digits, &rhs.digits);
    }
}

impl<'a> MulAssign<&Residue<'a>> for Residue<'a> {
    fn mul_assign(&mut self, rhs: &Residue<'a>) {
        self.modulus.assert_same(rhs.modulus);
        self.modulus.s_mul_assign(&mut self.digits, &rhs.digits);
    }
}

impl<'a> Neg for Residue<'a> {
    type Output = Residue<'a>;

    fn neg(mut self) -> Residue<'a> {
        self.modulus.s_neg_assign(&mut self.digits);
        self
    }
}

impl<'a> Neg for &Residue<'a> {
    type Output = Residue<'a>;

    fn neg(self) -> Residue<'a> {
        let mut result = self.clone();
        result.modulus.s_neg_assign(&mut result.digits);
        result
    }
}

macro_rules! derive_from_assign {
    ($Assign:ident, $assign:ident, $Binary:ident, $binary:ident, $op:tt) => {
        impl<'a> $Assign<Residue<'a>> for Residue<'a> {
            fn $assign(&mut self, rhs: Residue<'a>) {
                *self $op &rhs;
            }
        }

        impl<'a> $Binary<&Residue<'a>> for Residue<'a> {
            type Output = Residue<'a>;

            fn $binary(mut self, rhs: &Residue<'a>) -> Residue<'a> {
                self $op rhs;
                self
            }
        }

        impl<'a> $Binary<Residue<'a>> for Residue<'a> {
            type Output = Residue<'a>;

            fn $binary(mut self, rhs: Residue<'a>) -> Residue<'a> {
                self $op &rhs;
                self
            }
        }

        impl<'a> $Binary<&Residue<'a>> for &Residue<'a> {
            type Output = Residue<'a>;

            fn $binary(self, rhs: &Residue<'a>) -> Residue<'a> {
                let mut result = self.clone();
                result $op rhs;
                result
            }
        }

        impl<'a> $Binary<Residue<'a>> for &Residue<'a> {
            type Output = Residue<'a>;

            fn $binary(self, rhs: Residue<'a>) -> Residue<'a> {
                let mut result = self.clone();
                result $op &rhs;
                result
            }
        }
    };
}

derive_from_assign!(AddAssign, add_assign, Add, add, +=);
derive_from_assign!(SubAssign, sub_assign, Sub, sub, -=);
derive_from_assign!(MulAssign, mul_assign, Mul, mul, *=);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::powmod::POWMOD_REDC_CUTOFF;
    use crate::util::test::{get_seedable_rng, min_secs, random_arbi, Rng};

    extern crate std;

    #[test]
    #[should_panic(expected = "modulus cannot be zero")]
    fn zero_modulus() {
        Modulus::new(&Arbi::zero());
    }

    #[test]
    #[should_panic(expected = "Negative exponents are not allowed")]
    fn negative_exponent() {
        let m = Modulus::new(&Arbi::from(9));
        m.residue(&Arbi::from(2)).pow(&Arbi::from(-3));
    }

    #[test]
    #[should_panic(expected = "different moduli")]
    fn mixing_moduli_panics_in_mul() {
        let (nine, eight) =
            (Modulus::new(&Arbi::from(9)), Modulus::new(&Arbi::from(8)));
        let mut x = nine.residue(&Arbi::from(2));
        x *= eight.residue(&Arbi::from(2));
    }

    #[test]
    #[should_panic(expected = "different moduli")]
    fn mixing_moduli_panics_in_div() {
        let (nine, eight) =
            (Modulus::new(&Arbi::from(9)), Modulus::new(&Arbi::from(8)));
        let _ = nine
            .residue(&Arbi::from(2))
            .div(&eight.residue(&Arbi::one()));
    }

    #[test]
    fn moduli_compare_by_value() {
        let (m, k) =
            (Modulus::new(&Arbi::from(9)), Modulus::new(&Arbi::from(-9)));
        let other = Modulus::new(&Arbi::from(10));
        assert_eq!(m, k);
        assert_ne!(m, other);
        assert_eq!(m.residue(&Arbi::from(14)), k.residue(&Arbi::from(-4)));
        assert_ne!(m.residue(&Arbi::one()), other.residue(&Arbi::one()));
        let sum = m.residue(&Arbi::from(5)) + k.residue(&Arbi::from(6));
        assert_eq!(sum.to_arbi(), 2);
        assert_eq!(
            std::format!("{:?}, {:?}", m, sum),
            "Modulus(9), Residue(2 mod 9)"
        );
    }

    fn random_with_digits<R: Rng>(rng: &mut R, digits: usize) -> Arbi {
        let mut x = Arbi::zero();
        if digits > 0 {
            x.vec
                .set_digits((0..digits).map(|_| rng.gen::<Digit>()).collect());
            if x.vec[digits - 1] == 0 {
                x.vec[digits - 1] = 1;
            }
        }
        if rng.gen_bool(0.5) {
            x.negate_mut();
        }
        x
    }

    type WithResidues = fn(&Modulus, &Arbi, &Arbi) -> Option<Arbi>;
    type WithFunctions = fn(&Arbi, &Arbi, &Arbi) -> Option<Arbi>;

    fn operations() -> [(&'static str, WithResidues, WithFunctions); 8] {
        [
            (
                "residue",
                |m, a, _| Some(m.residue(a).to_arbi()),
                |a, _, n| Some(a.rem_euclid_ref(n)),
            ),
            (
                "mul",
                |m, a, b| Some((m.residue(a) * m.residue(b)).to_arbi()),
                |a, b, n| Some(a.mulmod_ref(b, n)),
            ),
            (
                "square",
                |m, a, _| Some(m.residue(a).square().to_arbi()),
                |a, _, n| Some(a.mulmod_ref(a, n)),
            ),
            (
                "div",
                |m, a, b| m.residue(a).div(&m.residue(b)).map(|r| r.to_arbi()),
                |a, b, n| a.divmod_ref(b, n),
            ),
            (
                "invert",
                |m, a, _| m.residue(a).invert().map(|r| r.to_arbi()),
                |a, _, n| a.invert_ref(n),
            ),
            (
                "sub",
                |m, a, b| Some((m.residue(a) - m.residue(b)).to_arbi()),
                |a, b, n| Some(a.submod_ref(b, n)),
            ),
            (
                "neg",
                |m, a, _| Some((-m.residue(a)).to_arbi()),
                |a, _, n| Some(a.negmod_ref(n)),
            ),
            (
                "add",
                |m, a, b| Some((m.residue(a) + m.residue(b)).to_arbi()),
                |a, b, n| Some(a.addmod_ref(b, n)),
            ),
        ]
    }

    fn random_operand<R: Rng>(rng: &mut R, n: &Arbi) -> Arbi {
        let bits = 2 * n.size() * Digit::BITS as usize;
        let x = random_arbi(rng.gen_range(0..=bits));
        if rng.gen_bool(0.5) {
            x.negate()
        } else {
            x
        }
    }

    fn assert_matches_functions<R: Rng>(rng: &mut R, n: &Arbi, pow: bool) {
        let m = Modulus::new(n);
        assert_eq!(m.to_arbi(), n.abs_ref());
        assert!(m.zero().is_zero());
        assert_eq!(m.one(), m.residue(&Arbi::one()));
        assert_eq!(m.one().is_zero(), n.abs_ref() == 1);

        let (a, b) = (random_operand(rng, n), random_operand(rng, n));
        for (name, with_residues, with_functions) in operations() {
            assert_eq!(
                with_residues(&m, &a, &b),
                with_functions(&a, &b, n),
                "{}: a = {}, b = {}, n = {}",
                name,
                a,
                b,
                n
            );
        }

        if pow {
            let x = m.residue(&a);
            assert_eq!(x.pow(&Arbi::zero()), m.one());
            let e = random_arbi(rng.gen_range(0..=2 * Digit::BITS as usize));
            assert_eq!(
                x.pow(&e).to_arbi(),
                a.powmod_ref(&e, n),
                "pow: a = {}, e = {}, n = {}",
                a,
                e,
                n
            );
        }
    }

    #[test]
    fn operator_spellings() {
        let (mut rng, _) = get_seedable_rng();
        for digits in [1usize, 3, POWMOD_INTERLEAVED_CUTOFF + 1] {
            let mut n = random_with_digits(&mut rng, digits);
            n.vec[0] |= 1;
            let m = Modulus::new(&n);
            let a = random_operand(&mut rng, &n);
            let b = random_operand(&mut rng, &n);
            let (p, q) = (|| m.residue(&a), || m.residue(&b));

            let spellings_of_add = [
                p() + q(),
                p() + &q(),
                &p() + q(),
                &p() + &q(),
                {
                    let mut t = p();
                    t += q();
                    t
                },
                {
                    let mut t = p();
                    t += &q();
                    t
                },
            ];
            for got in &spellings_of_add {
                assert_eq!(got.to_arbi(), a.addmod_ref(&b, &n));
            }

            let spellings_of_sub = [
                p() - q(),
                p() - &q(),
                &p() - q(),
                &p() - &q(),
                {
                    let mut t = p();
                    t -= q();
                    t
                },
                {
                    let mut t = p();
                    t -= &q();
                    t
                },
            ];
            for got in &spellings_of_sub {
                assert_eq!(got.to_arbi(), a.submod_ref(&b, &n));
            }

            let spellings_of_mul = [
                p() * q(),
                p() * &q(),
                &p() * q(),
                &p() * &q(),
                {
                    let mut t = p();
                    t *= q();
                    t
                },
                {
                    let mut t = p();
                    t *= &q();
                    t
                },
            ];
            for got in &spellings_of_mul {
                assert_eq!(got.to_arbi(), a.mulmod_ref(&b, &n));
            }

            for got in [-p(), -&p()] {
                assert_eq!(got.to_arbi(), a.negmod_ref(&n));
            }
            assert_eq!(p().modulus(), &m);
        }
    }

    #[test]
    fn every_small_modulus() {
        let (mut rng, _) = get_seedable_rng();
        for m in (-300i32..=300).filter(|&m| m != 0) {
            for _ in 0..20 {
                assert_matches_functions(&mut rng, &Arbi::from(m), true);
            }
        }
    }

    #[test]
    fn single_digit_moduli() {
        let (mut rng, _) = get_seedable_rng();
        for m in [1, 2, 3, Digit::MAX / 2, Digit::MAX / 2 + 1, Digit::MAX - 1] {
            for _ in 0..200 {
                assert_matches_functions(&mut rng, &Arbi::from(m), true);
            }
        }
        for _ in 0..2000 {
            let m = random_with_digits(&mut rng, 1);
            assert_matches_functions(&mut rng, &m, true);
        }
    }

    #[test]
    fn power_of_two_moduli() {
        let (mut rng, _) = get_seedable_rng();
        let widths = (0..=3 * Digit::BITS as usize + 1).chain([
            20 * Digit::BITS as usize - 1,
            20 * Digit::BITS as usize,
            40 * Digit::BITS as usize + 7,
            SHORT_PRODUCT_CUTOFF * Digit::BITS as usize - 1,
            SHORT_PRODUCT_CUTOFF * Digit::BITS as usize,
            SHORT_PRODUCT_CUTOFF * Digit::BITS as usize + 1,
            (SHORT_PRODUCT_CUTOFF + 9) * Digit::BITS as usize,
        ]);
        for s in widths {
            let n: Arbi = Arbi::one() << s;
            let rounds = if s <= 4 * Digit::BITS as usize { 20 } else { 3 };
            for _ in 0..rounds {
                assert_matches_functions(&mut rng, &n, true);
                assert_matches_functions(&mut rng, &n.negate_ref(), false);
            }
        }
    }

    #[test]
    fn two_digit_moduli() {
        let (mut rng, _) = get_seedable_rng();
        let mut extremes: Vec<Arbi> = Vec::new();
        for high in [1, 2, Digit::MAX / 2, Digit::MAX / 2 + 1, Digit::MAX] {
            for low in [0, 1, 2, Digit::MAX - 1, Digit::MAX] {
                let mut n = Arbi::zero();
                n.vec.set_digits(alloc::vec![low, high].into());
                extremes.push(n);
            }
        }
        for n in &extremes {
            for _ in 0..100 {
                assert_matches_functions(&mut rng, n, true);
            }
        }
        for _ in 0..3000 {
            let n = random_with_digits(&mut rng, 2);
            assert_matches_functions(&mut rng, &n, true);
        }
    }

    #[test]
    fn multi_digit_moduli() {
        let (mut rng, _) = get_seedable_rng();
        for digits in (2..=POWMOD_INTERLEAVED_CUTOFF + 3).chain([24, 40]) {
            for _ in 0..40 {
                let mut m = random_with_digits(&mut rng, digits);
                m.vec[0] |= 1;
                assert_matches_functions(&mut rng, &m, true);
                m.vec[0] &= !1;
                assert_matches_functions(&mut rng, &m, true);
                // Many trailing zero digits
                m.vec[0] = 0;
                assert_matches_functions(&mut rng, &m, true);
            }
        }
    }

    #[test]
    fn moduli_next_to_powers_of_the_base() {
        let (mut rng, _) = get_seedable_rng();
        for n in 1..=4usize {
            let base_pow: Arbi = Arbi::one() << (n * Digit::BITS as usize);
            for delta in [-1i32, 0, 1] {
                let m: Arbi = &base_pow + &Arbi::from(delta);
                for _ in 0..50 {
                    assert_matches_functions(&mut rng, &m, true);
                }
            }
        }
    }

    #[test]
    fn moduli_around_redc_cutoff() {
        let (mut rng, _) = get_seedable_rng();
        for digits in [POWMOD_REDC_CUTOFF, POWMOD_REDC_CUTOFF + 1] {
            for parity in [0, 1] {
                let mut m = random_with_digits(&mut rng, digits);
                m.vec[0] = (m.vec[0] & !1) | parity;
                assert_matches_functions(&mut rng, &m, false);
            }
        }
    }

    #[test]
    fn long_chain_of_operations() {
        let (mut rng, _) = get_seedable_rng();
        for digits in [1usize, 2, 5, 20] {
            let mut m = random_with_digits(&mut rng, digits);
            m.vec[0] |= 1;
            let modulus = Modulus::new(&m);
            let a = random_arbi(digits * Digit::BITS as usize);
            let mut x = modulus.residue(&a);
            let mut expected = a.rem_euclid_ref(&m);
            for step in 0..300u32 {
                let b = Arbi::from(rng.gen::<u64>());
                let y = modulus.residue(&b);
                match step % 4 {
                    0 => {
                        x *= &y;
                        expected = expected.mulmod_ref(&b, &m);
                    }
                    1 => {
                        x += &y;
                        expected = expected.addmod_ref(&b, &m);
                    }
                    2 => {
                        x = x.square();
                        expected = expected.mulmod_ref(&expected, &m);
                    }
                    _ => {
                        x -= &y;
                        expected = expected.submod_ref(&b, &m);
                    }
                }
            }
            assert_eq!(x.to_arbi(), expected);
        }
    }

    #[test]
    #[ignore]
    fn time_mul_against_mulmod() {
        let (mut rng, _) = get_seedable_rng();
        let mut sink = 0usize;
        for digits in [1usize, 2, 4, 8, 16, 32, 64, 128] {
            let mut m = random_with_digits(&mut rng, digits).abs();
            m.vec[0] |= 1;
            let a = random_with_digits(&mut rng, digits).rem_euclid_ref(&m);
            let b = random_with_digits(&mut rng, digits).rem_euclid_ref(&m);
            let modulus = Modulus::new(&m);
            let (x, y) = (modulus.residue(&a), modulus.residue(&b));
            let reps = 2000;

            let function = min_secs(
                7,
                || {
                    let mut r = a.clone();
                    for _ in 0..reps {
                        r = r.mulmod_ref(&b, &m);
                    }
                    sink ^= r.vec.first().map_or(0, |&d| d as usize);
                },
                1,
            );
            let residue = min_secs(
                7,
                || {
                    let mut r = x.clone();
                    for _ in 0..reps {
                        r *= &y;
                    }
                    sink ^= r.digits[0] as usize;
                },
                1,
            );
            let function_add = min_secs(
                7,
                || {
                    let mut r = a.clone();
                    for _ in 0..reps {
                        r = r.addmod_ref(&b, &m);
                    }
                    sink ^= r.vec.first().map_or(0, |&d| d as usize);
                },
                1,
            );
            let residue_add = min_secs(
                7,
                || {
                    let mut r = x.clone();
                    for _ in 0..reps {
                        r += &y;
                    }
                    sink ^= r.digits[0] as usize;
                },
                1,
            );
            std::println!(
                "digits = {:>3}: addmod_ref {:>8.1} ns, Residue {:>8.1} ns, \
                 ratio {:.2}",
                digits,
                function_add / reps as f64 * 1e9,
                residue_add / reps as f64 * 1e9,
                function_add / residue_add
            );
            std::println!(
                "digits = {:>3}: mulmod_ref {:>8.1} ns, Residue {:>8.1} ns, \
                 ratio {:.2}",
                digits,
                function / reps as f64 * 1e9,
                residue / reps as f64 * 1e9,
                function / residue
            );
        }
        std::println!("sink = {}", sink);
    }

    #[test]
    fn s_rem_ignores_leading_zero_digits() {
        let (mut rng, _) = get_seedable_rng();
        let bits = Digit::BITS as usize;
        let moduli = [
            Arbi::one(),
            Arbi::from(7),
            Arbi::from(10),
            Arbi::one() << (bits + 3),
            Arbi::one() << (2 * bits),
            random_arbi(2 * bits) | Arbi::one(),
            random_arbi(2 * bits) + 2,
            random_arbi(5 * bits) | Arbi::one(),
            (random_arbi(5 * bits) << 1_u32) + 2,
        ];
        for n in &moduli {
            let m = Modulus::new(n);
            for _ in 0..20 {
                let x = random_arbi(rng.gen_range(0..=8 * bits));
                let mut digits: Vec<Digit> = x.vec.to_vec();
                let expected = m.s_rem(&digits);
                assert_eq!(expected.len(), m.width());
                assert_eq!(Arbi::from_slice(&expected, false), &x % n);
                digits.extend_from_slice(&[0, 0, 0]);
                assert_eq!(m.s_rem(&digits), expected);
            }
            assert_eq!(m.s_rem(&[0, 0]), vec![0; m.width()]);
        }
    }
}
