use crate::comparisons::s_size;
use crate::digits::Digits;
use crate::ops::mul::impls::{s_mul_general, s_mul_gradeschool};
use crate::ops::mul::square::{s_square, s_square_quadratic};
use crate::ops::mul::{scratch_size, square_scratch_size};
use crate::{Arbi, BitCount, DDigit, Digit};
use alloc::vec::Vec;

// TODO: not the most elegant, maybe drop altogether.
/// Powers known to have <= this number of digits use the stack for intermediate
/// computations for efficiency.
const POW_STACK_DIGITS: usize = 96;
const POW_STACK_DIGITS_MEDIUM: usize = 48;
const POW_STACK_DIGITS_SMALL: usize = 16;

/// Return `self` to the power `exponent`.
///
/// # Usage
/// ```
/// use arbi::{Arbi, Pow};
///
/// let mut a = Arbi::from(2);
///
/// // Raise an `Arbi` integer to the power of a `usize` (`u128` also supported,
/// // up to a certain range).
/// a = a.pow(125_usize);
/// assert_eq!(a, 1_u128 << 125);
///
/// // Raise an `Arbi` integer to the power of another `Arbi`
/// a = a.pow(Arbi::from(2));
/// assert_eq!(a, Arbi::from_str_radix(
///     "400000000000000000000000000000000000000000000000000000000000000",
///     16
/// ).unwrap());
/// a = a.pow(&Arbi::from(2));
/// assert_eq!(a, Arbi::from_str_radix(
///     "1000000000000000000000000000000000000000000000000000000000000000000000\
///      00000000000000000000000000000000000000000000000000000000",
///     16
/// ).unwrap());
/// ```
///
/// A sufficient condition for the left shift operation to lead to exhaustion
/// of the internal digit vector's maximum capacity is that base is at least 2
/// in absolute value and that the exponent is greater than or equal to
/// [`Arbi::MAX_BITS`] (a value greater than `usize::MAX`). Rather than allow
/// programs to run a computation that is guaranteed to run out of memory,
/// programs will panic if these conditions are met:
/// ```should_panic
/// use arbi::{Arbi, Pow};
///
/// let mut a = Arbi::from(Arbi::MAX_BITS);
/// let mut one = Arbi::neg_one();
/// let mut two = Arbi::from(2);
///
/// one = one.pow(&a); // Ok
/// assert_eq!(one, 1);
///
/// two = two.pow(&a); // Panics
/// ```
///
/// Negative exponents will panic:
/// ```should_panic
/// use arbi::{Arbi, Pow};
///
/// let mut a = Arbi::from(2);
/// a = a.pow(Arbi::from(-10));
/// ```
///
/// # Panics
/// - If the exponent is negative.
/// - If the result is known to need more than [`Arbi::MAX_BITS`] bits, which
///   is more than an `Arbi` can hold (see above). The panic message says that
///   the operation "will require a capacity greater than the maximum allowed
///   for Vec".
/// - If the memory for the result cannot be allocated. The panic message says
///   that the operation "will require more memory than can be allocated".
pub trait Pow<T> {
    /// The return type of `pow()`.
    type Output;
    ///  Return `self` to the power `exponent`.
    fn pow(self, exponent: T) -> Self::Output;
}

pub(crate) trait PowAssign<T> {
    #[allow(dead_code)]
    fn pow_assign(&mut self, exponent: T);
}

impl Pow<usize> for Arbi {
    type Output = Self;

    fn pow(self, exp: usize) -> Arbi {
        (&self).pow(exp)
    }
}

impl<'a> Pow<&'a usize> for Arbi {
    type Output = Self;

    fn pow(self, exp: &'a usize) -> Arbi {
        self.pow(*exp)
    }
}

impl<'a> Pow<&'a usize> for &Arbi {
    type Output = Arbi;

    fn pow(self, exp: &'a usize) -> Arbi {
        if *exp == 0 {
            return 1.into();
        }

        if self == 0 || self == 1 {
            return self.clone();
        }
        if self == -1 {
            return if exp % 2 == 0 { 1.into() } else { (-1).into() };
        }

        // Guard against attempts to exponentiate when we know it will lead to
        // vectors max capacity to be exceeded. If base == 2 and exp > 0, the
        // result of 2 ** exp will have a bit length of exp + 1 bits. Big
        // integers are constrained such that their bit length is less than or
        // equal to MAX_BITS. Thus, we require that (exp + 1 <= MAX_BITS) <==>
        // (exp <= MAX_BITS - 1).
        if *exp as u128 >= Arbi::MAX_BITS {
            panic!(
                "This exponentiation operation will require a capacity greater \
                 than the maximum allowed for Vec."
            );
        }

        Arbi::exponentiation_left_to_right_usize(self, *exp)
    }
}

impl Pow<usize> for &Arbi {
    type Output = Arbi;

    fn pow(self, exp: usize) -> Arbi {
        self.pow(&exp)
    }
}

impl Pow<Arbi> for Arbi {
    type Output = Arbi;

    fn pow(self, exp: Arbi) -> Arbi {
        (&self).pow(&exp)
    }
}

impl<'a> Pow<&'a Arbi> for &Arbi {
    type Output = Arbi;

    fn pow(self, exp: &'a Arbi) -> Arbi {
        if exp < 0 {
            panic!("Negative exponents are not allowed.");
        }
        if exp == 0 {
            return 1.into();
        }

        if *self == 0 || *self == 1 {
            return self.clone();
        }
        if *self == -1 {
            return if exp.is_even() { 1.into() } else { (-1).into() };
        }

        // Guard against attempts to exponentiate when we know it will lead to
        // vectors max capacity to be exceeded. If base == 2 and exp > 0, the
        // result of 2 ** exp will have a bit length of exp + 1 bits. Big
        // integers are constrained such that their bit length is less than or
        // equal to MAX_BITS. Thus, we require that (exp + 1 <= MAX_BITS) <==>
        // (exp <= MAX_BITS - 1).
        if exp >= Arbi::MAX_BITS {
            panic!(
                "This exponentiation operation will require a capacity greater \
                 than the maximum allowed for Vec."
            );
        }

        Arbi::exponentiation_left_to_right_u128(
            self,
            match exp.checked_to_u128() {
                Some(val) => val,
                None => panic!("Exponent does not fit in a u128."),
            },
        )
    }
}

impl Pow<Arbi> for &Arbi {
    type Output = Arbi;

    fn pow(self, exp: Arbi) -> Arbi {
        self.pow(&exp)
    }
}

impl<'a> Pow<&'a Arbi> for Arbi {
    type Output = Arbi;

    fn pow(self, exp: &'a Arbi) -> Arbi {
        (&self).pow(exp)
    }
}

/// Helpers for Algorithm 2.12 LeftToRightBinaryExp (x)
trait PowerInProgress {
    /// (4) x <- x^2
    fn square(&mut self);

    /// (5) x <- a x, (a > 0, x >= a)
    fn multiply(&mut self, a: &[Digit]);
}

/// For small results, x from Algorithm 2.12 will be in one of the two arrays
/// on the stack. The second array is for the subsequent product (holds x
/// next).
struct PowerOnStack<const N: usize> {
    arrays: [[Digit; N]; 2],
    /// Index of array with x
    holder: usize,
    /// Size of x (in digits)
    size: usize,
}

impl<const N: usize> PowerOnStack<N> {
    /// x <- 0
    #[inline]
    fn zero() -> Self {
        Self {
            arrays: [[0; N]; 2],
            holder: 0,
            size: 0,
        }
    }

    /// x <- integer with given digits
    #[inline]
    fn assign(&mut self, x: &[Digit]) {
        self.arrays[self.holder][..x.len()].copy_from_slice(x);
        self.size = x.len();
    }

    #[inline]
    fn x(&self) -> &[Digit] {
        &self.arrays[self.holder][..self.size]
    }

    /// x and the array that does not hold it
    #[inline]
    fn x_and_spare_array(&mut self) -> (&[Digit], &mut [Digit; N]) {
        let (first, second) = self.arrays.split_at_mut(1);
        if self.holder == 0 {
            (&first[0][..self.size], &mut second[0])
        } else {
            (&second[0][..self.size], &mut first[0])
        }
    }
}

impl<const N: usize> PowerInProgress for PowerOnStack<N> {
    #[inline]
    fn square(&mut self) {
        let (x, spare) = self.x_and_spare_array();
        let square = &mut spare[..2 * x.len()];
        s_square_quadratic(square, x);
        self.size = s_size(square);
        self.holder ^= 1;
    }

    #[inline]
    fn multiply(&mut self, a: &[Digit]) {
        let (x, spare) = self.x_and_spare_array();
        let product = &mut spare[..x.len() + a.len()];
        s_mul_gradeschool(product, x, a);
        self.size = s_size(product);
        self.holder ^= 1;
    }
}

/// For larger results, x from Algorithm 2.12 will be an `Arbi` integer. A
/// second integer is for the subsequent product (exchanged for x next). Scratch
/// space for multiplications.
struct PowerOnHeap {
    x: Arbi,
    product: Arbi,
    scratch: Vec<Digit>,
}

impl PowerOnHeap {
    fn grow_scratch(&mut self, size: usize) {
        if self.scratch.len() < size {
            self.scratch.resize(size, 0);
        }
    }
}

impl PowerInProgress for PowerOnHeap {
    fn square(&mut self) {
        let n = self.x.size();
        self.grow_scratch(square_scratch_size(n));
        self.product.vec.clear();
        self.product.vec.resize(2 * n, 0);
        s_square(&mut self.product.vec, &self.x.vec, &mut self.scratch);
        self.product.trim();
        core::mem::swap(&mut self.x, &mut self.product);
    }

    fn multiply(&mut self, a: &[Digit]) {
        let n = self.x.size();
        self.grow_scratch(scratch_size(n, a.len()));
        self.product.vec.clear();
        self.product.vec.resize(n + a.len(), 0);
        s_mul_general(&mut self.product.vec, &self.x.vec, a, &mut self.scratch);
        self.product.trim();
        core::mem::swap(&mut self.x, &mut self.product);
    }
}

impl Arbi {
    fn exponentiation_left_to_right_usize(a: &Self, e: usize) -> Arbi {
        Self::exponentiation_left_to_right_u128(a, e as u128)
    }

    /*
    Algorithm 2.12 LeftToRightBinaryExp from Brent and Zimmermann, Modern
    Computer Arithmetic.

    In: a, e, N positive integers
    Out: x = a^e mod N
    (1) let (e_l e_{l-1} ... e_1 e_0) be the binary representation of e, with
        e_l = 1
    (2) x <- a
    (3) for i from l - 1 downto 0 do
    (4)     x <- x^2 mod N
    (5)     if e_i = 1 then x <- a x mod N.

    In this file
        - the algorithm is applied without modulo N reductions
        - applied to |a| (sign set at the end) or the odd part of a if a is
          even
    */
    fn exponentiation_left_to_right_u128(a: &Self, e: u128) -> Arbi {
        assert!(e > 0);
        debug_assert!(!a.is_zero());
        let mut x = if a.is_odd() {
            Self::exponentiation_of_magnitude(&a.vec, e, 0)
        } else {
            Self::exponentiation_of_even(a, e)
        };
        x.set_negative(a.is_negative() && e & 1 != 0);
        x
    }

    /// Return |a|^e, assuming a != 0 is even and e >= 1.
    ///
    /// For a even, can write |a| = 2^m d with d odd. Thus, |a|^e = d^e 2^(m e).
    fn exponentiation_of_even(a: &Self, e: u128) -> Arbi {
        debug_assert!(a.is_even());
        let m: BitCount = match a.trailing_zeros() {
            Some(m) => m,
            None => unreachable!("a is not zero"),
        };

        // m e, the exponent of 2 in |a|^e = d^e 2^(m e).
        // bit_length(2^(m e)) = m e + 1.
        let m_e: BitCount = match m.checked_mul(e) {
            Some(m_e) if m_e < Arbi::MAX_BITS => m_e,
            _ => panic!(
                "This exponentiation operation will require a capacity greater \
                 than the maximum allowed for Vec."
            ),
        };

        // Extra digits needed due to multiplying 2^(m e) to d^e
        let reserve = (m_e / Digit::BITS as BitCount) as usize + 1;

        let mut x = if a.size() == 1 {
            // m < Digit::BITS, d has one digit
            let d: Digit = a.vec[0] >> m as u32;
            Self::exponentiation_of_magnitude(&[d], e, reserve)
        } else {
            let d: Arbi = a.abs_ref() >> m;
            Self::exponentiation_of_magnitude(&d.vec, e, reserve)
        };
        // x <- x 2^(m e)
        x.lshift(m_e);
        x
    }

    /// Return a^e, where a >= 1, e >= 1, with capacity for `reserve` extra
    /// digits.
    ///
    /// x is held:
    /// - if a has one digit, a single digit while x fits, then a double digit
    ///   while x fits;
    /// - for the remaining steps, a `PowerOnStack` if a^e is known to have at
    ///   most `POW_STACK_DIGITS` digits, otherwise, `PowerOnHeap`.
    fn exponentiation_of_magnitude(
        a: &[Digit],
        e: u128,
        reserve: usize,
    ) -> Arbi {
        // (1) let (e_l e_{l-1} ... e_1 e_0) be the binary representation of e,
        // with e_l = 1
        let l = u128::BITS - 1 - e.leading_zeros();
        // Step (3) has l iterations
        let mut iterations_left = l;
        // (2) x <- a
        let mut native = [0 as Digit; 2];
        let x_start: &[Digit] = if a.len() == 1 {
            // a and x, as single digits
            let a: Digit = a[0];
            let mut x: Digit = a;
            // (3) for i from l - 1 downto 0 do (while x fits in a digit)
            while iterations_left > 0 {
                let i = iterations_left - 1;
                // (4) x <- x^2
                let mut next = match x.checked_mul(x) {
                    Some(square) => square,
                    None => break,
                };
                // (5) if e_i = 1 then x <- a x
                if (e >> i) & 1 != 0 {
                    next = match next.checked_mul(a) {
                        Some(product) => product,
                        None => break,
                    };
                }
                x = next;
                iterations_left -= 1;
            }
            // a and x, as double digits
            let a = a as DDigit;
            let mut x = x as DDigit;
            // (3) for i from l - 1 downto 0 do (while x fits in a double digit)
            while iterations_left > 0 {
                let i = iterations_left - 1;
                // (4) x <- x^2
                let mut next = match x.checked_mul(x) {
                    Some(square) => square,
                    None => break,
                };
                // (5) if e_i = 1 then x <- a x
                if (e >> i) & 1 != 0 {
                    next = match next.checked_mul(a) {
                        Some(product) => product,
                        None => break,
                    };
                }
                x = next;
                iterations_left -= 1;
            }
            native[0] = x as Digit;
            native[1] = (x >> Digit::BITS) as Digit;
            if native[1] == 0 {
                &native[..1]
            } else {
                &native
            }
        } else {
            a
        };
        if iterations_left == 0 {
            return Self::from_slice_reserving(x_start, reserve);
        }

        // a < 2^b, where b = bit_length(a). Thus, a^e < 2^(b e),
        // num_digits(a^e) <= floor(b e / Digit::BITS) + 1.
        let digit_bits = Digit::BITS as BitCount;
        let b = a.len() as BitCount * digit_bits
            - a[a.len() - 1].leading_zeros() as BitCount;
        let max_digits: Option<usize> = b
            .checked_mul(e)
            .and_then(|bits| usize::try_from(bits / digit_bits + 1).ok());

        // Plus one more digit than a^e may have
        const SMALL: usize = POW_STACK_DIGITS_SMALL + 1;
        const MEDIUM: usize = POW_STACK_DIGITS_MEDIUM + 1;
        const LARGE: usize = POW_STACK_DIGITS + 1;
        match max_digits {
            Some(digits) if digits <= POW_STACK_DIGITS_SMALL => {
                Self::exponentiation_on_stack::<SMALL>(
                    a,
                    e,
                    x_start,
                    iterations_left,
                    reserve,
                )
            }
            Some(digits) if digits <= POW_STACK_DIGITS_MEDIUM => {
                Self::exponentiation_on_stack::<MEDIUM>(
                    a,
                    e,
                    x_start,
                    iterations_left,
                    reserve,
                )
            }
            Some(digits) if digits <= POW_STACK_DIGITS => {
                Self::exponentiation_on_stack::<LARGE>(
                    a,
                    e,
                    x_start,
                    iterations_left,
                    reserve,
                )
            }
            _ => Self::exponentiation_on_heap(
                a,
                e,
                x_start,
                iterations_left,
                max_digits,
                reserve,
            ),
        }
    }

    /// The last `iterations_left` iterations of step (3) of Algorithm 2.12,
    /// starting from x = `x_start`, with x in a `PowerOnStack<N>`. a^e must
    /// have fewer than N digits. The result has capacity for `reserve` more
    /// digits than it has.
    #[inline(never)]
    fn exponentiation_on_stack<const N: usize>(
        a: &[Digit],
        e: u128,
        x_start: &[Digit],
        iterations_left: u32,
        reserve: usize,
    ) -> Arbi {
        let mut x = PowerOnStack::<N>::zero();
        x.assign(x_start);
        Self::remaining_iterations(&mut x, a, e, iterations_left);
        Self::from_slice_reserving(x.x(), reserve)
    }

    /// Like `exponentiation_on_stack()`, with x in a `PowerOnHeap`. a^e has at
    /// most `max_digits` digits, or if `None`, more than a Vec allows.
    fn exponentiation_on_heap(
        a: &[Digit],
        e: u128,
        x_start: &[Digit],
        iterations_left: u32,
        max_digits: Option<usize>,
        reserve: usize,
    ) -> Arbi {
        // Both integers of the `PowerOnHeap` are allocated the capacity that
        // the biggest prod may require (one digit more than a^e may have).
        let capacity: usize = match max_digits.and_then(|d| d.checked_add(1)) {
            Some(capacity) => capacity,
            // b e / Digit::BITS does not fit in a usize. a >= 2^(b - 1), so
            // a^e >= 2^((b - 1) e), where (b - 1) e >= b e / 2 as b >= 2; a^e
            // has more than `Arbi::MAX_BITS` bits.
            None => panic!(
                "This exponentiation operation will require a capacity greater \
                 than the maximum allowed for Vec."
            ),
        };
        let mut power = PowerOnHeap {
            x: Arbi::zero(),
            product: Arbi::zero(),
            scratch: Vec::new(),
        };
        // If this much memory cannot be allocated, panic now.
        Self::reserve_exact_or_panic(&mut power.x.vec, capacity);
        // If cannot be allocated a second time, let capacity grow as required
        // for `product`.
        let _ = power.product.vec.try_reserve_exact(capacity);
        power.x.vec.extend_from_slice(x_start);
        Self::remaining_iterations(&mut power, a, e, iterations_left);

        // `max_digits` is an upperbound. Leave it with capacity for its digits
        // and `reserve` more exactly.
        let mut x = power.x;
        let size = x.size();
        x.vec.shrink_to(size.saturating_add(reserve));
        Self::reserve_exact_or_panic(&mut x.vec, reserve);
        x
    }

    /// The last `iterations_left` iterations of step (3) of Algorithm 2.12.
    fn remaining_iterations<P: PowerInProgress>(
        x: &mut P,
        a: &[Digit],
        e: u128,
        iterations_left: u32,
    ) {
        // (3) for i from l - 1 downto 0 do
        for i in (0..iterations_left).rev() {
            // (4) x <- x^2
            x.square();
            // (5) if e_i = 1 then x <- a x
            if (e >> i) & 1 != 0 {
                x.multiply(a);
            }
        }
    }

    /// Return the nonnegative integer with `digits` with capacity for
    /// `reserve` more digits.
    fn from_slice_reserving(digits: &[Digit], reserve: usize) -> Arbi {
        let mut vec = Digits::new();
        Self::reserve_exact_or_panic(&mut vec, digits.len() + reserve);
        vec.extend_from_slice(digits);
        let mut x = Arbi::from_parts(vec, false);
        x.trim();
        x
    }

    /// Reserve capacity for exactly `additional` more digits or panic if
    /// that memory cannot be allocated.
    fn reserve_exact_or_panic(vec: &mut Digits, additional: usize) {
        if vec.try_reserve_exact(additional).is_err() {
            panic!(
                "This exponentiation operation will require more memory than \
                 can be allocated."
            );
        }
    }
}

impl Pow<u128> for &Arbi {
    type Output = Arbi;

    fn pow(self, exp: u128) -> Arbi {
        if exp == 0 {
            return 1.into();
        }
        if self == 0 || self == 1 {
            return self.clone();
        }
        if self == -1 {
            return if exp % 2 == 0 { 1.into() } else { (-1).into() };
        }
        if exp >= Arbi::MAX_BITS {
            panic!(
                "This exponentiation operation will require a capacity greater \
                 than the maximum allowed for Vec."
            );
        }
        Arbi::exponentiation_left_to_right_u128(self, exp)
    }
}

impl Pow<&u128> for &Arbi {
    type Output = Arbi;

    fn pow(self, exp: &u128) -> Arbi {
        self.pow(*exp)
    }
}

impl Pow<u128> for Arbi {
    type Output = Arbi;

    fn pow(self, exp: u128) -> Arbi {
        (&self).pow(exp)
    }
}

impl Pow<&u128> for Arbi {
    type Output = Arbi;

    fn pow(self, exp: &u128) -> Arbi {
        (&self).pow(*exp)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negative_one_base() {
        let neg_one = Arbi::neg_one();
        for exp in [1_u32, 2, 3, 4, 101, 1000, u32::MAX - 1, u32::MAX] {
            let expected = if exp % 2 == 0 { 1 } else { -1 };
            assert_eq!((&neg_one).pow(&(exp as usize)), expected);
            assert_eq!((&neg_one).pow(exp as usize), expected);
            assert_eq!(neg_one.clone().pow(exp as usize), expected);
            assert_eq!((&neg_one).pow(exp as u128), expected);
            assert_eq!((&neg_one).pow(&Arbi::from(exp)), expected);
        }
        assert_eq!((&neg_one).pow(u128::MAX - 1), 1);
        assert_eq!((&neg_one).pow(u128::MAX), -1);
    }

    #[test]
    fn smoke_against_repeated_multiplication() {
        use crate::util::test::{get_seedable_rng, random_arbi, Rng};
        use crate::Digit;

        let (mut rng, _) = get_seedable_rng();
        for _ in 0..600 {
            let base_bits = if rng.gen::<bool>() {
                rng.gen_range(1..=Digit::BITS as usize)
            } else {
                rng.gen_range(1..=4 * Digit::BITS as usize)
            };
            let mut base = random_arbi(base_bits);
            if rng.gen::<bool>() {
                base = -base;
            }
            let exp: usize = rng.gen_range(0..=40);

            let mut expected = Arbi::one();
            for _ in 0..exp {
                expected *= &base;
            }

            assert_eq!((&base).pow(exp), expected, "{} ** {}", base, exp);
            assert_eq!((&base).pow(exp as u128), expected);
            assert_eq!((&base).pow(&Arbi::from(exp)), expected);
            assert_eq!(base.clone().pow(exp), expected);
        }
    }

    #[test]
    fn around_stack_bound() {
        use crate::util::test::random_arbi;
        use crate::Digit;

        for stack_digits in [
            POW_STACK_DIGITS_SMALL,
            POW_STACK_DIGITS_MEDIUM,
            POW_STACK_DIGITS,
        ] {
            let bound = stack_digits * Digit::BITS as usize;
            for base_bits in [
                2,
                3,
                7,
                Digit::BITS as usize - 1,
                Digit::BITS as usize,
                Digit::BITS as usize + 1,
                2 * Digit::BITS as usize,
                5 * Digit::BITS as usize + 3,
            ] {
                for _ in 0..8 {
                    let mut base = random_arbi(base_bits);
                    base.set_bit(base_bits as crate::BitCount - 1);
                    let largest: Arbi = (Arbi::one() << base_bits) - 1;
                    for base in [base, largest] {
                        let middle = bound / base_bits;
                        for exp in middle.saturating_sub(3).max(1)..=middle + 3
                        {
                            let mut expected = Arbi::one();
                            for _ in 0..exp {
                                expected *= &base;
                            }
                            assert_eq!((&base).pow(exp), expected);
                            assert_eq!(
                                (-&base).pow(exp),
                                (-&base).pow(exp as u128)
                            );
                            assert_eq!(
                                (-&base).pow(exp),
                                if exp % 2 == 0 { expected } else { -expected }
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn even_bases() {
        use crate::util::test::{get_seedable_rng, random_arbi, Rng};
        use crate::Digit;

        let (mut rng, _) = get_seedable_rng();
        for d_bits in [1, 2, 5, Digit::BITS as usize, 3 * Digit::BITS as usize]
        {
            for m in [
                1,
                2,
                Digit::BITS as usize - 1,
                Digit::BITS as usize,
                Digit::BITS as usize + 1,
                2 * Digit::BITS as usize + 5,
            ] {
                for _ in 0..6 {
                    let mut d = random_arbi(d_bits);
                    d.set_bit(0);
                    let mut base: Arbi = d << m;
                    if rng.gen::<bool>() {
                        base = -base;
                    }
                    for exp in [1_usize, 2, 3, 4, 7, rng.gen_range(8..=50)] {
                        let mut expected = Arbi::one();
                        for _ in 0..exp {
                            expected *= &base;
                        }
                        assert_eq!((&base).pow(exp), expected);
                        assert_eq!((&base).pow(&Arbi::from(exp)), expected);
                    }
                }
            }
        }
        for exp in 1..=300_usize {
            assert_eq!(
                Arbi::from(10).pow(exp),
                Arbi::from(5).pow(exp) << exp,
                "10 ** {}",
                exp
            );
        }
    }

    #[test]
    fn large_results() {
        use crate::util::test::random_arbi;
        use crate::Digit;

        let cases: [(Arbi, usize); 9] = [
            (Arbi::from(Digit::MAX), 4000),
            (random_arbi(2000 * Digit::BITS as usize) + 1, 5),
            (Arbi::from(3), 1 << 17),
            (Arbi::from(3), (1 << 17) + 1),
            (Arbi::from(-5), 70001),
            (Arbi::from(Digit::MAX), 2500),
            (random_arbi(7 * Digit::BITS as usize) + 1, 301),
            (random_arbi(40 * Digit::BITS as usize) + 1, 50),
            (random_arbi(300 * Digit::BITS as usize) + 1, 7),
        ];
        for (base, exp) in cases {
            let half = (&base).pow(exp / 2);
            let mut expected = &half * &half;
            if exp % 2 == 1 {
                expected *= &base;
            }
            let power = (&base).pow(exp);
            assert_eq!(power, expected);
            assert_eq!(power.is_negative(), base.is_negative() && exp % 2 == 1);
        }
    }

    #[test]
    fn largest_results_on_stack() {
        for (base, exp) in [
            ((1_u64 << 31) - 1, 33_usize),
            ((1 << 31) - 1, 99),
            ((1 << 31) - 1, 198),
            ((1 << 61) - 1, 16),
            ((1 << 61) - 1, 50),
            ((1 << 61) - 1, 100),
        ] {
            let base = Arbi::from(base);
            let mut expected = Arbi::one();
            for _ in 0..exp {
                expected *= &base;
            }
            assert_eq!((&base).pow(exp), expected);
            let next = &expected * &base;
            assert_eq!(
                (-&base).pow(exp + 1),
                if (exp + 1) % 2 == 0 { next } else { -next }
            );
        }
    }

    #[test]
    fn exponent_of_two_at_max_bits() {
        extern crate std;

        for m in [2_u32, 4, 64, 100] {
            // Least e with m e >= Arbi::MAX_BITS
            let e = (Arbi::MAX_BITS + (m as u128 - 1)) / m as u128;
            assert!(e < Arbi::MAX_BITS);
            assert!(m as u128 * e >= Arbi::MAX_BITS);
            assert!(m as u128 * (e - 1) < Arbi::MAX_BITS);
            for d in [1, 3, -7] {
                let a: Arbi = Arbi::from(d) << m;
                let result = std::panic::catch_unwind(|| (&a).pow(e));
                assert!(result.is_err(), "({} * 2^{})^{}", d, m, e);
            }
        }
    }

    /// ```text
    /// cargo test --release --features "std,rand" -p arbi exponentiation::tests::tune_pow_stack_digits -- --ignored --nocapture
    /// ```
    #[test]
    #[ignore]
    fn tune_pow_stack_digits() {
        extern crate std;
        use crate::util::test::{min_secs, random_arbi};
        use crate::{BitCount, Digit};
        use std::println;

        fn time<const N: usize>(a: &Arbi, e: u128, sink: &mut usize) -> f64 {
            let bits = a.size_bits() * e;
            let max_digits = (bits / Digit::BITS as BitCount) as usize + 1;
            assert!(max_digits < N);
            let l = u128::BITS - 1 - e.leading_zeros();
            let reps = 1 + 200_000 / (max_digits * max_digits);
            let stack = min_secs(
                9,
                || {
                    *sink += Arbi::exponentiation_on_stack::<N>(
                        &a.vec, e, &a.vec, l, 0,
                    )
                    .size()
                },
                reps,
            );
            let heap = min_secs(
                9,
                || {
                    *sink += Arbi::exponentiation_on_heap(
                        &a.vec,
                        e,
                        &a.vec,
                        l,
                        Some(max_digits),
                        0,
                    )
                    .size()
                },
                reps,
            );
            println!(
                "{:>10}{:>8}{:>8}{:>12.1}{:>12.1}{:>8.3}",
                a.size(),
                e,
                max_digits,
                stack / reps as f64 * 1e9,
                heap / reps as f64 * 1e9,
                stack / heap
            );
            stack / heap
        }

        let mut sink = 0;
        println!(
            "{:>10}{:>8}{:>8}{:>12}{:>12}{:>8}",
            "a digits", "e", "digits", "stack (ns)", "heap (ns)", "ratio"
        );
        macro_rules! run {
            ($($digits:literal),*) => {
                $(
                    for a_digits in [1_usize, 2, 4] {
                        let a_bits = a_digits * Digit::BITS as usize;
                        let mut a = random_arbi(a_bits);
                        a.set_bit(0);
                        a.set_bit(a_bits as BitCount - 1);
                        let e = ($digits - 1) / a_digits;
                        if e >= 2 {
                            time::<{ $digits + 1 }>(&a, e as u128, &mut sink);
                        }
                    }
                )*
            };
        }
        run!(8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 96, 112, 128, 160);
        println!("(checksum {})", sink);
    }

    #[test]
    fn too_large_results_panic_with_documented_messages() {
        extern crate std;
        use alloc::string::String;

        fn message(a: Arbi, e: u128) -> String {
            let payload = std::panic::catch_unwind(|| (&a).pow(e))
                .expect_err("should have panicked");
            match payload.downcast_ref::<&str>() {
                Some(message) => String::from(*message),
                None => payload
                    .downcast_ref::<String>()
                    .expect("a string payload")
                    .clone(),
            }
        }

        let capacity = "will require a capacity greater than the maximum";
        let memory = "will require more memory than can be allocated";
        let max = Arbi::MAX_BITS;

        assert!(message(Arbi::from(2), max).contains(capacity));
        assert!(message(Arbi::from(-3), max + 1).contains(capacity));
        assert!(message(Arbi::from(4), max / 2).contains(capacity));
        assert!(message(Arbi::from(-12), max / 2).contains(capacity));
        assert!(message(Arbi::from(u64::MAX), max - 1).contains(capacity));
        assert!(message(Arbi::from(2), max - 1).contains(memory));
        assert!(message(Arbi::from(3), max - 1).contains(memory));
        assert!(message(Arbi::from(-6), max - 2).contains(memory));
    }

    #[test]
    fn magnitude_one() {
        for e in [1_u128, 2, 3, u64::MAX as u128, 1 << 127, u128::MAX] {
            for reserve in [0_usize, 1, 9] {
                let x = Arbi::exponentiation_of_magnitude(&[1], e, reserve);
                assert_eq!(x, 1);
                assert!(!x.is_negative());
                assert!(x.capacity() > reserve);
            }
        }
    }

    #[test]
    fn capacity_of_results() {
        use crate::util::test::random_arbi;
        use crate::Digit;

        fn assert_capacity(x: &Arbi, reserve: usize) {
            let needed = x.size() + reserve;
            assert!(x.capacity() >= needed, "{} < {}", x.capacity(), needed);
            assert!(
                x.capacity() <= needed + needed / 10 + 4,
                "capacity {} for {} digits",
                x.capacity(),
                needed
            );
        }

        for (a, e) in [(3 as Digit, 5_u128), (3, 180), (5, 4500), (7, 70000)] {
            for reserve in [0_usize, 1, 7, 10_000] {
                let x = Arbi::exponentiation_of_magnitude(&[a], e, reserve);
                assert_capacity(&x, reserve);
            }
            assert_capacity(&Arbi::from(a).pow(e), 0);
        }
        for digits in [2_usize, 9, 55] {
            let a: Arbi = random_arbi(digits * Digit::BITS as usize) + 1;
            for e in [1_usize, 5, 45] {
                assert_capacity(&(&a).pow(e), 0);
            }
        }
        for m in [1_usize, 5, 63, 64, 65, 130] {
            for d_bits in [1_usize, 5, 64, 70, 190] {
                let mut d = random_arbi(d_bits);
                d.set_bit(0);
                let a: Arbi = d << m;
                for e in [1_usize, 2, 3, 10, 40, 300] {
                    let x = (&a).pow(e);
                    assert!(x.capacity() >= x.size());
                    assert!(
                        x.capacity() <= x.size() + x.size() / 10 + 4,
                        "capacity {} for {} digits",
                        x.capacity(),
                        x.size()
                    );
                }
            }
        }
    }

    #[test]
    fn powers_of_two_and_of_all_ones_digits() {
        use crate::Digit;

        for exp in [1_usize, 2, 3, 63, 64, 65, 127, 128, 129, 1000] {
            assert_eq!(Arbi::from(2).pow(exp), Arbi::one() << exp);
            assert_eq!(
                Arbi::from(-2).pow(exp),
                if exp % 2 == 0 {
                    Arbi::one() << exp
                } else {
                    -(Arbi::one() << exp)
                }
            );
        }
        for k in 1..=3_usize {
            let base: Arbi = (Arbi::one() << (k * Digit::BITS as usize)) - 1;
            assert_eq!((&base).pow(1_usize), base);
            for exp in 2..=(POW_STACK_DIGITS + 2) / k {
                let half = (&base).pow(exp / 2);
                let mut expected = &half * &half;
                if exp % 2 == 1 {
                    expected *= &base;
                }
                assert_eq!(
                    (&base).pow(exp),
                    expected,
                    "k = {}, e = {}",
                    k,
                    exp
                );
            }
        }
    }
    use crate::DDigit;
    use crate::SDDigit;

    #[test]
    fn zero_base() {
        let zero = Arbi::zero();
        assert_eq!((&zero).pow(9_usize), 0);
        assert_eq!(
            (&zero).pow(
                Arbi::from_str_base("987654321", 10.try_into().unwrap())
                    .unwrap()
            ),
            0
        );
    }

    #[test]
    fn zero_exponent() {
        let (zero, ddmax, sdmin) = (
            Arbi::zero(),
            Arbi::from(DDigit::MAX),
            Arbi::from(SDDigit::MIN),
        );

        assert_eq!((&zero).pow(0_usize), 1);
        assert_eq!((&ddmax).pow(0_usize), 1);
        assert_eq!((&sdmin).pow(0_usize), 1);
    }

    #[test]
    #[should_panic]
    fn negative_exponent_zero_base() {
        let zero = Arbi::zero();
        zero.pow(Arbi::neg_one());
    }

    #[test]
    #[should_panic]
    fn negative_exponent_ddmax_base() {
        let ddmax = Arbi::from(DDigit::MAX);
        ddmax.pow(Arbi::from(-9));
    }

    #[test]
    #[should_panic]
    fn negative_exponent_sdmin_base() {
        let sdmin = Arbi::from(SDDigit::MIN);
        sdmin.pow(
            Arbi::from_str_base("-90932093239", 10.try_into().unwrap())
                .unwrap(),
        );
    }

    // Should keep negative
    #[cfg(not(target_pointer_width = "64"))]
    #[test]
    fn negative_base_odd_exponent() {
        let mone = Arbi::neg_one();
        let sdmin = Arbi::from(SDDigit::MIN);

        assert_eq!((&mone).pow(1_usize), -1);
        assert_eq!((&mone).pow(3_usize), -1);
        assert_eq!(sdmin.pow(23_usize), Arbi::from_str_base(
            "-15576278982380581948964421084138746384406111591549949945834451458\
              98846278001462648694944985132025705960729951317997322375288085047\
              51642692883400082761745423666832428490143668329212201902149561345\
              71925165639489309943923815222597869534386036689228554339277123009\
              45575766753370369126991084298521781809546945499265389499472871267\
              85452396817731616331124975854625984987279633462629005911338101835\
              94348131919182810880788041032667027313956749312",
             10.try_into().unwrap()
        ).unwrap());
    }

    // Should make positive
    #[cfg(not(target_pointer_width = "64"))]
    #[test]
    fn negative_base_even_exponent() {
        let mone = Arbi::neg_one();
        let sdmin = Arbi::from(SDDigit::MIN);

        assert_eq!((&mone).pow(2_usize), 1);
        assert_eq!((&mone).pow(4_usize), 1);
        assert_eq!(sdmin.pow(28_usize), Arbi::from_str_base(
            "103971031169538340124421817778820199111807322258375679185982614564\
             906679570155216302611344072176463723871679899611535689744781108885\
             100968176394849634330641511076243696694611537005274036323602361682\
             111083622989307588713647881955005902365403198712787692241264106282\
             524778965725571285894134892811769755532844845186085380730463982943\
             416543952650637325731574188048519119499346987358986072148040002877\
             450262263363146478527498944936048377329839250155330892874094061087\
             045864641276073782007832859619538558324648025212157435161184191486\
             3616",
            10.try_into().unwrap()
        ).unwrap());
    }

    #[test]
    fn guard_branch_for_arbi_with_arbi_overload() {
        let (zero, one, mone) = (Arbi::zero(), Arbi::one(), Arbi::neg_one());
        let max_bits = Arbi::from(Arbi::MAX_BITS);
        let max_bits_plus_one = Arbi::from(Arbi::MAX_BITS + 1);

        assert_eq!(zero.pow(&max_bits), 0);
        assert_eq!(one.pow(&max_bits), 1);
        assert_eq!((&mone).pow(&max_bits), 1); // even
        assert_eq!((&mone).pow(&max_bits_plus_one), -1); // odd
    }

    #[test]
    #[should_panic]
    fn guard_branch_for_arbi_with_arbi_overload_should_panic() {
        let two = Arbi::from(2);
        two.pow(Arbi::from(Arbi::MAX_BITS));
    }

    #[test]
    #[should_panic]
    fn guard_branch_for_arbi_with_arbi_overload_should_panic_p1() {
        let two = Arbi::from(2);
        two.pow(Arbi::from(Arbi::MAX_BITS + 1));
    }
}
