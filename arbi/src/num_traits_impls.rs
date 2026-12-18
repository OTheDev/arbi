//! Implementations of [`num_traits`] traits, enabled by the `num-traits`
//! feature.
//!
//! Each implementation delegates to an inherent method or operator of
//! [`Arbi`]. Traits that assume a fixed width (`Bounded`, `PrimInt`,
//! `Wrapping*`, `Saturating*`, ...) are not implemented.

use crate::{Arbi, ParseError};
use alloc::vec::Vec;
use num_traits::{
    CheckedAdd, CheckedDiv, CheckedEuclid, CheckedMul, CheckedNeg, CheckedRem,
    CheckedSub, ConstOne, ConstZero, Euclid, FromBytes, FromPrimitive, Num,
    One, Signed, ToBytes, ToPrimitive, Zero,
};

/// Requires the `num-traits` feature.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl Zero for Arbi {
    #[inline]
    fn zero() -> Self {
        Arbi::zero()
    }

    #[inline]
    fn set_zero(&mut self) {
        self.make_zero();
    }

    #[inline]
    fn is_zero(&self) -> bool {
        Arbi::is_zero(self)
    }
}

/// Requires the `num-traits` feature.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl ConstZero for Arbi {
    const ZERO: Self = Arbi::zero();
}

/// Requires the `num-traits` feature.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl One for Arbi {
    #[inline]
    fn one() -> Self {
        Arbi::one()
    }

    #[inline]
    fn set_one(&mut self) {
        self.make_one(false);
    }

    #[inline]
    fn is_one(&self) -> bool {
        !self.is_negative() && *self.vec == [1]
    }
}

/// Requires the `num-traits` feature.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl ConstOne for Arbi {
    const ONE: Self = Arbi::ONE;
}

/// Requires the `num-traits` feature.
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// use num_traits::Num;
///
/// fn sum_of_squares<T: Num + Clone>(values: &[T]) -> T {
///     values
///         .iter()
///         .fold(T::zero(), |acc, x| acc + x.clone() * x.clone())
/// }
///
/// let values = [Arbi::from(u64::MAX), Arbi::from(-3)];
/// assert_eq!(
///     sum_of_squares(&values),
///     Arbi::from(u64::MAX) * Arbi::from(u64::MAX) + 9
/// );
///
/// let a = <Arbi as Num>::from_str_radix("-zz", 36).unwrap();
/// assert_eq!(a, -1295);
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl Num for Arbi {
    type FromStrRadixErr = ParseError;

    /// Equivalent to [`Arbi::from_str_radix()`].
    ///
    /// # Panic
    /// As for the primitive integer types, panics if `radix` is not in
    /// \\( [2, 36] \\).
    #[inline]
    fn from_str_radix(src: &str, radix: u32) -> Result<Self, ParseError> {
        Arbi::from_str_radix(src, radix)
    }
}

/// Requires the `num-traits` feature.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl Signed for Arbi {
    #[inline]
    fn abs(&self) -> Self {
        self.abs_ref()
    }

    /// `self - other` if `self > other`, else zero.
    fn abs_sub(&self, other: &Self) -> Self {
        if self > other {
            self - other
        } else {
            Arbi::zero()
        }
    }

    /// `-1`, `0`, or `1`, as an `Arbi`.
    #[inline]
    fn signum(&self) -> Self {
        Arbi::from(Arbi::signum(self))
    }

    #[inline]
    fn is_positive(&self) -> bool {
        Arbi::is_positive(self)
    }

    #[inline]
    fn is_negative(&self) -> bool {
        Arbi::is_negative(self)
    }
}

/* !impl_pow */
macro_rules! impl_pow {
    // Exponent types for which `crate::Pow` is implemented
    (direct: $($exp:ty),*) => {
        $(

/// Requires the `num-traits` feature. Equivalent to [`arbi::Pow`](crate::Pow).
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl num_traits::Pow<$exp> for Arbi {
    type Output = Arbi;

    #[inline]
    fn pow(self, exp: $exp) -> Arbi {
        crate::Pow::pow(self, exp)
    }
}

/// Requires the `num-traits` feature. Equivalent to [`arbi::Pow`](crate::Pow).
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl num_traits::Pow<$exp> for &Arbi {
    type Output = Arbi;

    #[inline]
    fn pow(self, exp: $exp) -> Arbi {
        crate::Pow::pow(self, exp)
    }
}

        )*
    };
    (via $wide:ty: $($exp:ty),*) => {
        $(

/// Requires the `num-traits` feature. Equivalent to [`arbi::Pow`](crate::Pow).
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl num_traits::Pow<$exp> for Arbi {
    type Output = Arbi;

    #[inline]
    fn pow(self, exp: $exp) -> Arbi {
        crate::Pow::pow(self, <$wide>::from(exp))
    }
}

/// Requires the `num-traits` feature. Equivalent to [`arbi::Pow`](crate::Pow).
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl num_traits::Pow<&$exp> for Arbi {
    type Output = Arbi;

    #[inline]
    fn pow(self, exp: &$exp) -> Arbi {
        crate::Pow::pow(self, <$wide>::from(*exp))
    }
}

/// Requires the `num-traits` feature. Equivalent to [`arbi::Pow`](crate::Pow).
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl num_traits::Pow<$exp> for &Arbi {
    type Output = Arbi;

    #[inline]
    fn pow(self, exp: $exp) -> Arbi {
        crate::Pow::pow(self, <$wide>::from(exp))
    }
}

/// Requires the `num-traits` feature. Equivalent to [`arbi::Pow`](crate::Pow).
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl num_traits::Pow<&$exp> for &Arbi {
    type Output = Arbi;

    #[inline]
    fn pow(self, exp: &$exp) -> Arbi {
        crate::Pow::pow(self, <$wide>::from(*exp))
    }
}

        )*
    };
}
/* impl_pow! */

impl_pow!(direct: usize, &usize, u128, &u128, Arbi, &Arbi);
impl_pow!(via usize: u8, u16);
impl_pow!(via u128: u32, u64);

/// Requires the `num-traits` feature.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl Euclid for Arbi {
    /// Equivalent to [`Arbi::div_euclid_ref()`].
    #[inline]
    fn div_euclid(&self, v: &Self) -> Self {
        self.div_euclid_ref(v)
    }

    /// Equivalent to [`Arbi::rem_euclid_ref()`].
    #[inline]
    fn rem_euclid(&self, v: &Self) -> Self {
        self.rem_euclid_ref(v)
    }

    /// Equivalent to [`Arbi::divrem_euclid_ref()`].
    #[inline]
    fn div_rem_euclid(&self, v: &Self) -> (Self, Self) {
        self.divrem_euclid_ref(v)
    }
}

/// Requires the `num-traits` feature.
///
/// `None` is returned if and only if the divisor is zero.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl CheckedEuclid for Arbi {
    fn checked_div_euclid(&self, v: &Self) -> Option<Self> {
        if Arbi::is_zero(v) {
            None
        } else {
            Some(self.div_euclid_ref(v))
        }
    }

    fn checked_rem_euclid(&self, v: &Self) -> Option<Self> {
        if Arbi::is_zero(v) {
            None
        } else {
            Some(self.rem_euclid_ref(v))
        }
    }

    fn checked_div_rem_euclid(&self, v: &Self) -> Option<(Self, Self)> {
        if Arbi::is_zero(v) {
            None
        } else {
            Some(self.divrem_euclid_ref(v))
        }
    }
}

/// Requires the `num-traits` feature.
///
/// An `Arbi` cannot overflow, so `Some` is always returned.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl CheckedAdd for Arbi {
    #[inline]
    fn checked_add(&self, v: &Self) -> Option<Self> {
        Some(self + v)
    }
}

/// Requires the `num-traits` feature.
///
/// An `Arbi` cannot overflow, so `Some` is always returned.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl CheckedSub for Arbi {
    #[inline]
    fn checked_sub(&self, v: &Self) -> Option<Self> {
        Some(self - v)
    }
}

/// Requires the `num-traits` feature.
///
/// An `Arbi` cannot overflow, so `Some` is always returned.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl CheckedMul for Arbi {
    #[inline]
    fn checked_mul(&self, v: &Self) -> Option<Self> {
        Some(self * v)
    }
}

/// Requires the `num-traits` feature.
///
/// An `Arbi` cannot overflow, so `Some` is always returned.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl CheckedNeg for Arbi {
    #[inline]
    fn checked_neg(&self) -> Option<Self> {
        Some(-self)
    }
}

/// Requires the `num-traits` feature.
///
/// `None` is returned if and only if the divisor is zero.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl CheckedDiv for Arbi {
    fn checked_div(&self, v: &Self) -> Option<Self> {
        if Arbi::is_zero(v) {
            None
        } else {
            Some(self / v)
        }
    }
}

/// Requires the `num-traits` feature.
///
/// `None` is returned if and only if the divisor is zero.
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl CheckedRem for Arbi {
    fn checked_rem(&self, v: &Self) -> Option<Self> {
        if Arbi::is_zero(v) {
            None
        } else {
            Some(self % v)
        }
    }
}

/* !impl_checked_conversions */
macro_rules! impl_checked_conversions {
    ($($method:ident -> $t:ty => $checked:ident),* $(,)?) => {
        $(
            #[inline]
            fn $method(&self) -> Option<$t> {
                self.$checked()
            }
        )*
    };
}
/* impl_checked_conversions! */

/// Requires the `num-traits` feature.
///
/// A conversion to an integer type gives `None` when the value is out of
/// range for that type. A conversion to a floating-point type always gives
/// `Some`, where a value that is too large in magnitude becomes an infinity.
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// use num_traits::ToPrimitive;
///
/// let a = Arbi::from(300);
/// assert_eq!(a.to_i64(), Some(300));
/// assert_eq!(a.to_u8(), None);
/// assert_eq!(ToPrimitive::to_f64(&a), Some(300.0));
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl ToPrimitive for Arbi {
    impl_checked_conversions!(
        to_i8 -> i8 => checked_to_i8,
        to_i16 -> i16 => checked_to_i16,
        to_i32 -> i32 => checked_to_i32,
        to_i64 -> i64 => checked_to_i64,
        to_i128 -> i128 => checked_to_i128,
        to_isize -> isize => checked_to_isize,
        to_u8 -> u8 => checked_to_u8,
        to_u16 -> u16 => checked_to_u16,
        to_u32 -> u32 => checked_to_u32,
        to_u64 -> u64 => checked_to_u64,
        to_u128 -> u128 => checked_to_u128,
        to_usize -> usize => checked_to_usize,
    );

    /// Equivalent to `Some(`[`Arbi::to_f64()`]`)`.
    #[inline]
    fn to_f64(&self) -> Option<f64> {
        Some(Arbi::to_f64(self))
    }

    /// Equivalent to `Some(`[`Arbi::to_f32()`]`)`.
    #[inline]
    fn to_f32(&self) -> Option<f32> {
        Some(Arbi::to_f32(self))
    }
}

/* !impl_infallible_conversions */
macro_rules! impl_infallible_conversions {
    ($($method:ident: $t:ty),* $(,)?) => {
        $(
            #[inline]
            fn $method(n: $t) -> Option<Self> {
                Some(Arbi::from(n))
            }
        )*
    };
}
/* impl_infallible_conversions! */

/// Requires the `num-traits` feature.
///
/// The conversions from integer types always return `Some`. The conversions
/// from floating-point types discard the fractional part, as
/// [`Arbi::from(f64)`](#impl-From<f64>-for-Arbi) does, and return `None` for
/// infinities and `NaN`.
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// use num_traits::FromPrimitive;
///
/// assert_eq!(Arbi::from_u64(u64::MAX), Some(Arbi::from(u64::MAX)));
/// assert_eq!(Arbi::from_f64(-6.5), Some(Arbi::from(-6)));
/// assert_eq!(Arbi::from_f64(f64::NAN), None);
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl FromPrimitive for Arbi {
    impl_infallible_conversions!(
        from_i8: i8,
        from_i16: i16,
        from_i32: i32,
        from_i64: i64,
        from_i128: i128,
        from_isize: isize,
        from_u8: u8,
        from_u16: u16,
        from_u32: u32,
        from_u64: u64,
        from_u128: u128,
        from_usize: usize,
    );

    fn from_f64(n: f64) -> Option<Self> {
        if n.is_finite() {
            Some(Arbi::from(n))
        } else {
            None
        }
    }

    #[inline]
    fn from_f32(n: f32) -> Option<Self> {
        Self::from_f64(f64::from(n))
    }
}

/// Requires the `num-traits` feature.
///
/// The source is converted exactly if it fits in an `i128` or a `u128`.
/// Otherwise, it goes through `f64`, which keeps only the most significant
/// bits.
///
/// If the source is infinite or `NaN`, return `None`.
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// use num_traits::NumCast;
///
/// let a: Arbi = NumCast::from(u128::MAX).unwrap();
/// assert_eq!(a, u128::MAX);
///
/// let b: Arbi = NumCast::from(-6.5_f64).unwrap();
/// assert_eq!(b, -6);
///
/// let c: Option<Arbi> = NumCast::from(f64::INFINITY);
/// assert_eq!(c, None);
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl num_traits::NumCast for Arbi {
    fn from<T: ToPrimitive>(n: T) -> Option<Self> {
        // `Arbi::from` would be ambiguous here (`From` or `NumCast`)
        if let Some(v) = n.to_i128() {
            Some(v.into())
        } else if let Some(v) = n.to_u128() {
            Some(v.into())
        } else {
            n.to_f64().and_then(Self::from_f64)
        }
    }
}

/// Requires the `num-traits` feature.
///
/// Equivalent to [`Arbi::to_be_bytes()`], [`Arbi::to_le_bytes()`], and
/// [`Arbi::to_ne_bytes()`].
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// use num_traits::ToBytes;
///
/// let a = Arbi::from(-0x90);
/// assert_eq!(ToBytes::to_le_bytes(&a), [0x70, 0xff]);
/// assert_eq!(ToBytes::to_le_bytes(&a), a.to_le_bytes());
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl ToBytes for Arbi {
    type Bytes = Vec<u8>;

    #[inline]
    fn to_be_bytes(&self) -> Vec<u8> {
        Arbi::to_be_bytes(self)
    }

    #[inline]
    fn to_le_bytes(&self) -> Vec<u8> {
        Arbi::to_le_bytes(self)
    }

    #[inline]
    fn to_ne_bytes(&self) -> Vec<u8> {
        Arbi::to_ne_bytes(self)
    }
}

/// Requires the `num-traits` feature.
///
/// Equivalent to [`Arbi::from_be_bytes()`], [`Arbi::from_le_bytes()`], and
/// [`Arbi::from_ne_bytes()`].
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// use num_traits::FromBytes;
///
/// let a = <Arbi as FromBytes>::from_le_bytes(&[0x70, 0xff]);
/// assert_eq!(a, -0x90);
/// assert_eq!(a, Arbi::from_le_bytes(&[0x70, 0xff]));
/// ```
#[cfg_attr(docsrs, doc(cfg(feature = "num-traits")))]
impl FromBytes for Arbi {
    type Bytes = [u8];

    #[inline]
    fn from_be_bytes(bytes: &[u8]) -> Self {
        Arbi::from_be_bytes(bytes)
    }

    #[inline]
    fn from_le_bytes(bytes: &[u8]) -> Self {
        Arbi::from_le_bytes(bytes)
    }

    #[inline]
    fn from_ne_bytes(bytes: &[u8]) -> Self {
        Arbi::from_ne_bytes(bytes)
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use crate::util::test::{get_seedable_rng, random_arbi, Rng};
    use alloc::vec;

    fn random_i128(rng: &mut impl Rng) -> i128 {
        rng.gen::<i128>() >> rng.gen_range(0..128)
    }

    fn random_signed(rng: &mut impl Rng, max_bits: usize) -> Arbi {
        let x = random_arbi(rng.gen_range(0..=max_bits));
        if rng.gen() {
            -x
        } else {
            x
        }
    }

    fn boundaries() -> Vec<Arbi> {
        let mut values = vec![Arbi::zero()];
        for bits in [7_u32, 8, 15, 16, 31, 32, 63, 64, 127, 128, 190] {
            let power = Arbi::one() << bits;
            for delta in -1..=1_i32 {
                let value: Arbi = &power + delta;
                values.push(-value.clone());
                values.push(value);
            }
        }
        values
    }

    // Generic code
    fn generic_factorial<T: Num + Clone>(n: u32) -> T {
        let mut acc = T::one();
        let mut k = T::one();
        for _ in 0..n {
            acc = acc * k.clone();
            k = k + T::one();
        }
        acc
    }

    fn generic_gcd<T: Num + Clone + Signed>(a: T, b: T) -> T {
        let (mut a, mut b) = (a.abs(), b.abs());
        while !b.is_zero() {
            let r = a % b.clone();
            a = b;
            b = r;
        }
        a
    }

    #[test]
    fn generic_code() {
        assert_eq!(generic_factorial::<Arbi>(0), 1);
        // 34! is the largest factorial that fits in a u128
        assert_eq!(
            generic_factorial::<Arbi>(34),
            generic_factorial::<u128>(34)
        );
        // Beyond the primitive types, against a plain product
        let mut product = Arbi::one();
        for k in 1..=60_u32 {
            product *= k;
        }
        assert_eq!(generic_factorial::<Arbi>(60), product);

        let (mut rng, _) = get_seedable_rng();
        for _ in 0..200 {
            let (a, b) = (random_i128(&mut rng), random_i128(&mut rng));
            if a == i128::MIN || b == i128::MIN {
                continue;
            }
            assert_eq!(
                generic_gcd(Arbi::from(a), Arbi::from(b)),
                generic_gcd(a, b)
            );
        }
    }

    #[test]
    fn zero_and_one() {
        assert_eq!(<Arbi as Zero>::zero(), 0);
        assert_eq!(<Arbi as ConstZero>::ZERO, 0);
        assert_eq!(<Arbi as One>::one(), 1);
        assert_eq!(<Arbi as ConstOne>::ONE, 1);

        for x in boundaries() {
            assert_eq!(Zero::is_zero(&x), x == 0, "{}", x);
            assert_eq!(One::is_one(&x), x == 1, "{}", x);

            assert_eq!(&x + <Arbi as Zero>::zero(), x);
            assert_eq!(&x * <Arbi as One>::one(), x);

            let mut y = x.clone();
            y.set_zero();
            assert_eq!(y, 0);
            assert!(!Signed::is_negative(&y));

            let mut y = x.clone();
            y.set_one();
            assert_eq!(y, 1);
            assert!(One::is_one(&y));
        }
    }

    #[test]
    fn from_str_radix() {
        for radix in 2..=36_u32 {
            for x in boundaries() {
                let s = x.to_string_radix(radix);
                assert_eq!(<Arbi as Num>::from_str_radix(&s, radix), Ok(x));
            }
        }
        assert_eq!(
            <Arbi as Num>::from_str_radix("", 10),
            Err(ParseError::Empty)
        );
        assert_eq!(
            <Arbi as Num>::from_str_radix("12z", 10),
            Err(ParseError::InvalidDigit)
        );
    }

    #[test]
    #[should_panic]
    fn from_str_radix_invalid_radix() {
        let _ = <Arbi as Num>::from_str_radix("1", 37);
    }

    #[test]
    fn signed_agrees_with_i128() {
        let (mut rng, _) = get_seedable_rng();
        let mut values = vec![0, 1, -1, i128::MAX, i128::MIN + 1];
        values.extend((0..500).map(|_| random_i128(&mut rng)));
        for &a in &values {
            let x = Arbi::from(a);
            assert_eq!(Signed::signum(&x), Signed::signum(&a));
            assert_eq!(Signed::is_positive(&x), Signed::is_positive(&a));
            assert_eq!(Signed::is_negative(&x), Signed::is_negative(&a));
            if a != i128::MIN {
                assert_eq!(Signed::abs(&x), Signed::abs(&a));
            }
            for &b in values.iter().take(20) {
                let (a, b) = (a >> 1, b >> 1);
                let (x, y) = (Arbi::from(a), Arbi::from(b));
                assert_eq!(Signed::abs_sub(&x, &y), Signed::abs_sub(&a, &b));
            }
        }

        // Beyond the primitive types, against the definitions
        for _ in 0..500 {
            let x = random_signed(&mut rng, 400);
            let y = random_signed(&mut rng, 400);

            let expected = if x > y { &x - &y } else { Arbi::zero() };
            assert_eq!(Signed::abs_sub(&x, &y), expected);
            assert_eq!(Signed::abs_sub(&x, &x), 0);

            let magnitude = if x < 0 { -&x } else { x.clone() };
            assert_eq!(Signed::abs(&x), magnitude);
            assert_eq!(&Signed::signum(&x) * &magnitude, x);
        }
    }

    #[test]
    fn pow() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..200 {
            let base = random_signed(&mut rng, 130);
            let exp: u8 = rng.gen_range(0..=40);
            let expected = crate::Pow::pow(&base, exp as usize);

            macro_rules! check {
                ($($t:ty),*) => {
                    $(
                        let e = <$t>::from(exp);
                        assert_eq!(num_traits::Pow::pow(&base, e), expected);
                        assert_eq!(num_traits::Pow::pow(&base, &e), expected);
                        assert_eq!(
                            num_traits::Pow::pow(base.clone(), e),
                            expected
                        );
                        assert_eq!(
                            num_traits::Pow::pow(base.clone(), &e),
                            expected
                        );
                    )*
                };
            }
            check!(u8, u16, u32, u64, u128, usize);

            let e = Arbi::from(exp);
            assert_eq!(num_traits::Pow::pow(&base, &e), expected);
            assert_eq!(num_traits::Pow::pow(&base, e.clone()), expected);
            assert_eq!(num_traits::Pow::pow(base.clone(), &e), expected);
            assert_eq!(num_traits::Pow::pow(base.clone(), e), expected);

            assert_eq!(num_traits::pow(base.clone(), exp as usize), expected);
        }
    }

    #[test]
    fn euclid_agrees_with_i128() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..2000 {
            let (a, b) = (random_i128(&mut rng), random_i128(&mut rng));
            let (x, y) = (Arbi::from(a), Arbi::from(b));
            if b == 0 || (a == i128::MIN && b == -1) {
                continue;
            }
            assert_eq!(Euclid::div_euclid(&x, &y), a.div_euclid(b));
            assert_eq!(Euclid::rem_euclid(&x, &y), a.rem_euclid(b));
            let (q, r) = Euclid::div_rem_euclid(&x, &y);
            assert_eq!(q, a.div_euclid(b));
            assert_eq!(r, a.rem_euclid(b));

            assert_eq!(CheckedEuclid::checked_div_euclid(&x, &y), Some(q));
            assert_eq!(CheckedEuclid::checked_rem_euclid(&x, &y), Some(r));
        }
    }

    #[test]
    fn euclid_invariants() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..500 {
            let x = random_signed(&mut rng, 400);
            let y = random_signed(&mut rng, 200);
            if y == 0 {
                continue;
            }
            // x = q * y + r, with 0 <= r < |y|
            let (q, r) = Euclid::div_rem_euclid(&x, &y);
            assert_eq!(&q * &y + &r, x);
            assert!(!Signed::is_negative(&r));
            assert!(r < Signed::abs(&y));
            assert_eq!(
                CheckedEuclid::checked_div_rem_euclid(&x, &y),
                Some((q, r))
            );
        }
    }

    #[test]
    fn checked_ops() {
        let (mut rng, _) = get_seedable_rng();
        let zero = Arbi::zero();
        for _ in 0..500 {
            let x = random_signed(&mut rng, 400);
            let y = random_signed(&mut rng, 200);

            assert_eq!(x.checked_add(&y), Some(&x + &y));
            assert_eq!(x.checked_sub(&y), Some(&x - &y));
            assert_eq!(x.checked_mul(&y), Some(&x * &y));
            assert_eq!(x.checked_neg(), Some(-&x));

            if y == 0 {
                continue;
            }
            assert_eq!(x.checked_div(&y), Some(&x / &y));
            assert_eq!(x.checked_rem(&y), Some(&x % &y));

            // Division by zero
            assert_eq!(x.checked_div(&zero), None);
            assert_eq!(x.checked_rem(&zero), None);
            assert_eq!(x.checked_div_euclid(&zero), None);
            assert_eq!(x.checked_rem_euclid(&zero), None);
            assert_eq!(x.checked_div_rem_euclid(&zero), None);
        }
        assert_eq!(zero.checked_div(&zero), None);

        // primitive overflow
        let min = Arbi::from(i128::MIN);
        assert_eq!(min.checked_neg(), Some(Arbi::one() << 127_u32));
        assert_eq!(
            min.checked_div(&Arbi::neg_one()),
            Some(Arbi::one() << 127_u32)
        );
        assert_eq!(min.checked_rem(&Arbi::neg_one()), Some(Arbi::zero()));
    }

    #[test]
    fn to_primitive_integers() {
        let (mut rng, _) = get_seedable_rng();
        let mut values = boundaries();
        values.extend((0..500).map(|_| random_signed(&mut rng, 140)));

        for x in &values {
            macro_rules! check {
                ($($method:ident: $t:ty),*) => {
                    $(
                        let expected = if *x >= <$t>::MIN && *x <= <$t>::MAX {
                            Some(<$t>::try_from(x.wrapping_to_i128())
                                .unwrap_or_else(|_| x.wrapping_to_u128() as $t))
                        } else {
                            None
                        };
                        assert_eq!(ToPrimitive::$method(x), expected, "{}", x);
                        if let Some(v) = expected {
                            assert_eq!(Arbi::from(v), *x);
                        }
                    )*
                };
            }
            check!(
                to_i8: i8, to_i16: i16, to_i32: i32, to_i64: i64,
                to_i128: i128, to_isize: isize, to_u8: u8, to_u16: u16,
                to_u32: u32, to_u64: u64, to_u128: u128, to_usize: usize
            );
        }
    }

    #[test]
    fn to_primitive_floats() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..500 {
            let x = random_signed(&mut rng, 1200);
            assert_eq!(ToPrimitive::to_f64(&x), Some(Arbi::to_f64(&x)));
            assert_eq!(ToPrimitive::to_f32(&x), Some(Arbi::to_f32(&x)));

            let v = random_i128(&mut rng);
            let x = Arbi::from(v);
            assert_eq!(ToPrimitive::to_f64(&x), ToPrimitive::to_f64(&v));
            assert_eq!(ToPrimitive::to_f32(&x), ToPrimitive::to_f32(&v));
        }
        // Exactly representable
        for v in [0_i64, 1, -1, 1 << 23, -(1 << 24), 7654321] {
            let x = Arbi::from(v);
            assert_eq!(ToPrimitive::to_f32(&x), Some(v as f32));
            assert_eq!(ToPrimitive::to_f64(&x), Some(v as f64));
        }

        // Overflow -> infinity
        let huge = Arbi::one() << 2000_u32;
        assert_eq!(ToPrimitive::to_f64(&huge), Some(f64::INFINITY));
        assert_eq!(ToPrimitive::to_f32(&huge), Some(f32::INFINITY));
        let neg: Arbi = -huge;
        assert_eq!(ToPrimitive::to_f64(&neg), Some(f64::NEG_INFINITY));
        assert_eq!(ToPrimitive::to_f32(&neg), Some(f32::NEG_INFINITY));

        // Fits in f64 but not f32
        let x = Arbi::from(f64::MAX);
        assert_eq!(ToPrimitive::to_f64(&x), Some(f64::MAX));
        assert_eq!(ToPrimitive::to_f32(&x), Some(f32::INFINITY));
    }

    #[test]
    fn from_primitive() {
        macro_rules! check {
            ($($method:ident: $t:ty),*) => {
                $(
                    for v in [<$t>::MIN, 0, 1, <$t>::MAX] {
                        let x = <Arbi as FromPrimitive>::$method(v).unwrap();
                        assert_eq!(x, v);
                    }
                )*
            };
        }
        check!(
            from_i8: i8, from_i16: i16, from_i32: i32, from_i64: i64,
            from_i128: i128, from_isize: isize, from_u8: u8, from_u16: u16,
            from_u32: u32, from_u64: u64, from_u128: u128, from_usize: usize
        );

        for (f, expected) in [
            (0.0_f64, 0_i64),
            (-0.0, 0),
            (0.75, 0),
            (-0.75, 0),
            (6.5, 6),
            (-6.5, -6),
            (9007199254740992.0, 9007199254740992),
        ] {
            assert_eq!(Arbi::from_f64(f), Some(Arbi::from(expected)));
            assert_eq!(
                Arbi::from_f32(f as f32),
                Some(Arbi::from(f64::from(f as f32)))
            );
        }
        assert_eq!(Arbi::from_f64(3e200), Some(Arbi::from(3e200)));
        assert_eq!(Arbi::from_f32(f32::MAX), Some(Arbi::from(f32::MAX as f64)));

        for f in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert_eq!(Arbi::from_f64(f), None);
            assert_eq!(Arbi::from_f32(f as f32), None);
        }
    }

    #[test]
    fn num_cast() {
        fn cast<T: ToPrimitive>(n: T) -> Option<Arbi> {
            <Arbi as num_traits::NumCast>::from(n)
        }

        assert_eq!(cast(i128::MIN), Some(Arbi::from(i128::MIN)));
        assert_eq!(cast(u128::MAX), Some(Arbi::from(u128::MAX)));
        assert_eq!(cast(-7_i8), Some(Arbi::from(-7)));
        assert_eq!(cast(6.5_f32), Some(Arbi::from(6)));
        assert_eq!(cast(-6.5_f64), Some(Arbi::from(-6)));
        assert_eq!(cast(3e200_f64), Some(Arbi::from(3e200)));
        assert_eq!(cast(-3e200_f64), Some(Arbi::from(-3e200)));
        assert_eq!(cast(f64::NAN), None);
        assert_eq!(cast(f32::INFINITY), None);

        for x in boundaries() {
            if x.size_bits() <= 127 {
                assert_eq!(cast(x.clone()), Some(x));
            }
        }
        let x = Arbi::one() << 190_u32;
        assert_eq!(cast(x.clone()), Some(x));
        let huge = Arbi::one() << 2000_u32;
        assert_eq!(cast(huge), None);

        assert_eq!(num_traits::cast::<Arbi, u8>(Arbi::from(255)), Some(255));
        assert_eq!(num_traits::cast::<Arbi, u8>(Arbi::from(256)), None);
        assert_eq!(num_traits::cast::<Arbi, f64>(Arbi::from(-3)), Some(-3.0));
    }

    #[test]
    fn bytes_are_twos_complement() {
        fn le<T: ToBytes>(x: &T) -> Vec<u8> {
            x.to_le_bytes().as_ref().to_vec()
        }
        fn be<T: ToBytes>(x: &T) -> Vec<u8> {
            x.to_be_bytes().as_ref().to_vec()
        }
        fn ne<T: ToBytes>(x: &T) -> Vec<u8> {
            x.to_ne_bytes().as_ref().to_vec()
        }

        let (mut rng, _) = get_seedable_rng();
        let mut values = vec![0, 1, -1, i128::MIN, i128::MAX];
        values.extend((0..1000).map(|_| random_i128(&mut rng)));
        for v in values {
            let x = Arbi::from(v);
            let fill = if v < 0 { 0xff } else { 0x00 };

            let mut bytes = le(&x);
            assert_eq!(bytes, x.to_le_bytes());
            bytes.resize(16, fill);
            assert_eq!(bytes, le(&v));

            let bytes = be(&x);
            assert_eq!(bytes, x.to_be_bytes());
            let mut extended = vec![fill; 16 - bytes.len()];
            extended.extend_from_slice(&bytes);
            assert_eq!(extended, be(&v));

            assert_eq!(ne(&x), x.to_ne_bytes());

            assert_eq!(<Arbi as FromBytes>::from_le_bytes(&le(&v)), x);
            assert_eq!(<Arbi as FromBytes>::from_be_bytes(&be(&v)), x);
            assert_eq!(<Arbi as FromBytes>::from_ne_bytes(&ne(&v)), x);
        }
    }

    #[test]
    fn bytes_round_trip() {
        let (mut rng, _) = get_seedable_rng();
        let mut values = boundaries();
        values.extend((0..500).map(|_| random_signed(&mut rng, 500)));
        for x in values {
            let le = ToBytes::to_le_bytes(&x);
            let be = ToBytes::to_be_bytes(&x);
            let ne = ToBytes::to_ne_bytes(&x);
            assert_eq!(<Arbi as FromBytes>::from_le_bytes(&le), x);
            assert_eq!(<Arbi as FromBytes>::from_be_bytes(&be), x);
            assert_eq!(<Arbi as FromBytes>::from_ne_bytes(&ne), x);
        }
        assert_eq!(<Arbi as FromBytes>::from_le_bytes(&[]), 0);
        assert_eq!(<Arbi as FromBytes>::from_be_bytes(&[]), 0);
    }

    #[test]
    fn bytes_agree_with_inherent_methods() {
        for x in boundaries() {
            assert_eq!(x.to_le_bytes(), ToBytes::to_le_bytes(&x));
            assert_eq!(x.to_be_bytes(), ToBytes::to_be_bytes(&x));
            assert_eq!(x.to_ne_bytes(), ToBytes::to_ne_bytes(&x));
        }
        let x = Arbi::from(-0x90);
        assert_eq!(x.to_le_bytes(), [0x70, 0xff]);
        assert_eq!(Arbi::from_le_bytes(&[0x70, 0xff]), -0x90);
        assert_eq!(<Arbi as FromBytes>::from_le_bytes(&[0x70, 0xff]), -0x90);
    }
}
