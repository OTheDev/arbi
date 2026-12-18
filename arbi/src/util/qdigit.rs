use crate::comparisons_integral::CompareWith;
use crate::uints::UnsignedUtilities;
use crate::{Arbi, Digit};
use crate::{QDigit, SQDigit};
use alloy_primitives::{I256, U256};
use core::cmp::Ordering;
use core::ops::Shr;
use rand::Rng;

#[cfg(not(target_pointer_width = "64"))]
use crate::util::test::{get_uniform_die, Distribution, Uniform};

// TODO: technically this code can be used for impl UnsignedUtilities for X,
// where X is any unsigned type. Evaluate performance for more maintainable
// code.
impl UnsignedUtilities for U256 {
    fn uaddc(r: &mut Self, a: Self, b: Self, carry: &mut u8) {
        let temp = a.wrapping_add(Self::from(*carry));
        *r = b.wrapping_add(temp);
        *carry = if *r < b || temp < a { 1 } else { 0 };
    }

    fn usubb(r: &mut Self, a: Self, b: Self, borrow: &mut u8) {
        let temp = a.wrapping_sub(b);
        *r = temp.wrapping_sub(Self::from(*borrow));
        *borrow = if *r > temp || temp > a { 1 } else { 0 };
    }

    fn uadd_overflow(r: &mut Self, a: Self, b: Self) -> bool {
        *r = a.wrapping_add(b);
        *r < a
    }

    fn usub_overflow(r: &mut Self, a: Self, b: Self) -> bool {
        *r = a.wrapping_sub(b);
        a < b
    }

    fn umul_overflow(r: &mut Self, a: Self, b: Self) -> bool {
        *r = a.wrapping_mul(b);
        a != Self::from(0u8) && *r / a != b
    }

    fn bit_length(number: Self) -> u32 {
        if number == Self::from(0u8) {
            1
        } else {
            Self::BITS as u32 - number.leading_zeros() as u32
        }
    }

    fn clz(v: Self) -> u32 {
        v.leading_zeros() as u32
    }

    fn ilog2_(v: Self) -> u32 {
        if v <= Self::from(0u8) {
            panic!("ilog2_(): value must be positive: {}", v)
        }
        Self::bit_length(v) - 1
    }

    fn ilog_(v: Self, base: u32) -> u32 {
        let base = Self::from(base as u8);
        if v < Self::from(1u8) || base < Self::from(2u8) {
            panic!(
                "ilog_(): value ({}) must be positive and base ({}) >= 2",
                v, base
            );
        }
        let mut ret = 0;
        let mut cur = v;
        while cur >= base {
            cur /= base;
            ret += 1;
        }
        ret
    }

    fn ilog10_(v: Self) -> u32 {
        Self::ilog_(v, 10)
    }

    fn has_double_exact(value: Self) -> bool {
        const DBL_MAX_INT: u64 = 0x20000000000000; // 2 ** 53
        if Self::BITS as u32 >= u64::BITS {
            value <= Self::try_from(DBL_MAX_INT).unwrap()
        } else {
            u64::try_from(value).unwrap() <= DBL_MAX_INT
        }
    }

    fn div_ceil_(x: Self, y: Self) -> Self {
        if x == Self::from(0u8) {
            Self::from(0u8)
        } else {
            Self::from(1u8) + (x - Self::from(1u8)) / y
        }
    }

    fn isqrt_(self) -> Self {
        let x = self;
        let mut l = Self::from(0u8);
        let mut r = x;
        let mut result = Self::from(0u8);
        while l <= r {
            let m = l + (r - l) / Self::from(2u8);
            let (square, overflow) = m.overflowing_mul(m);
            if !overflow && square <= x {
                result = m;
                l = m + Self::from(1u8);
            } else {
                r = m - Self::from(1u8);
            }
        }
        result
    }
}

impl From<U256> for Arbi {
    fn from(value: U256) -> Self {
        type UnsignedT = U256;

        let mut uvalue: UnsignedT;
        let mut x = Arbi::zero();
        if value.is_zero() {
            return x;
        } else {
            uvalue = value;
            x.set_negative(false);
        }

        let mut size = 1;
        let mut temp: UnsignedT = uvalue;

        loop {
            temp = temp.shr(Digit::BITS);
            if temp.is_zero() {
                break;
            }
            size += 1;
        }

        x.vec.resize(size, 0);

        let mut i = 0;
        while !uvalue.is_zero() {
            x.vec[i] = uvalue.as_limbs()[0] as Digit;
            uvalue = uvalue.shr(Digit::BITS);
            i += 1;
        }

        x
    }
}

impl From<&U256> for Arbi {
    fn from(value: &U256) -> Self {
        Arbi::from(*value)
    }
}

impl From<I256> for Arbi {
    fn from(value: I256) -> Self {
        type UnsignedT = U256;

        let mut uvalue: UnsignedT;
        let mut x = Arbi::zero();
        if value.is_zero() {
            return x;
        } else if value.is_negative() {
            // uvalue =
            //     UnsignedT::ZERO.wrapping_sub(UnsignedT::wrapping_from(value));
            // FIX as wrapping_from() not available in 0.5
            let bytes: [u8; 32] = value.to_le_bytes();
            uvalue = U256::from_le_bytes(bytes);
            uvalue = U256::ZERO.wrapping_sub(uvalue);

            x.set_negative(true);
        } else {
            // uvalue = UnsignedT::wrapping_from(value);
            // FIX as wrapping_from() not available in 0.5
            let bytes: [u8; 32] = value.to_le_bytes();
            uvalue = U256::from_le_bytes(bytes);

            x.set_negative(false);
        }

        let mut size = 1;
        let mut temp: UnsignedT = uvalue;

        loop {
            temp = temp.shr(Digit::BITS);
            if temp.is_zero() {
                break;
            }
            size += 1;
        }

        x.vec.resize(size, 0);

        let mut i = 0;
        while !uvalue.is_zero() {
            x.vec[i] = uvalue.as_limbs()[0] as Digit;
            uvalue = uvalue.shr(Digit::BITS);
            i += 1;
        }

        x
    }
}

impl From<&I256> for Arbi {
    fn from(value: &I256) -> Self {
        Arbi::from(*value)
    }
}

// For U256. TODO: not ideal
#[cfg(target_pointer_width = "64")]
pub(crate) fn get_uniform_u256_die<R: Rng>(
    min_inclusive: U256,
    max_inclusive: U256,
    rng: &mut R,
) -> U256 {
    if min_inclusive == max_inclusive {
        return min_inclusive;
    }

    let range = max_inclusive - min_inclusive;

    if range == U256::MAX {
        let mut bytes = [0u8; 32];
        rng.fill_bytes(&mut bytes);
        return U256::from_be_bytes(bytes);
    }

    let range_plus_one = range + U256::from(1);

    loop {
        // Random U256
        let mut bytes = [0u8; 32];
        rng.fill_bytes(&mut bytes);
        let candidate = U256::from_be_bytes(bytes);

        // Rejection sampling
        let multiplier = U256::MAX / range_plus_one;
        let limit = multiplier * range_plus_one;

        if candidate < limit {
            let result = candidate % range_plus_one;
            return min_inclusive + result;
        }
    }
}

// For I256. TODO: not ideal
#[cfg(target_pointer_width = "64")]
pub(crate) fn get_uniform_i256_die<R: Rng>(
    min_inclusive: I256,
    max_inclusive: I256,
    rng: &mut R,
) -> I256 {
    if min_inclusive == max_inclusive {
        return min_inclusive;
    }
    let min_u256 = min_inclusive.into_raw().wrapping_add(I256::MIN.into_raw());
    let max_u256 = max_inclusive.into_raw().wrapping_add(I256::MIN.into_raw());
    let result_u256 = get_uniform_u256_die(min_u256, max_u256, rng);
    let result_raw = result_u256.wrapping_sub(I256::MIN.into_raw());
    I256::from_raw(result_raw)
}

#[cfg(target_pointer_width = "64")]
pub struct U256Uniform {
    min: U256,
    max: U256,
}

#[cfg(target_pointer_width = "64")]
impl U256Uniform {
    pub fn new(min: U256, max: U256) -> Self {
        Self { min, max }
    }

    pub fn sample<R: Rng>(&self, rng: &mut R) -> U256 {
        get_uniform_u256_die(self.min, self.max, rng)
    }
}

#[cfg(target_pointer_width = "64")]
pub struct I256Uniform {
    min: I256,
    max: I256,
}

#[cfg(target_pointer_width = "64")]
impl I256Uniform {
    pub fn new(min: I256, max: I256) -> Self {
        Self { min, max }
    }

    pub fn sample<R: Rng>(&self, rng: &mut R) -> I256 {
        get_uniform_i256_die(self.min, self.max, rng)
    }
}

pub struct QDigitUniform {
    #[cfg(not(target_pointer_width = "64"))]
    inner: Uniform<QDigit>,
    #[cfg(target_pointer_width = "64")]
    inner: U256Uniform,
}

impl QDigitUniform {
    pub fn new(min_inclusive: QDigit, max_inclusive: QDigit) -> Self {
        Self {
            #[cfg(not(target_pointer_width = "64"))]
            inner: get_uniform_die(min_inclusive, max_inclusive),
            #[cfg(target_pointer_width = "64")]
            inner: U256Uniform::new(min_inclusive, max_inclusive),
        }
    }

    pub fn sample<R: Rng>(&self, rng: &mut R) -> QDigit {
        self.inner.sample(rng)
    }
}

pub(crate) fn get_uniform_qdigit_die(
    min_inclusive: QDigit,
    max_inclusive: QDigit,
) -> QDigitUniform {
    QDigitUniform::new(min_inclusive, max_inclusive)
}

pub struct SQDigitUniform {
    #[cfg(not(target_pointer_width = "64"))]
    inner: Uniform<SQDigit>,
    #[cfg(target_pointer_width = "64")]
    inner: I256Uniform,
}

impl SQDigitUniform {
    pub fn new(min_inclusive: SQDigit, max_inclusive: SQDigit) -> Self {
        Self {
            #[cfg(not(target_pointer_width = "64"))]
            inner: get_uniform_die(min_inclusive, max_inclusive),
            #[cfg(target_pointer_width = "64")]
            inner: I256Uniform::new(min_inclusive, max_inclusive),
        }
    }

    pub fn sample<R: Rng>(&self, rng: &mut R) -> SQDigit {
        self.inner.sample(rng)
    }
}

pub(crate) fn get_uniform_sqdigit_die(
    min_inclusive: SQDigit,
    max_inclusive: SQDigit,
) -> SQDigitUniform {
    SQDigitUniform::new(min_inclusive, max_inclusive)
}

/* Comparisons with Arbi */

/* !impl_cmp */
macro_rules! impl_cmp {
    ($($signed:ty => $unsigned:ty),*) => {
        $(

impl CompareWith<$signed> for Arbi {
    fn cmp_with(&self, b: $signed) -> Ordering {
        let a = self;

        // Unsigned integer type with same width as input type for `b`
        type UnsignedT = $unsigned;

        if b == <$signed>::ZERO {
            if a.size() == 0 {
                return Ordering::Equal; // a
            }
            return if a.is_negative() {
                Ordering::Less
            } else {
                Ordering::Greater
            }; // b
        }

        #[allow(unused_comparisons)]
        let b_negative = b < <$signed>::ZERO;
        let unsigned_b: UnsignedT = if b_negative {
            // UnsignedT::ZERO.wrapping_sub(UnsignedT::wrapping_from(b))

            // FIX as wrapping_from() not available in 0.5
            let bytes: [u8; 32] = b.to_be_bytes();
            let temp = UnsignedT::from_be_bytes(bytes);
            UnsignedT::ZERO.wrapping_sub(temp)
        } else {
            // UnsignedT::wrapping_from(b)

            // FIX as wrapping_from() not available in 0.5
            let bytes: [u8; 32] = b.to_be_bytes();
            UnsignedT::from_be_bytes(bytes)
        };

        if a.is_negative() && !b_negative {
            return Ordering::Less; // c
        }
        if !a.is_negative() && b_negative {
            return Ordering::Greater; // d
        }

        let mut n_b_digits: usize = 0;
        if UnsignedT::BITS as u32 <= Digit::BITS {
            n_b_digits = if unsigned_b != UnsignedT::from(0u8) { 1 } else { 0 };
        } else {
            let mut temp_b: UnsignedT = unsigned_b;
            while temp_b != UnsignedT::from(0u8) {
                // temp_b >>= Digit::BITS;
                temp_b = temp_b.shr(Digit::BITS); // For MSRV
                n_b_digits += 1;
            }
        }

        let a_size: usize = a.size();
        if a_size < n_b_digits {
            return if a.is_negative() {
                Ordering::Greater
            } else {
                Ordering::Less
            }; // e
        }

        if a_size > n_b_digits {
            return if a.is_negative() {
                Ordering::Less
            } else {
                Ordering::Greater
            }; // f
        }

        for i in (0..n_b_digits).rev() {
            let a_digit: Digit = a.vec[i];
            let b_digit: Digit =
                ((unsigned_b >> (Digit::BITS as usize * i)) & UnsignedT::from(u64::MAX)).try_into().unwrap();

            if a_digit < b_digit {
                return if a.is_negative() {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }; // g
            }
            if a_digit > b_digit {
                return if a.is_negative() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }; // h
            }
        }
        Ordering::Equal // i
    }
}

impl PartialEq<$signed> for Arbi {
    fn eq(&self, other: &$signed) -> bool {
        self.cmp_with(*other) == Ordering::Equal
    }
}

impl PartialOrd<$signed> for Arbi {
    fn partial_cmp(&self, other: &$signed) -> Option<Ordering> {
        Some(self.cmp_with(*other))
    }
}

impl PartialEq<Arbi> for $signed {
    fn eq(&self, other: &Arbi) -> bool {
        other.cmp_with(*self) == Ordering::Equal
    }
}

impl PartialOrd<Arbi> for $signed {
    fn partial_cmp(&self, other: &Arbi) -> Option<Ordering> {
        Some(other.cmp_with(*self).reverse())
    }
}

impl PartialEq<$signed> for &Arbi {
    fn eq(&self, other: &$signed) -> bool {
        self.cmp_with(*other) == Ordering::Equal
    }
}

impl PartialOrd<$signed> for &Arbi {
    fn partial_cmp(&self, other: &$signed) -> Option<Ordering> {
        Some(self.cmp_with(*other))
    }
}

impl PartialEq<$signed> for &mut Arbi {
    fn eq(&self, other: &$signed) -> bool {
        self.cmp_with(*other) == Ordering::Equal
    }
}

impl PartialOrd<$signed> for &mut Arbi {
    fn partial_cmp(&self, other: &$signed) -> Option<Ordering> {
        Some(self.cmp_with(*other))
    }
}

        )*
    }
}
/* impl_cmp! */

impl_cmp!(
    U256 => U256,
    I256 => U256
);

#[cfg(test)]
mod tests {
    use super::*;

    fn u(value: u128) -> U256 {
        U256::from(value)
    }

    fn i(value: i128) -> I256 {
        let magnitude = I256::from_raw(u(value.unsigned_abs()));
        if value < 0 {
            -magnitude
        } else {
            magnitude
        }
    }

    fn pow2(exponent: usize) -> U256 {
        u(1) << exponent
    }

    #[test]
    fn u256_carry_and_overflow_helpers() {
        let (zero, max) = (U256::ZERO, U256::MAX);
        let mut r = zero;

        let mut carry = 1;
        U256::uaddc(&mut r, max, zero, &mut carry);
        assert_eq!((r, carry), (zero, 1));
        U256::uaddc(&mut r, u(5), u(7), &mut carry);
        assert_eq!((r, carry), (u(13), 0));
        U256::uaddc(&mut r, max, u(1), &mut carry);
        assert_eq!((r, carry), (zero, 1));

        let mut borrow = 1;
        U256::usubb(&mut r, zero, zero, &mut borrow);
        assert_eq!((r, borrow), (max, 1));
        U256::usubb(&mut r, u(7), u(5), &mut borrow);
        assert_eq!((r, borrow), (u(1), 0));
        borrow = 1;
        U256::usubb(&mut r, u(5), u(5), &mut borrow);
        assert_eq!((r, borrow), (max, 1));
        borrow = 0;
        U256::usubb(&mut r, u(5), u(7), &mut borrow);
        assert_eq!((r, borrow), (max - u(1), 1));

        assert!(U256::uadd_overflow(&mut r, max, u(2)));
        assert_eq!(r, u(1));
        assert!(!U256::uadd_overflow(&mut r, u(5), u(7)));
        assert_eq!(r, u(12));

        assert!(U256::usub_overflow(&mut r, u(5), u(7)));
        assert_eq!(r, max - u(1));
        assert!(!U256::usub_overflow(&mut r, u(7), u(5)));
        assert_eq!(r, u(2));

        assert!(U256::umul_overflow(&mut r, max, u(2)));
        assert_eq!(r, max - u(1));
        assert!(!U256::umul_overflow(&mut r, zero, u(5)));
        assert_eq!(r, zero);
        // (2^128 - 1)^2 = 2^256 - 2^129 + 1
        assert!(!U256::umul_overflow(&mut r, u(u128::MAX), u(u128::MAX)));
        assert_eq!(r, max - pow2(129) + u(2));
    }

    #[test]
    fn u256_bit_and_log_helpers() {
        assert_eq!(U256::bit_length(U256::ZERO), 1);
        assert_eq!(U256::bit_length(u(1)), 1);
        assert_eq!(U256::bit_length(pow2(200)), 201);
        assert_eq!(U256::clz(u(1)), 255);
        assert_eq!(U256::clz(pow2(200)), 55);
        assert_eq!(U256::clz(U256::MAX), 0);
        assert_eq!(U256::ilog2_(pow2(200) + u(1)), 200);
        assert_eq!(U256::ilog_(u(35), 6), 1);
        assert_eq!(U256::ilog_(u(36), 6), 2);
        assert_eq!(U256::ilog10_(u(10u128.pow(30) - 1)), 29);
        assert_eq!(U256::ilog10_(u(10u128.pow(30))), 30);

        let dbl_max_int = u(1 << 53);
        assert!(U256::has_double_exact(U256::ZERO));
        assert!(U256::has_double_exact(dbl_max_int));
        assert!(!U256::has_double_exact(dbl_max_int + u(1)));
        assert!(!U256::has_double_exact(U256::MAX));

        assert_eq!(U256::div_ceil_(U256::ZERO, u(5)), U256::ZERO);
        assert_eq!(U256::div_ceil_(u(10), u(5)), u(2));
        assert_eq!(U256::div_ceil_(u(11), u(5)), u(3));
        assert_eq!(U256::div_ceil_(U256::MAX, pow2(255)), u(2));
    }

    #[test]
    #[should_panic(expected = "value must be positive")]
    fn u256_ilog2_of_zero_panics() {
        U256::ilog2_(U256::ZERO);
    }

    #[test]
    #[should_panic(expected = "must be positive and base")]
    fn u256_ilog_of_zero_panics() {
        U256::ilog_(U256::ZERO, 10);
    }

    #[test]
    #[should_panic(expected = "must be positive and base")]
    fn u256_ilog_with_base_one_panics() {
        U256::ilog_(u(5), 1);
    }

    #[test]
    fn from_zero_and_from_references() {
        assert_eq!(Arbi::from(U256::ZERO), Arbi::zero());
        assert_eq!(Arbi::from(I256::ZERO), Arbi::zero());
        assert_eq!(Arbi::from(&U256::ZERO), 0);
        assert_eq!(Arbi::from(&I256::ZERO), 0);
        assert_eq!(Arbi::from(&u(u128::MAX)), u128::MAX);
        assert_eq!(Arbi::from(&i(i128::MIN)), i128::MIN);
        assert_eq!(Arbi::from(&pow2(200)), Arbi::one() << 200u32);
        assert_eq!(
            Arbi::from(&-I256::from_raw(pow2(200))),
            -(Arbi::one() << 200u32)
        );
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn uniform_dice_stay_in_range() {
        let (mut rng, _) = crate::util::test::get_seedable_rng();

        let x = pow2(200) + u(7);
        assert_eq!(get_uniform_u256_die(x, x, &mut rng), x);
        let y = -I256::from_raw(x);
        assert_eq!(get_uniform_i256_die(y, y, &mut rng), y);

        // About half of the candidates are rejected with this range.
        let (min, max) = (u(3), pow2(255) + u(3));
        for _ in 0..256 {
            let sample = get_uniform_u256_die(min, max, &mut rng);
            assert!(min <= sample && sample <= max);
        }
        let (min, max) = (i(-5), i(5));
        for _ in 0..256 {
            let sample = get_uniform_i256_die(min, max, &mut rng);
            assert!(min <= sample && sample <= max);
        }
    }

    #[test]
    fn compare_with_256_bit_integers() {
        let big = Arbi::one() << 300u32;
        let neg_big = -(Arbi::one() << 300u32);
        let (three, five) = (Arbi::from(3), Arbi::from(5));
        let (neg_three, neg_five) = (Arbi::from(-3), Arbi::from(-5));
        let neg_pow2_200 = -I256::from_raw(pow2(200));

        // Zero operand
        assert_eq!(Arbi::zero().cmp_with(U256::ZERO), Ordering::Equal);
        assert_eq!(Arbi::zero().cmp_with(I256::ZERO), Ordering::Equal);
        assert_eq!(five.cmp_with(U256::ZERO), Ordering::Greater);
        assert_eq!(five.cmp_with(I256::ZERO), Ordering::Greater);
        assert_eq!(neg_five.cmp_with(U256::ZERO), Ordering::Less);
        assert_eq!(neg_five.cmp_with(I256::ZERO), Ordering::Less);

        // Different signs
        assert_eq!(neg_five.cmp_with(u(3)), Ordering::Less);
        assert_eq!(neg_big.cmp_with(i(3)), Ordering::Less);
        assert_eq!(five.cmp_with(i(-3)), Ordering::Greater);
        assert_eq!(three.cmp_with(neg_pow2_200), Ordering::Greater);

        // Same sign, different number of digits
        assert_eq!(five.cmp_with(pow2(200)), Ordering::Less);
        assert_eq!(neg_five.cmp_with(neg_pow2_200), Ordering::Greater);
        assert_eq!(big.cmp_with(u(1)), Ordering::Greater);
        assert_eq!(big.cmp_with(U256::MAX), Ordering::Greater);
        assert_eq!(neg_big.cmp_with(i(-1)), Ordering::Less);
        assert_eq!(neg_big.cmp_with(I256::MIN), Ordering::Less);

        // Same sign, same number of digits
        assert_eq!(three.cmp_with(u(5)), Ordering::Less);
        assert_eq!(three.cmp_with(i(5)), Ordering::Less);
        assert_eq!(five.cmp_with(u(3)), Ordering::Greater);
        assert_eq!(five.cmp_with(i(3)), Ordering::Greater);
        assert_eq!(neg_three.cmp_with(i(-5)), Ordering::Greater);
        assert_eq!(neg_five.cmp_with(i(-3)), Ordering::Less);
        assert_eq!(five.cmp_with(u(5)), Ordering::Equal);
        assert_eq!(neg_five.cmp_with(i(-5)), Ordering::Equal);
    }

    #[test]
    #[allow(clippy::op_ref)]
    fn comparison_operators_with_256_bit_integers() {
        macro_rules! check {
            ($less:expr, $equal:expr, $greater:expr) => {{
                let mut a = Arbi::from(5);

                assert!(a == $equal && a != $less && a != $greater);
                assert!(a > $less && a >= $equal && a < $greater);
                assert_eq!(a.partial_cmp(&$less), Some(Ordering::Greater));

                assert!($equal == a && $less != a && $greater != a);
                assert!($less < a && $equal <= a && $greater > a);
                assert_eq!($less.partial_cmp(&a), Some(Ordering::Less));

                assert!(&a == $equal && &a != $less);
                assert!(&a > $less && &a <= $equal && &a < $greater);

                assert!(&mut a == $equal && &mut a != $greater);
                assert!(&mut a > $less && &mut a >= $equal);
                assert!(&mut a < $greater);
            }};
        }
        check!(u(3), u(5), pow2(200));
        check!(-I256::from_raw(pow2(200)), i(5), i(7));
    }
}
