#![doc = include_str!("../README.md")]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![forbid(unsafe_code)]
#![warn(missing_docs)]
#![cfg_attr(not(feature = "std"), no_std)]
#![cfg_attr(feature = "nightly", feature(test))]
extern crate alloc;
#[cfg(all(feature = "nightly", test))]
extern crate test;

use alloc::vec::Vec;
use digits::Digits;

mod assign;
mod assign_double;
mod assign_integral;
mod assign_string;
pub mod base;
mod bits;
mod builtin_int_methods;
mod capacity;
mod comparisons;
mod comparisons_double;
mod comparisons_integral;
mod digits;
mod division;
// TODO: fix overindented
#[allow(unknown_lints)]
#[allow(clippy::doc_lazy_continuation)]
#[allow(clippy::doc_overindented_list_items)]
pub mod docs;
mod exponentiation;
mod fits;
mod fmt;
mod from_bool;
mod from_double;
mod from_integral;
mod from_string;
mod gcd;
mod hash;
mod invert;
mod is_odd_is_even;
mod is_signed;
mod is_zero;
mod left_shift;
mod literal;
mod macros;
mod modular;
mod modulus;
mod negate;
mod new;
#[cfg(feature = "num-traits")]
mod num_traits_impls;
mod ops;
mod powmod;
mod random;
mod right_shift;
#[cfg(feature = "serde")]
mod serde_impls;
mod sign;
mod size;
mod sum_product;
mod to_double;
mod to_integral;
mod to_string;
mod to_twos_complement;
mod try_from;
mod uints;
mod unary_ops;
mod util;
mod zero_and_one;
#[cfg(feature = "zeroize")]
mod zeroize_impls;

/// Impl. details of [`arbi!`] macro. Not part of public API.
#[doc(hidden)]
pub mod __private {
    pub use crate::literal::{capacity, parse, Literal};
}

pub use assign::Assign;
pub use base::{Base, BaseError};
pub use exponentiation::Pow; // No PowAssign implementations yet
pub use fits::Fits;
pub use from_string::ParseError;
pub use modulus::{Modulus, Residue};
#[cfg(feature = "rand_0_10")]
#[cfg_attr(docsrs, doc(cfg(feature = "rand_0_10")))]
pub use random::rand_0_10;
#[cfg(feature = "rand_0_8")]
#[cfg_attr(docsrs, doc(cfg(feature = "rand_0_8")))]
pub use random::rand_0_8;
#[cfg(feature = "rand_0_9")]
#[cfg_attr(docsrs, doc(cfg(feature = "rand_0_9")))]
pub use random::rand_0_9;
pub use try_from::TryFromArbiError;

/// Unsigned integer type representing a base-[`Arbi::BASE`] digit.
#[cfg(target_pointer_width = "64")]
pub type Digit = u64;
/// Unsigned integer type representing a base-[`Arbi::BASE`] digit.
#[cfg(not(target_pointer_width = "64"))]
pub type Digit = u32;

/// Unsigned integer type used for counts of bits.
///
/// # Note
/// A [`Vec`] has maximum capacity of `isize::MAX` in bytes. The unsigned
/// integer type used to count bits must have width greater than `usize` in
/// order to represent the theoretical number of bits that can be used at
/// maximum capacity. Currently, a `u128` is used, which should accomodate most
/// systems today. A custom unsigned integer type might be created in the future
/// for future-proofing.
pub type BitCount = u128;

#[allow(dead_code)]
#[cfg(target_pointer_width = "64")]
type SDigit = i64;
#[allow(dead_code)]
#[cfg(not(target_pointer_width = "64"))]
type SDigit = i32;

#[cfg(target_pointer_width = "64")]
type DDigit = u128;
#[cfg(not(target_pointer_width = "64"))]
type DDigit = u64;

#[allow(dead_code)]
#[cfg(target_pointer_width = "64")]
type SDDigit = i128;
#[allow(dead_code)]
#[cfg(not(target_pointer_width = "64"))]
type SDDigit = i64;

/* Only used for tests */
#[cfg(test)]
#[cfg(target_pointer_width = "64")]
type QDigit = alloy_primitives::U256;
#[cfg(test)]
#[cfg(target_pointer_width = "64")]
type SQDigit = alloy_primitives::I256;

#[allow(dead_code)]
#[cfg(not(target_pointer_width = "64"))]
type QDigit = u128;
#[allow(dead_code)]
#[cfg(not(target_pointer_width = "64"))]
type SQDigit = i128;

/// Arbitrary Precision Integer type.
///
/// # Internal Representation
/// The internal representation of an `Arbi` integer consists of a boolean field
/// encoding whether or not the integer is negative, as well as a sequence of
/// [`Digit`]s (an unsigned integer type) encoding the absolute value of the
/// integer with least significant digits first. A "digit" is a
/// base-[`Arbi::BASE`] digit (i.e. an integer in
/// \\( [0, \text{Arbi::BASE} - 1] = [0, \text{Digit::MAX}] \\)).
///
/// The digits of a small integer, one whose absolute value has at most two
/// digits (at most `u128::MAX`, if a digit has 64 bits), are stored on the
/// stack, so that creating, cloning, and computing with small integers does not
/// allocate memory. The digits of a larger integer are stored on the heap via
/// a [`Vec`].
///
/// # Limits
/// - [`Arbi::MAX_CAPACITY`]: [`Vec`] is limited to `isize::MAX` bytes in
///   capacity. A digit has size in bytes `core::mem::size_of::<Digit>()`. The
///   maximum capacity is therefore `isize::MAX / core::mem::size_of::<Digit>()`.
/// - [`Arbi::MAX_BITS`]: At maximum capacity, [`Arbi::MAX_BITS`] bits are
///   available to represent the absolute value of the `Arbi` integer.
///
/// When resizing/reserving more space, if the needed space exceeds `isize::MAX`
/// in bytes, the `Vec` allocation methods currently used will panic to signal
/// `capacity overflow`. The `Vec` allocation methods also panic if the
/// allocator reports allocation failure. In practice, memory allocation
/// typically fails for less than `isize::MAX` in bytes.
///
/// In the future, we may choose to explicitly handle such errors to avoid a
/// panic, where it makes sense.
///
/// # Panic
/// In general:
/// - If an operation can panic, it will be clearly documented.
///
/// - Operations typically only panic because they are enforcing consistency
///   with the behavior of primitive integer types. For example, a division by
///   zero panics. Similarly, [`Arbi::from_str_radix()`] and
///   [`Arbi::to_string_radix()`] panic if the `radix` argument value is
///   invalid, consistent with the built-in analogues. [`Arbi::from_str_base()`]
///   and [`Arbi::to_string_base()`] are equivalent, except that they do not
///   panic on invalid bases.
///
/// - Because [`Vec`] is limited to `isize::MAX` bytes in capacity, if an
///   operation would lead to an `Arbi` requiring more than `isize::MAX` bytes
///   in capacity, then the current `Vec` allocation methods used will panic.
///   The `Vec` allocation methods also panic if the allocator reports
///   allocation failure. In practice, memory allocation typically fails for
///   less than `isize::MAX` in bytes.
///
/// - Some operations, such as exponentiation, might know in advance that the
///   result will need a capacity that will exceed `Vec`'s limits. In such
///   cases, the program will panic immediately, rather than allow it to run a
///   long computation that is guaranteed to exhaust memory.
#[derive(Default)]
pub struct Arbi {
    /// Stores the magnitude of this integer, least significant digits first
    /// (base `Digit::MAX + 1`), and its sign, set if and only if this integer
    /// is strictly negative. See [`Arbi::is_negative()`] and
    /// `Arbi::set_negative()`.
    vec: Digits,
}

impl core::fmt::Debug for Arbi {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Arbi")
            .field("vec", &self.vec)
            .field("neg", &self.is_negative())
            .finish()
    }
}

const CLONE_SPARE_DIGITS: usize = 1;

// Small optimization, not necessary for correctness
/// The clone of an `Arbi` integer will have 1 spare `Digit` in capacity,
/// except when the integer is small enough to be stored without a memory
/// allocation, in which case no allocation occurs.
impl Clone for Arbi {
    #[inline]
    fn clone(&self) -> Self {
        self.clone_signed(self.is_negative())
    }
}

impl Arbi {
    #[inline(always)]
    pub(crate) fn from_parts(mut vec: Digits, neg: bool) -> Self {
        vec.set_neg(neg);
        Self { vec }
    }

    /// Make this integer negative if and only if `neg`, which must not be set
    /// for zero.
    #[inline(always)]
    pub(crate) fn set_negative(&mut self, neg: bool) {
        self.vec.set_neg(neg);
    }

    /// Base used for the internal representation of the integer.
    #[allow(clippy::unnecessary_cast)]
    pub const BASE: DDigit = (1 as DDigit) << Digit::BITS;

    /// Take away trailing zeros in the internal digit vector until we find the
    /// most significant digit. If the vector is empty after this process, make
    /// this integer have value `0`.
    #[inline(always)]
    fn trim(&mut self) {
        self.vec.trim();
        if self.vec.is_empty() {
            self.set_negative(false);
        }
    }

    /// Make this `Arbi` integer have value `0`, in-place.
    #[inline(always)]
    fn make_zero(&mut self) {
        self.vec.clear();
        self.set_negative(false);
    }

    /// Make this `Arbi` integer have value `1`, in-place.
    #[inline(always)]
    fn make_one(&mut self, neg: bool) {
        self.vec.resize(1, 0);
        self.vec[0] = 1;
        self.set_negative(neg);
    }

    /// Return the integer with the magnitude of this one that is negative if
    /// and only if `neg`, which must not be set for zero.
    #[inline(always)]
    pub(crate) fn clone_signed(&self, neg: bool) -> Self {
        match self.vec.clone_inline(neg) {
            Some(vec) => Self { vec },
            None => self.clone_signed_on_heap(neg),
        }
    }

    /// `Arbi::clone_signed()`, for an integer with digits in a vector.
    #[inline]
    fn clone_signed_on_heap(&self, neg: bool) -> Self {
        Self {
            vec: self.vec.clone_with_spare(CLONE_SPARE_DIGITS, neg),
        }
    }

    // TODO: make from_digits(), from_slice(), ... type functions public, once
    // names have been decided.

    /// Return a new `Arbi` integer with magnitude given by `digits` (least
    /// significant digits first).
    ///
    /// No memory allocation occurs.
    #[allow(dead_code)]
    pub(crate) fn from_digits(digits: Vec<Digit>, is_negative: bool) -> Self {
        let mut arbi = Arbi::from_parts(digits.into(), is_negative);
        arbi.trim();
        arbi
    }

    /// Return a new `Arbi` integer with magnitude given by `digits` (least
    /// significant digits first).
    #[allow(dead_code)]
    pub(crate) fn from_slice(digits: &[Digit], is_negative: bool) -> Self {
        let mut arbi = Arbi::from_parts(
            Digits::from_slice_with_spare(digits, 0),
            is_negative,
        );
        arbi.trim();
        arbi
    }

    /// Assign from a slice of `digits` representing the magnitude.
    ///
    /// No memory allocation occurs if the original internal digit vector has
    /// enough capacity to store `digits`.
    #[allow(dead_code)]
    pub(crate) fn assign_slice(&mut self, digits: &[Digit], is_negative: bool) {
        self.vec.clear();
        self.vec.extend_from_slice(digits);
        self.set_negative(is_negative);
        self.trim();
    }

    /// Ensures `self` has the larger capacity by swapping with `other` if
    /// desired.
    ///
    /// This can help avoid additional memory allocation.
    pub(crate) fn swap_if_smaller_capacity(&mut self, other: &mut Self) {
        if other.vec.capacity() > self.vec.capacity() {
            core::mem::swap(self, other);
        }
    }
}

#[cfg(test)]
mod clone_tests {
    use crate::digits::Digits;
    use crate::util::test::{get_seedable_rng, random_arbi, Rng};
    use crate::{Arbi, Digit};

    #[test]
    fn clone_is_equal_and_has_spare_capacity() {
        let (mut rng, _) = get_seedable_rng();
        for digits in 1..=20_usize {
            for _ in 0..50 {
                let bits = (digits - 1) * Digit::BITS as usize
                    + rng.gen_range(1..=Digit::BITS as usize);
                let mut a = random_arbi(bits);
                if a.is_zero() {
                    continue;
                }
                if rng.gen::<bool>() {
                    a = -a;
                }
                let c = a.clone();
                assert_eq!(c, a);
                assert_eq!(c.is_negative(), a.is_negative());
                assert_eq!(c.size(), a.size());
                if a.size() <= Digits::INLINE_CAPACITY {
                    assert_eq!(c.capacity(), Digits::INLINE_CAPACITY);
                    continue;
                }
                assert!(c.capacity() > c.size());

                // In-place addition or subtraction of an int should not need
                // to reallocate
                for negate in [false, true] {
                    let b = if negate { -&a } else { a.clone() };
                    let mut sum = a.clone();
                    let capacity = sum.capacity();
                    sum += &b;
                    assert_eq!(sum, &a + &b);
                    assert_eq!(sum.capacity(), capacity);

                    let mut difference = a.clone();
                    let capacity = difference.capacity();
                    difference -= &b;
                    assert_eq!(difference, &a - &b);
                    assert_eq!(difference.capacity(), capacity);
                }
            }
        }
    }

    #[test]
    fn clone_of_small_does_not_allocate() {
        let mut large = Arbi::from(5) << 1000_u32;
        large >>= 1000_u32;
        for small in [
            Arbi::zero(),
            Arbi::with_capacity(100),
            Arbi::from(5) - 5,
            Arbi::from(Digit::MAX),
            -(Arbi::from(Digit::MAX)
                << ((Digits::INLINE_CAPACITY as u32 - 1) * Digit::BITS)),
            large,
        ] {
            assert!(small.size() <= Digits::INLINE_CAPACITY);
            let c = small.clone();
            assert_eq!(c, small);
            assert_eq!(c.is_negative(), small.is_negative());
            assert_eq!(c.capacity(), Digits::INLINE_CAPACITY);
        }
    }
}

#[cfg(test)]
mod inline_tests {
    use crate::digits::Digits;
    use crate::util::test::{get_seedable_rng, Rng};
    use crate::{Arbi, Assign, Digit};

    fn on_heap(x: &Arbi) -> Arbi {
        let mut heap = Arbi::with_capacity(Digits::INLINE_CAPACITY + 5);
        heap.assign(x);
        assert_eq!(heap.capacity(), Digits::INLINE_CAPACITY + 5);
        assert!(heap.vec.as_inline().is_none());
        heap
    }

    fn digit(rng: &mut impl Rng) -> Digit {
        match rng.gen_range(0..6) {
            0 => 0,
            1 => 1,
            2 => Digit::MAX,
            3 => Digit::MAX - 1,
            _ => rng.gen(),
        }
    }

    fn inline(rng: &mut impl Rng, max_digits: usize) -> Arbi {
        let digits: alloc::vec::Vec<Digit> = (0..rng.gen_range(0..=max_digits))
            .map(|_| digit(rng))
            .collect();
        let x = Arbi::from_slice(&digits, rng.gen());
        assert!(x.vec.as_inline().is_some());
        x
    }

    #[test]
    fn arithmetic_agrees_with_integers_on_the_heap() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..200_000 {
            let a = inline(&mut rng, Digits::INLINE_CAPACITY);
            let b = inline(&mut rng, Digits::INLINE_CAPACITY);
            let (ha, hb) = (on_heap(&a), on_heap(&b));
            assert_eq!(ha, a);

            let (sum, difference, product) = (&ha + &hb, &ha - &hb, &ha * &hb);
            for (x, y) in [(&a, &b), (&a, &hb), (&ha, &b)] {
                assert_eq!(x + y, sum);
                assert_eq!(x - y, difference);
                assert_eq!(x * y, product);
                assert_eq!(x == y, ha == hb);
                assert_eq!(x.cmp(y), ha.cmp(&hb));
                assert_eq!(Arbi::cmp_abs(x, y), Arbi::cmp_abs(&ha, &hb));
                assert_eq!(x < y, ha < hb);
                assert_eq!(x <= y, ha <= hb);
                assert_eq!(x > y, ha > hb);
                assert_eq!(x >= y, ha >= hb);
                let (d, hd) = (y.abs_ref() + 1, on_heap(&(hb.abs_ref() + 1)));
                assert_eq!(x / &d, &ha / &hd);
                assert_eq!(x % &d, &ha % &hd);
                assert_eq!(x / &-&d, &ha / &-&hd);
                assert_eq!(x % &-&d, &ha % &-&hd);
                assert_eq!(x.clone() / &d, &ha / &hd);
                assert_eq!(x.clone() % &d, &ha % &hd);
                let mut z = x.clone();
                z /= &d;
                assert_eq!(z, &ha / &hd);

                let mut z = x.clone();
                z += y;
                assert_eq!(z, sum);
                assert_eq!(z.is_negative(), sum.is_negative());
                let mut z = x.clone();
                z -= y;
                assert_eq!(z, difference);
                assert_eq!(z.is_negative(), difference.is_negative());
                let mut z = x.clone();
                z *= y;
                assert_eq!(z, product);
                assert_eq!(z.is_negative(), product.is_negative());
            }
            assert_eq!(a.to_f64().to_bits(), ha.to_f64().to_bits());
            assert_eq!(a.wrapping_to_u8(), ha.wrapping_to_u8());
            assert_eq!(a.wrapping_to_i64(), ha.wrapping_to_i64());
            assert_eq!(a.wrapping_to_u64(), ha.wrapping_to_u64());
            assert_eq!(a.wrapping_to_i128(), ha.wrapping_to_i128());
            assert_eq!(a.wrapping_to_u128(), ha.wrapping_to_u128());
            assert_eq!(-&a, -&ha);
            assert_eq!(a.clone(), ha);

            // Shifts
            let bits: u32 = match rng.gen_range(0..4) {
                0 => 0,
                1 => rng.gen_range(0..Digit::BITS),
                2 => Digit::BITS * rng.gen_range(1..=3) - rng.gen_range(0..2),
                _ => rng.gen_range(0..4 * Digit::BITS),
            };
            let (left, right) = (&ha << bits, &ha >> bits);
            assert_eq!(a.clone() << bits, left);
            assert_eq!(a.clone() >> bits, right);
            assert_eq!(&a << bits, left);
            assert_eq!(&a >> bits, right);
            assert_eq!((&a >> bits).is_negative(), right.is_negative());
            let mut z = a.clone();
            z <<= bits;
            assert_eq!(z, left);
            let mut z = a.clone();
            z >>= bits;
            assert_eq!(z, right);
            assert_eq!(z.is_negative(), right.is_negative());

            // Bitwise operations
            for (x, y) in [(&a, &b), (&a, &hb), (&ha, &b)] {
                assert_eq!(x & y, &ha & &hb);
                assert_eq!(x | y, &ha | &hb);
                assert_eq!(x ^ y, &ha ^ &hb);
                let mut z = x.clone();
                z &= y;
                assert_eq!(z, &ha & &hb);
                let mut z = x.clone();
                z |= y;
                assert_eq!(z, &ha | &hb);
                let mut z = x.clone();
                z ^= y;
                assert_eq!(z, &ha ^ &hb);
            }

            // Primitive operands
            let i: i128 = match rng.gen_range(0..4) {
                0 => rng.gen::<i8>() as i128,
                1 => rng.gen::<i64>() as i128,
                2 => rng.gen::<u64>() as i128,
                _ => rng.gen(),
            };
            let from_i = Arbi::from(i);
            assert_eq!(
                from_i.vec.as_inline().is_some(),
                from_i.size() <= Digits::INLINE_CAPACITY
            );
            assert_eq!(Arbi::from(i).wrapping_to_i128(), i);
            assert_eq!(Arbi::from(i as u128).wrapping_to_u128(), i as u128);
            assert_eq!(Arbi::from(i as i64).wrapping_to_i64(), i as i64);
            assert_eq!(Arbi::from(i as u8).wrapping_to_u8(), i as u8);
            assert_eq!(Arbi::from(i as f64), on_heap(&Arbi::from(i as f64)));
            let hi = on_heap(&Arbi::from(i));
            assert_eq!(&a + i, &ha + &hi);
            assert_eq!(&a - i, &ha - &hi);
            assert_eq!(&a * i, &ha * &hi);
            assert_eq!(i - &a, &hi - &ha);
            let mut z = a.clone();
            z += i;
            z -= i;
            assert_eq!(z, a);
            assert_eq!(z.is_negative(), a.is_negative());
            // Digits in a vector, changed in place by a single digit
            for d in [0_u64, 1, i as u64, u64::MAX] {
                let hd = on_heap(&Arbi::from(d));
                let mut z = ha.clone();
                z += d;
                assert_eq!(z, &ha + &hd);
                assert_eq!(z.is_negative(), (&ha + &hd).is_negative());
                let mut z = ha.clone();
                z -= d;
                assert_eq!(z, &ha - &hd);
                assert_eq!(z.is_negative(), (&ha - &hd).is_negative());
            }
            // Digits in a vector, changed in place
            let mut z = ha.clone();
            z *= &b;
            assert_eq!(z, &ha * &hb);
            assert_eq!(z.is_negative(), (&ha * &hb).is_negative());
            let mut z = ha.clone();
            z *= i;
            assert_eq!(z, &ha * &hi);
            assert_eq!(z.is_negative(), (&ha * &hi).is_negative());
            let mut z = ha.clone();
            z += i;
            assert_eq!(z, &ha + &hi);
            z -= i;
            z -= &b;
            assert_eq!(z, &ha - &hb);
            assert_eq!(z.is_negative(), (&ha - &hb).is_negative());
            let mut z = a.clone();
            z *= i;
            assert_eq!(z, &ha * &hi);
            assert_eq!(z.is_negative(), (&ha * &hi).is_negative());
            assert_eq!(a.clone() + i, &ha + &hi);
            assert_eq!(a.clone() - i, &ha - &hi);
            assert_eq!(a.clone() + b.clone(), &ha + &hb);
            assert_eq!(a.clone() - &b, &ha - &hb);
            assert_eq!(&a - b.clone(), &ha - &hb);
        }
    }

    #[test]
    fn results_that_fit_inline_are_not_allocated() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..20_000 {
            let a = inline(&mut rng, Digits::INLINE_CAPACITY);
            let b = inline(&mut rng, Digits::INLINE_CAPACITY);
            let c = inline(&mut rng, 1);
            let d = c.abs_ref() + 1;
            for result in [
                &a + &b,
                &a - &b,
                &a + &c,
                &c - &a,
                -&a,
                a.clone(),
                &a << (Digit::BITS - 1),
                &c << (Digit::BITS - 1),
                &a >> 3_u32,
                a.abs_ref() & b.abs_ref(),
                a.abs_ref() ^ b.abs_ref(),
                &a * &b,
                &a * &c,
                &c * &a,
                &c * &c,
                &a * 3_u8,
                &a / &d,
                &a % &d,
                a.clone() + 1,
                a.clone() - &b,
            ] {
                assert_eq!(
                    result.vec.as_inline().is_some(),
                    result.size() <= Digits::INLINE_CAPACITY,
                    "{result}"
                );
            }
        }
    }
}
