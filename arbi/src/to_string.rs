use crate::from_string::{configs::BASE_MBS, BaseMbs};
use crate::ops::div::barrett::BarrettDivisor;
use crate::Base;
use crate::{Arbi, Digit, Pow};
use alloc::string::String;
use alloc::vec::Vec;
use core::convert::TryInto;

/// Applies when the base is not a power of two. Cutoff unit is in `Digit`s.
///
/// Determined empirically via `tune_divide_and_conquer_cutoff` below. Revisit
/// each time division code becomes faster.
const TO_STRING_DIVIDE_AND_CONQUER_CUTOFF: usize = 24;

/// Applies when the base is not a power of two. Cutoff unit is in `Digit`s.
///
/// Determined empirically.
const TO_STRING_BARRETT_CUTOFF: usize = 1500;

/// Applies when the base is not a power of two. Cutoff unit is in `Digit`s.
///
/// Determined empirically.
const TO_STRING_BARRETT_MIN_SIZE: usize = 16000;

/// `reciprocal_word()` of normalized `base_pow_mbs`.
const BASE_POW_MBS_RECIPROCALS: [Digit; 37] = {
    let mut recips = [0; 37];
    let mut b = 2;
    while b <= 36 {
        let divisor = BASE_MBS[b].base_pow_mbs;
        recips[b] = Arbi::reciprocal_word(divisor << divisor.leading_zeros());
        b += 1;
    }
    recips
};

const BASE_DIGITS_LOWER_BYTES: &[u8; 36] =
    b"0123456789abcdefghijklmnopqrstuvwxyz";
const BASE_DIGITS_UPPER_BYTES: &[u8; 36] =
    b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";

impl Arbi {
    pub(crate) fn to_string_base_pow2(
        &self,
        base: Base,
        lowercase: bool,
    ) -> String {
        debug_assert!(base.value().is_power_of_two());

        let base_digits = if lowercase {
            BASE_DIGITS_LOWER_BYTES
        } else {
            BASE_DIGITS_UPPER_BYTES
        };

        if self.is_zero() {
            return "0".into();
        }

        let capacity = self
            .size_base_ref(base.value() as u32)
            .try_into()
            .unwrap_or(usize::MAX)
            .saturating_add(usize::from(self.is_negative()));
        let mut bytes: Vec<u8> = Vec::new();
        bytes.reserve_exact(capacity);

        #[cfg(debug_assertions)]
        let initial_capacity = bytes.capacity();

        let base_digit_bits = base.value().trailing_zeros();
        let base_digit_mask = ((1 as Digit) << base_digit_bits) - 1;

        if matches!(base.value(), 2 | 4 | 16) {
            debug_assert!(Digit::BITS % base.value().trailing_zeros() == 0);
            self.process_digits_base_pow2_aligned(
                &mut bytes,
                base_digit_bits,
                base_digit_mask,
                base_digits,
                true,
            );
        } else {
            self.process_digits_base_pow2_generic(
                &mut bytes,
                base_digit_bits,
                base_digit_mask,
                base_digits,
                capacity,
            );
        }

        #[cfg(debug_assertions)]
        {
            // Check that no reallocation occurred
            debug_assert_eq!(bytes.capacity(), initial_capacity);
            // Check that len is equal to requested capacity
            debug_assert_eq!(bytes.len(), capacity);
        }

        String::from_utf8(bytes).unwrap()
    }

    fn process_digits_base_pow2_aligned(
        &self,
        bytes: &mut Vec<u8>,
        base_digit_bits: u32,
        base_digit_mask: Digit,
        base_digits: &[u8; 36],
        start_from_msd: bool,
    ) {
        let batches_per_digit = Digit::BITS / base_digit_bits;

        match start_from_msd {
            true => {
                // This avoids the need to reverse `bytes` at the end and
                // benchmarks show that this is also a little more efficient.
                if self.is_negative() {
                    bytes.push(b'-');
                }

                /* Handle most significant digit specially */
                let msd_idx = self.size() - 1;
                let msd = self.vec[msd_idx];
                let msd_bits = Digit::BITS - msd.leading_zeros();
                let msd_bits_mod_base_bits = msd_bits % base_digit_bits;

                // Partial chunk
                if msd_bits_mod_base_bits != 0 {
                    let shift = base_digit_bits - msd_bits_mod_base_bits;
                    let value = (msd >> (msd_bits - msd_bits_mod_base_bits))
                        << shift
                        >> shift;
                    bytes.push(base_digits[value as usize]);
                }

                // Full chunks
                let mut shift = msd_bits - msd_bits_mod_base_bits;
                debug_assert!(shift % base_digit_bits == 0);
                while shift != 0 {
                    shift -= base_digit_bits;
                    bytes.push(
                        base_digits
                            [((msd >> shift) & base_digit_mask) as usize],
                    );
                }

                /* Handle remaining digits (all full chunks) */
                let first_shift = (batches_per_digit - 1) * base_digit_bits;
                for &digit in self.vec[..msd_idx].iter().rev() {
                    bytes.push(
                        base_digits[((digit >> first_shift) & base_digit_mask)
                            as usize],
                    );

                    let mut shift = first_shift;
                    debug_assert!(shift % base_digit_bits == 0);
                    while shift != 0 {
                        shift -= base_digit_bits;
                        bytes.push(
                            base_digits
                                [((digit >> shift) & base_digit_mask) as usize],
                        );
                    }
                }
            }
            false => {
                let mut j = 0;
                let last_idx = self.size() - 1;
                while j < last_idx {
                    let mut digit = self.vec[j];
                    for _ in 0..batches_per_digit {
                        bytes.push(
                            base_digits[(digit & base_digit_mask) as usize],
                        );
                        digit >>= base_digit_bits;
                    }
                    j += 1;
                }

                // Handle last digit specially to avoid pushing leading zeros
                let mut digit = self.vec[last_idx];
                while digit != 0 {
                    bytes.push(base_digits[(digit & base_digit_mask) as usize]);
                    digit >>= base_digit_bits;
                }

                if self.is_negative() {
                    bytes.push(b'-');
                }

                bytes.reverse();
            }
        }
    }

    fn process_digits_base_pow2_generic(
        &self,
        bytes: &mut Vec<u8>,
        base_digit_bits: u32,
        base_digit_mask: Digit,
        base_digits: &[u8; 36],
        num_bytes: usize,
    ) {
        // TODO: vec![0; capacity] might be better rather than allocating
        // capacity, then resizing, like we are doing now.
        bytes.resize(num_bytes, 0);

        if self.is_negative() {
            bytes[0] = b'-';
        }

        /* Process base_digit_bits batches */
        let mut output_idx = num_bytes - 1;
        let mut j = 0;
        let mut batch_stop_idx = 0;
        let last_idx = self.size() - 1;
        while j < last_idx {
            let mut cur = self.vec[j] >> batch_stop_idx;
            batch_stop_idx += base_digit_bits;

            if Digit::BITS <= batch_stop_idx {
                // For < case, batch crosses digit boundaries (takes bits from
                // both the current and next digit).
                j += 1;
                batch_stop_idx -= Digit::BITS;

                // Technically, this is not needed for the = case, but we do
                // need to update counters, as above.
                cur |= self.vec[j] << (base_digit_bits - batch_stop_idx);
            }

            bytes[output_idx] = base_digits[(cur & base_digit_mask) as usize];
            output_idx = output_idx.wrapping_sub(1);
        }

        // Handle last digit
        let last_digit = self.vec[last_idx];
        let msb = Digit::BITS - last_digit.leading_zeros();
        while batch_stop_idx < msb {
            let cur = (last_digit >> batch_stop_idx) & base_digit_mask;
            bytes[output_idx] = base_digits[cur as usize];
            output_idx = output_idx.wrapping_sub(1);
            batch_stop_idx += base_digit_bits;
        }

        debug_assert_eq!(
            output_idx,
            if self.is_negative() { 0 } else { usize::MAX }
        );
    }

    /// Quadratic algorithm.
    ///
    /// The base-`base` digits of `|a|` are pushed onto `bytes`, least
    /// significant digits first (no leading zeros). If `a` is zero, push
    /// nothing.
    fn to_string_base_algo_generic(
        mut a: Arbi,
        base: usize,
        base_digits: &[u8; 36],
        bytes: &mut Vec<u8>,
    ) {
        let BaseMbs {
            mbs: max_batch_size,
            base_pow_mbs: divisor,
        } = BASE_MBS[base];

        /* The code below is a more efficient version of this more intuitive,
        generic algorithm.

        while a.size() != 0 {
            let mut remainder: Digit =
                Self::div_algo_digit_inplace(&mut a, divisor);
            for _ in 0..max_batch_size {
                if remainder == 0 && a.size() == 0 {
                    break;
                }

                let current_digit: Digit = remainder % base as Digit;
                remainder /= base as Digit;

                bytes.push(base_digits[current_digit as usize]);
            }
        }
        */

        // Based on Moller and Granlund, "Improved division by invariant
        // integers".
        let k = divisor.leading_zeros();
        let d = divisor << k;
        let v = BASE_POW_MBS_RECIPROCALS[base];

        while a.size() != 0 {
            let mut remainder: Digit =
                Self::div_n_by_1_inplace(&mut a, d, v, k);
            let base = base as Digit;
            for _ in 0..max_batch_size {
                if remainder == 0 && a.size() == 0 {
                    break;
                }

                let current_digit: Digit = remainder % base;
                remainder /= base;

                bytes.push(base_digits[current_digit as usize]);
            }
        }
    }

    /// Divide and conquer int-to-string algorithm based on Algorithm 1.26
    /// (FastIntegerOutput) from Brent and Zimmermann, Modern Computer
    /// Arithmetic (Section 1.7.2).
    ///
    /// The base-`base` digits of `|a|` are pushed onto `bytes`, least
    /// significant digits first (no leading zeros). If `a` is zero, push
    /// nothing.
    ///
    /// `powers` contains `(k, B^k)` that have been computed up until this call;
    /// empty on the first call.
    fn to_string_base_algo_divide_and_conquer(
        a: Arbi,
        base: usize,
        base_digits: &[u8; 36],
        powers: &mut Vec<(usize, Arbi)>,
        cutoff: usize,
        bytes: &mut Vec<u8>,
    ) {
        debug_assert!(cutoff >= 1 && !base.is_power_of_two());

        if a.size() <= cutoff {
            Self::to_string_base_algo_generic(a, base, base_digits, bytes);
            return;
        }

        // Find k such that B^{2k - 2} <= A < B^{2k}
        // Since `len` might be one over, it's possible `B^{2k - 2} <= A` does
        // not hold.
        let len: usize = Self::size_base_with_size_bits_maybe_over_by_one(
            base as u32,
            a.size_bits(),
        )
        .try_into()
        .unwrap_or(usize::MAX);
        let k = len / 2 + len % 2;

        // B^k
        let i = match powers.iter().position(|&(e, _)| e == k) {
            Some(i) => i,
            None => {
                powers.push((k, Arbi::from(base).pow(k)));
                powers.len() - 1
            }
        };

        // (Q, R) <- DivRem(A, B^k)
        let mut q = Arbi::zero();
        let mut r = Arbi::zero();
        Self::ddivide(&mut q, &mut r, &a.vec, &powers[i].1.vec, false, false);
        drop(a);

        debug_assert!(!q.is_zero());

        /* Unlike B&Z statement, characters stored LSDs first (reversed later
        by caller) */

        // r <- FastIntegerOutput(R)
        let start = bytes.len();
        Self::to_string_base_algo_divide_and_conquer(
            r,
            base,
            base_digits,
            powers,
            cutoff,
            bytes,
        );

        // 0^{k - len(r)}
        bytes.resize(start + k, b'0');

        // FastIntegerOutput(Q)
        Self::to_string_base_algo_divide_and_conquer(
            q,
            base,
            base_digits,
            powers,
            cutoff,
            bytes,
        );
    }

    /// MCA Algorithm 1.26 FastIntegerOutput with
    /// (Q, R) <- DivRem(A, B^k) step calculated using
    /// Algorithm 2.5 BarrettDivRem, which is "attractive when many divisions
    /// have to be made with the same divisor".
    ///
    /// In Algo 1.26, before (Q, R) <- DivRem(A, B^k) step, need to
    /// "find k such that B^{2k-2} <= A < B^{2k}". Below, rather than finding
    /// a k for each recursive call, sets k_{j} = 2 k_{j + 1}, j = 0, 1, ...,
    /// with A < B^{2 k_0} for call at depth j. A = Q B^k + R, with Q, R < B^k for all k.
    ///
    /// The base-`base` digits of `a >= 0` are pushed onto `bytes`, LSDs first
    /// with no leading zeros.
    fn to_string_base_algo_invariant_divisors(
        a: Arbi,
        base: usize,
        base_digits: &[u8; 36],
        barrett_cutoff: usize,
        cutoff: usize,
        bytes: &mut Vec<u8>,
    ) {
        debug_assert!(barrett_cutoff >= 1 && cutoff >= 1);
        debug_assert!(!base.is_power_of_two() && !a.is_negative());
        debug_assert!(a.size() >= 2 * barrett_cutoff);

        // Number of levels... (divisor of level j has approx.
        // num_digits(A) / 2^{j+1} digits)
        let mut levels = 1;
        while (a.size() >> (levels + 1)) >= barrett_cutoff {
            levels += 1;
        }

        // A < B^{len} <= B^{2 k_0}, with k_0 a multiple of 2^{levels - 1}
        let len: usize = Self::size_base_with_size_bits_maybe_over_by_one(
            base as u32,
            a.size_bits(),
        )
        .try_into()
        .unwrap_or(usize::MAX);
        let unit = 1usize << (levels - 1);
        let k_last = (len / 2 + len % 2 + unit - 1) / unit;

        // B^{k_j} for j = levels - 1, ..., 0
        let mut divisors: Vec<(usize, BarrettDivisor)> =
            Vec::with_capacity(levels);
        let mut scratch: Vec<Digit> = Vec::new();
        let mut k = k_last;
        let mut power = Arbi::from(base).pow(k);
        for j in 0..levels {
            let next = if j + 1 < levels {
                Some(&power * &power)
            } else {
                None
            };
            divisors.push((k, BarrettDivisor::new(power, &mut scratch)));
            match next {
                Some(next) => {
                    power = next;
                    k *= 2;
                }
                None => break,
            }
        }
        divisors.reverse();

        Self::to_string_base_algo_invariant_divisors_rec(
            a,
            base,
            base_digits,
            &divisors,
            &mut Vec::new(),
            &mut scratch,
            cutoff,
            bytes,
        );
    }

    /// `a < B^{2k}` where `(k, B^k)` is the first of `divisors`
    /// `a < B^{k}` where `(k, B^k)` was the last divisor used if `divisors` is
    /// empty.
    /// If `divisors` is not empty, `a < B^{2k}` with (k, B^k) the first entry
    /// of `divisors`. Otherwise, `a < B^{k}` with `(k, B^k)` the caller's
    /// divisor (just used).
    #[allow(clippy::too_many_arguments)]
    fn to_string_base_algo_invariant_divisors_rec(
        a: Arbi,
        base: usize,
        base_digits: &[u8; 36],
        divisors: &[(usize, BarrettDivisor)],
        powers: &mut Vec<(usize, Arbi)>,
        scratch: &mut Vec<Digit>,
        cutoff: usize,
        bytes: &mut Vec<u8>,
    ) {
        let ((k, divisor), divisors) = match divisors.split_first() {
            Some(((k, divisor), rest)) => ((*k, divisor), rest),
            None => {
                Self::to_string_base_algo_divide_and_conquer(
                    a,
                    base,
                    base_digits,
                    powers,
                    cutoff,
                    bytes,
                );
                return;
            }
        };

        // Q = 0, R = A
        if a < *divisor.divisor() {
            Self::to_string_base_algo_invariant_divisors_rec(
                a,
                base,
                base_digits,
                divisors,
                powers,
                scratch,
                cutoff,
                bytes,
            );
            return;
        }

        // (Q, R) <- DivRem(A, B^k)
        let (q, r) = divisor.divrem(&a, scratch);
        drop(a);

        // r <- FastIntegerOutput(R)
        let start = bytes.len();
        Self::to_string_base_algo_invariant_divisors_rec(
            r,
            base,
            base_digits,
            divisors,
            powers,
            scratch,
            cutoff,
            bytes,
        );

        // 0^{k - len(r)}
        bytes.resize(start + k, b'0');

        // FastIntegerOutput(Q)
        Self::to_string_base_algo_invariant_divisors_rec(
            q,
            base,
            base_digits,
            divisors,
            powers,
            scratch,
            cutoff,
            bytes,
        );
    }

    pub(crate) fn to_string_base_(
        &self,
        base: Base,
        lowercase: bool,
    ) -> String {
        let base: usize = base.value() as usize;
        assert!((2..=36).contains(&base));

        let base_digits = if lowercase {
            BASE_DIGITS_LOWER_BYTES
        } else {
            BASE_DIGITS_UPPER_BYTES
        };

        if self.size() == 0 {
            return "0".into();
        }

        /* Allocate memory for the result. This will be exactly the number of
        bytes needed or higher by one. */
        let mut bytes = Vec::new();
        let capacity: usize = if base.is_power_of_two() {
            // Exact number of bytes needed.
            self.size_base_ref(base as u32)
        } else {
            // Exact number of bytes needed or one more.
            Self::size_base_with_size_bits_maybe_over_by_one(
                base as u32,
                self.size_bits(),
            )
        }
        .try_into()
        .unwrap_or(usize::MAX)
        .saturating_add(usize::from(self.is_negative()));
        bytes.reserve_exact(capacity);

        #[cfg(debug_assertions)]
        let initial_capacity = bytes.capacity();

        let cutoff = TO_STRING_DIVIDE_AND_CONQUER_CUTOFF;
        if self.size() <= cutoff || base.is_power_of_two() {
            Self::to_string_base_algo_generic(
                self.clone(),
                base,
                base_digits,
                &mut bytes,
            );
        } else if self.size() < TO_STRING_BARRETT_MIN_SIZE {
            Self::to_string_base_algo_divide_and_conquer(
                self.clone(),
                base,
                base_digits,
                &mut Vec::new(),
                cutoff,
                &mut bytes,
            );
        } else {
            Self::to_string_base_algo_invariant_divisors(
                self.abs_ref(),
                base,
                base_digits,
                TO_STRING_BARRETT_CUTOFF,
                cutoff,
                &mut bytes,
            );
        }

        if self.is_negative() {
            bytes.push(b'-');
        }

        #[cfg(debug_assertions)]
        {
            // Check that no reallocation occurred
            debug_assert_eq!(bytes.capacity(), initial_capacity);
            // Check that the requested capacity was exact or higher by one
            debug_assert!(
                bytes.len() == capacity || bytes.len() == capacity - 1,
                "Capacity estimate {} should be exact or higher by one than \
                 the true value {}",
                capacity,
                bytes.len()
            );
        }

        bytes.reverse();
        String::from_utf8(bytes).unwrap()
    }

    /// Return a [`String`] containing the base-`base` representation of the
    /// integer, where `base` must be an integer in \\( [2, 36] \\).
    ///
    /// # Examples
    /// ```
    /// use arbi::{
    ///     base::{DEC, HEX},
    ///     Arbi,
    /// };
    /// assert_eq!(Arbi::from(123456789).to_string_base(DEC), "123456789");
    /// assert_eq!(Arbi::from(123456789).to_string_base(HEX), "75bcd15");
    /// assert_eq!(Arbi::from(-123456789).to_string_base(HEX), "-75bcd15");
    /// ```
    #[inline]
    pub fn to_string_base(&self, base: Base) -> String {
        let lowercase = true;
        if base.value().is_power_of_two() {
            self.to_string_base_pow2(base, lowercase)
        } else {
            self.to_string_base_(base, lowercase)
        }
    }

    /// Equivalent to [`Arbi::to_string_base()`], but panics if the base is
    /// invalid (i.e. not in \\( [2, 36] \\)).
    ///
    /// # Examples
    /// ```
    /// use arbi::{Arbi, Base};
    ///
    /// let a = Arbi::from(123456789);
    /// let s = a.to_string_radix(10);
    /// assert_eq!(s, "123456789");
    /// ```
    #[inline]
    pub fn to_string_radix(&self, radix: u32) -> String {
        let base: Base = match radix.try_into() {
            Err(_) => panic!("`radix` is not an integer in [2, 36]"),
            Ok(b) => b,
        };
        self.to_string_base(base)
    }
}

/* TODO: clean up */
#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::util::test::{get_uniform_die, BASE10};
    // use crate::{QDigit, SQDigit};

    pub(crate) trait ToStringBase {
        fn to_string_base(&self, base: Base) -> String;
    }

    macro_rules! impl_to_string_base {
        ($($signed:ty => $unsigned:ty),*) => {
            $(

    /* !impl_to_string_base_signed */
    impl ToStringBase for $signed {
        #[allow(unused_comparisons)]
        fn to_string_base(&self, base: Base) -> String {
            use alloc::string::ToString;

            let base = u32::from(base);

            let mut num: $unsigned = if *self < 0 {
                (0 as $unsigned).wrapping_sub((*self) as $unsigned)
            } else {
                (*self) as $unsigned
            };

            if num == 0 {
                return "0".to_string();
            }

            let mut result = String::new();
            let negative = *self < 0;

            while num > 0 {
                let rem = (num % base as $unsigned) as u8;
                result.push(if rem < 10 {
                    (b'0' + rem) as char
                } else {
                    (b'a' + rem - 10) as char
                });
                num /= base as $unsigned;
            }

            if negative {
                result.push('-');
            }

            result.chars().rev().collect()
        }
    }

            )+
        };
    }
    /* impl_to_string_base_signed! */

    impl_to_string_base!(
        i8 => u8,
        i16 => u16,
        i32 => u32,
        i64 => u64,
        i128 => u128,
        isize => usize,
        u8 => u8,
        u16 => u16,
        u32 => u32,
        u64 => u64,
        u128 => u128,
        usize => usize
    );

    #[test]
    fn test_to_string_large() {
        let large_integer = "3402823669209384634633746074317682114553423908104";
        let arbi = Arbi::from_str_base(large_integer, BASE10).unwrap();
        let as_string = arbi.to_string_base(BASE10);

        assert_eq!(as_string, large_integer);
    }

    use crate::util::test::{get_seedable_rng, Distribution};
    #[cfg(not(target_pointer_width = "64"))]
    use crate::QDigit;
    #[cfg(not(target_pointer_width = "64"))]
    use crate::SQDigit;
    use crate::{DDigit, Digit, SDDigit, SDigit};

    fn test_to_string_base(b: usize) {
        let b: Base = b.try_into().unwrap();

        assert_eq!(Arbi::zero().to_string_base(b), 0.to_string_base(b));
        assert_eq!(
            Arbi::from(Digit::MAX).to_string_base(b),
            Digit::MAX.to_string_base(b)
        );
        assert_eq!(
            Arbi::from(DDigit::MAX).to_string_base(b),
            DDigit::MAX.to_string_base(b)
        );
        assert_eq!(
            Arbi::from(SDigit::MIN).to_string_base(b),
            SDigit::MIN.to_string_base(b)
        );
        assert_eq!(
            Arbi::from(SDigit::MAX).to_string_base(b),
            SDigit::MAX.to_string_base(b)
        );
        assert_eq!(
            Arbi::from(SDDigit::MIN).to_string_base(b),
            SDDigit::MIN.to_string_base(b)
        );
        assert_eq!(
            Arbi::from(SDDigit::MAX).to_string_base(b),
            SDDigit::MAX.to_string_base(b)
        );
        assert_eq!(
            Arbi::from(-(Digit::MAX as SDDigit)).to_string_base(b),
            (-(Digit::MAX as SDDigit)).to_string_base(b)
        );
        assert_eq!(
            Arbi::from(Digit::MAX as DDigit + 1).to_string_base(b),
            (Digit::MAX as DDigit + 1).to_string_base(b)
        );
        #[cfg(not(target_pointer_width = "64"))]
        {
            assert_eq!(
                Arbi::from(QDigit::MAX).to_string_base(b),
                (QDigit::MAX).to_string_base(b)
            );
            assert_eq!(
                Arbi::from(SQDigit::MIN).to_string_base(b),
                (SQDigit::MIN).to_string_base(b)
            );
            assert_eq!(
                Arbi::from(SQDigit::MAX).to_string_base(b),
                (SQDigit::MAX).to_string_base(b)
            );
        }

        let (mut rng, _) = get_seedable_rng();
        let udist_digit = get_uniform_die(Digit::MIN, Digit::MAX);
        #[cfg(not(target_pointer_width = "64"))]
        let udist = get_uniform_die(SQDigit::MIN, SQDigit::MAX);

        let mn = i16::MIN / 8;
        let mx = i16::MAX / 8;
        for i in mn..mx {
            #[cfg(not(target_pointer_width = "64"))]
            {
                let r: SQDigit = udist.sample(&mut rng);
                assert_eq!(
                    Arbi::from(r).to_string_base(b),
                    r.to_string_base(b)
                );
            }

            let r_digit: Digit = udist_digit.sample(&mut rng);
            assert_eq!(
                Arbi::from(r_digit).to_string_base(b),
                r_digit.to_string_base(b)
            );
            assert_eq!(Arbi::from(i).to_string_base(b), i.to_string_base(b));
        }
    }

    #[test]
    fn test_to_string() {
        // Test valid bases
        for base in 2..=36 {
            test_to_string_base(base);
        }
    }

    fn create_test_number(bits: usize) -> Arbi {
        let mut num = Arbi::from(1);
        for _ in 0..bits - 1 {
            num <<= 1;
            num += 1;
        }
        num
    }

    #[test]
    fn pow2_base_tests() {
        use crate::util::test::random_arbi;

        let pow2_bases = [2, 4, 8, 16, 32];
        let bit_sizes = [
            1, 2, 3, 4, 30, 31, 32, 33, 34, 62, 63, 64, 65, 66, 1024, 4096,
        ];

        for &bits in &bit_sizes {
            for _ in 0..1000 {
                let random_num = random_arbi(bits);
                let neg_random = -random_num.clone();

                for &base in &pow2_bases {
                    let base = Base::try_from(base).unwrap();

                    // Positive
                    let pow2_result =
                        random_num.to_string_base_pow2(base, true);
                    let general_result = random_num.to_string_base_(base, true);
                    assert_eq!(pow2_result, general_result,);

                    // Negative
                    let neg_pow2_result =
                        neg_random.to_string_base_pow2(base, true);
                    let neg_general_result =
                        neg_random.to_string_base_(base, true);
                    assert_eq!(neg_pow2_result, neg_general_result,);
                }
            }

            let num = create_test_number(bits);
            let neg_num = -num.clone();
            for &base in &pow2_bases {
                let base = Base::try_from(base).unwrap();

                // Positive
                let pow2_result = num.to_string_base_pow2(base, true);
                let general_result = num.to_string_base_(base, true);
                assert_eq!(pow2_result, general_result,);

                // Negative
                let neg_pow2_result = neg_num.to_string_base_pow2(base, true);
                let neg_general_result = neg_num.to_string_base_(base, true);
                assert_eq!(neg_pow2_result, neg_general_result,);
            }
        }

        let cases = [
            Arbi::zero(),
            Arbi::from(1),
            Arbi::from(-1),
            create_test_number(1),
            create_test_number(63),
            create_test_number(64),
            create_test_number(65),
            create_test_number(127),
            create_test_number(128),
            create_test_number(129),
        ];

        for num in cases.iter() {
            for &base in &pow2_bases {
                let base = Base::try_from(base).unwrap();
                let pow2_result = num.to_string_base_pow2(base, true);
                let general_result = num.to_string_base_(base, true);
                assert_eq!(pow2_result, general_result,);
            }
        }
    }

    /* Divide and conquer */

    /// Prints timings used to choose `TO_STRING_DIVIDE_AND_CONQUER_CUTOFF`.
    ///
    /// ```text
    /// cargo test --release --features "std,rand" -p arbi to_string::tests::tune_divide_and_conquer_cutoff -- --ignored --nocapture
    /// ```
    #[test]
    #[ignore]
    fn tune_divide_and_conquer_cutoff() {
        extern crate std;
        use crate::util::test::random_arbi;
        use std::time::Instant;
        use std::{print, println};

        let base = 10;
        let candidates = [8usize, 12, 16, 24, 32, 48, 64, 96, 128];
        let sizes = [
            3usize, 5, 8, 12, 20, 32, 50, 80, 128, 200, 320, 500, 1024, 2000,
            4096, 10000,
        ];

        fn min_secs<F: FnMut() -> usize>(mut f: F, sink: &mut usize) -> f64 {
            (0..5)
                .map(|_| {
                    let begin = Instant::now();
                    *sink = sink.wrapping_add(f());
                    begin.elapsed().as_secs_f64()
                })
                .fold(f64::INFINITY, f64::min)
        }

        let mut sink = 0;
        print!("{:>8}", "size");
        for cutoff in candidates {
            print!("{:>8}", cutoff);
        }
        println!();
        let mut log_sum = [0.0f64; 9];
        let mut worst = [0.0f64; 9];
        for size in sizes {
            let a = random_arbi(size * Digit::BITS as usize);
            let quadratic = min_secs(|| generic(&a, base).len(), &mut sink);
            print!("{:>8}", size);
            for (i, cutoff) in candidates.into_iter().enumerate() {
                let ratio = if a.size() <= cutoff {
                    1.0
                } else {
                    min_secs(
                        || divide_and_conquer(&a, base, cutoff).len(),
                        &mut sink,
                    ) / quadratic
                };
                log_sum[i] += ratio.ln();
                worst[i] = worst[i].max(ratio);
                print!("{:>8.3}", ratio);
            }
            println!();
        }
        print!("{:>8}", "geomean");
        for s in log_sum {
            print!("{:>8.3}", (s / sizes.len() as f64).exp());
        }
        println!();
        print!("{:>8}", "worst");
        for w in worst {
            print!("{:>8.3}", w);
        }
        println!();
        println!("(checksum {})", sink);
    }

    /// Non-powers-of-two bases
    fn general_bases() -> impl Iterator<Item = usize> {
        (3..=36usize).filter(|base| !base.is_power_of_two())
    }

    /// Characters of `|a|` in base-`base` using the generic quadratic
    /// algorithm (LSDs first).
    fn generic(a: &Arbi, base: usize) -> Vec<u8> {
        let mut bytes = Vec::new();
        Arbi::to_string_base_algo_generic(
            a.clone(),
            base,
            BASE_DIGITS_LOWER_BYTES,
            &mut bytes,
        );
        bytes
    }

    /// Characters of `|a|` in base-`base` using the divide and conquer
    /// algorithm (LSDs first).
    fn divide_and_conquer(a: &Arbi, base: usize, cutoff: usize) -> Vec<u8> {
        let mut bytes = Vec::new();
        Arbi::to_string_base_algo_divide_and_conquer(
            a.clone(),
            base,
            BASE_DIGITS_LOWER_BYTES,
            &mut Vec::new(),
            cutoff,
            &mut bytes,
        );
        bytes
    }

    fn assert_divide_and_conquer_eq_generic(
        a: &Arbi,
        base: usize,
        cutoff: usize,
    ) {
        let expected = generic(a, base);
        let actual = divide_and_conquer(a, base, cutoff);
        assert!(
            actual == expected,
            "base {}, cutoff {}, size {}",
            base,
            cutoff,
            a.size()
        );
    }

    #[test]
    fn divide_and_conquer_smoke() {
        use crate::util::test::random_arbi;

        let (mut rng, _) = get_seedable_rng();
        let die_bits = get_uniform_die(0usize, 40 * Digit::BITS as usize);
        for base in general_bases() {
            for cutoff in [1, 2, 3, 8] {
                for _ in 0..20 {
                    let a = random_arbi(die_bits.sample(&mut rng));
                    assert_divide_and_conquer_eq_generic(&a, base, cutoff);
                    assert_divide_and_conquer_eq_generic(&-a, base, cutoff);
                }
            }
        }
    }

    #[test]
    fn divide_and_conquer_around_powers() {
        for base in general_bases() {
            let b = base as u32;
            let mut power = Arbi::from(1);
            for _ in 1..=(12 * BASE_MBS[base].mbs) {
                power = &power * b;
                for a in [
                    &power - 1,
                    power.clone(),
                    &power + 1,
                    &power * (b - 1),
                    &power * &power - 1,
                ] {
                    for cutoff in [1, 2, 5] {
                        assert_divide_and_conquer_eq_generic(&a, base, cutoff);
                    }
                }
            }
        }
    }

    #[test]
    fn divide_and_conquer_through_public_api() {
        use crate::util::test::random_arbi;

        let size_bits =
            40 * TO_STRING_DIVIDE_AND_CONQUER_CUTOFF * Digit::BITS as usize + 7;
        for base in [3usize, 10, 36] {
            let a = random_arbi(size_bits);
            assert!(a.size() > TO_STRING_DIVIDE_AND_CONQUER_CUTOFF);
            let mut expected = generic(&a, base);
            expected.reverse();
            let expected = String::from_utf8(expected).unwrap();

            let b: Base = base.try_into().unwrap();
            assert!(a.to_string_base(b) == expected);
            let negative = (-a.clone()).to_string_base(b);
            assert!(negative.strip_prefix('-') == Some(expected.as_str()));
            assert!(Arbi::from_str_base(&expected, b).unwrap() == a);
        }
    }

    fn invariant_divisors(
        a: &Arbi,
        base: usize,
        barrett_cutoff: usize,
        cutoff: usize,
    ) -> Vec<u8> {
        let mut bytes = Vec::new();
        Arbi::to_string_base_algo_invariant_divisors(
            a.clone(),
            base,
            BASE_DIGITS_LOWER_BYTES,
            barrett_cutoff,
            cutoff,
            &mut bytes,
        );
        bytes
    }

    #[test]
    fn invariant_divisors_smoke() {
        use crate::util::test::random_arbi;

        let (mut rng, _) = get_seedable_rng();
        for base in general_bases() {
            for (barrett_cutoff, cutoff) in [(1, 1), (2, 5), (7, 3), (19, 24)] {
                let die_bits = get_uniform_die(
                    2 * barrett_cutoff * Digit::BITS as usize,
                    (2 * barrett_cutoff + 70) * Digit::BITS as usize,
                );
                for _ in 0..6 {
                    let a = random_arbi(die_bits.sample(&mut rng)).abs();
                    if a.size() < 2 * barrett_cutoff {
                        continue;
                    }
                    let actual =
                        invariant_divisors(&a, base, barrett_cutoff, cutoff);
                    assert!(
                        actual == generic(&a, base),
                        "base {}, cutoffs ({}, {}), size {}",
                        base,
                        barrett_cutoff,
                        cutoff,
                        a.size()
                    );
                }
            }
        }
    }

    #[test]
    fn invariant_divisors_around_powers() {
        for base in [3usize, 10, 21, 36] {
            let b = base as u32;
            for exponent in [143usize, 262, 301, 587] {
                let power = Arbi::from(b).pow(exponent);
                for a in [
                    &power - 1,
                    power.clone(),
                    &power + 1,
                    &power * (b - 1),
                    &power * &power - 1,
                    &power * &power,
                    &power * &power + &power,
                ] {
                    for barrett_cutoff in [1, 2, 4] {
                        if a.size() < 2 * barrett_cutoff {
                            continue;
                        }
                        let actual =
                            invariant_divisors(&a, base, barrett_cutoff, 2);
                        assert!(
                            actual == generic(&a, base),
                            "base {}, exponent {}, cutoff {}",
                            base,
                            exponent,
                            barrett_cutoff
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn invariant_divisors_through_public_api() {
        use crate::util::test::random_arbi;

        let size_bits = TO_STRING_BARRETT_MIN_SIZE * Digit::BITS as usize + 77;
        for base in [10usize, 7] {
            let a = random_arbi(size_bits).abs();
            assert!(a.size() >= TO_STRING_BARRETT_MIN_SIZE);
            let mut expected = divide_and_conquer(
                &a,
                base,
                TO_STRING_DIVIDE_AND_CONQUER_CUTOFF,
            );
            expected.reverse();
            let expected = String::from_utf8(expected).unwrap();

            let b: Base = base.try_into().unwrap();
            assert!(a.to_string_base(b) == expected);
            let negative = (-a).to_string_base(b);
            assert!(negative.strip_prefix('-') == Some(expected.as_str()));
        }
    }

    #[test]
    fn pow2_aligned_from_least_significant_digit() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(i128::MIN, i128::MAX);
        let mut values = alloc::vec![
            1,
            -1,
            Digit::MAX as i128,
            -(Digit::MAX as i128),
            Digit::MAX as i128 + 1,
            DDigit::MAX as i128,
            i128::MAX,
            i128::MIN
        ];
        for _ in 0..1000 {
            values.push(die.sample(&mut rng));
        }
        for value in values {
            if value == 0 {
                continue;
            }
            let a = Arbi::from(value);
            for (base, base_digit_bits) in [(2u8, 1), (4, 2), (16, 4)] {
                let mut bytes = Vec::new();
                a.process_digits_base_pow2_aligned(
                    &mut bytes,
                    base_digit_bits,
                    (1 << base_digit_bits) - 1,
                    BASE_DIGITS_LOWER_BYTES,
                    false,
                );
                assert_eq!(
                    String::from_utf8(bytes).unwrap(),
                    value.to_string_base(Base::new(base).unwrap())
                );
            }
        }
    }

    #[test]
    fn uppercase_digits() {
        // 35 * 36 + 10
        let a = Arbi::from(1270);
        let b36 = Base::new(36).unwrap();
        assert_eq!(a.to_string_base_(b36, false), "ZA");
        assert_eq!(a.to_string_base_(b36, true), "za");
        assert_eq!((-a).to_string_base_(b36, false), "-ZA");
        assert_eq!(Arbi::zero().to_string_base_(b36, false), "0");

        for value in [i128::MIN, -1, 1, DDigit::MAX as i128, i128::MAX] {
            let a = Arbi::from(value);
            for base in (3u8..=36).filter(|b| !b.is_power_of_two()) {
                let base = Base::new(base).unwrap();
                assert_eq!(
                    a.to_string_base_(base, false),
                    value.to_string_base(base).to_ascii_uppercase()
                );
            }
        }
    }

    #[test]
    #[should_panic(expected = "`radix` is not an integer in [2, 36]")]
    fn to_string_radix_panics_on_invalid_radix() {
        Arbi::from(123).to_string_radix(37);
    }
}
