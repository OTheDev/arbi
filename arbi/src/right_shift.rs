use crate::digits::{DigitBuf, Digits};
use crate::macros::for_all_ints;
use crate::ops::shr::impls::s_ishr;
use crate::{Arbi, BitCount, Digit, Vec};
use core::ops::{Shr, ShrAssign};

impl Arbi {
    /// Digits from which `s_ishr()` is used rather than `dslice_rshift()`.
    const RSHIFT_VECTOR_THRESHOLD: usize = 8;

    pub(crate) fn dslice_rshift(digits: &mut [Digit], bits: u32) -> Digit {
        debug_assert!(!digits.is_empty());
        debug_assert!((1..Digit::BITS).contains(&bits));

        let com_bits = Digit::BITS - bits;

        let out = digits[0] << com_bits;
        let mut shifted = digits[0] >> bits;
        for i in 1..digits.len() {
            digits[i - 1] = shifted | (digits[i] << com_bits);
            shifted = digits[i] >> bits;
        }
        digits[digits.len() - 1] = shifted;

        out
    }

    pub(crate) fn dslice_trimmed_size(digits: &[Digit], size: usize) -> usize {
        digits[..size]
            .iter()
            .rposition(|&x| x != 0)
            .map_or(0, |pos| pos + 1)
    }

    pub(crate) fn arithmetic_rshift(&mut self, bits: BitCount) {
        if let Some(digits) = Self::arithmetic_rshift_inline(self, bits) {
            self.vec.assign_three(digits);
            return;
        }
        let dig_shift: usize = (bits / Digit::BITS as BitCount)
            .try_into()
            .unwrap_or(usize::MAX);
        if self.size().saturating_sub(dig_shift) < Self::RSHIFT_VECTOR_THRESHOLD
        {
            self.arithmetic_rshift_with(bits, |digits, bit_shift| {
                Self::dslice_rshift(digits, bit_shift);
            });
        } else {
            self.arithmetic_rshift_long(bits);
        }
    }

    #[inline(never)]
    fn arithmetic_rshift_long(&mut self, bits: BitCount) {
        self.arithmetic_rshift_with(bits, |digits, bit_shift| {
            s_ishr(digits, bit_shift);
        });
    }

    /// `ishr(digits, bit_shift)` shifts `digits` right inplace by
    /// 0 < `bit_shift` < Digit::BITS bits.
    #[inline(always)]
    fn arithmetic_rshift_with<F: Fn(&mut [Digit], u32)>(
        &mut self,
        bits: BitCount,
        ishr: F,
    ) {
        if self.is_zero() {
            return;
        }

        let is_neg = self.is_negative();

        let dig_shift = (bits / Digit::BITS as BitCount)
            .try_into()
            .unwrap_or(usize::MAX); // `new_size` will be 0 if dig_shift is MAX
        let bit_shift = (bits % Digit::BITS as BitCount) as u32;

        let mut new_size = self.size().saturating_sub(dig_shift);
        if new_size == 0 {
            if is_neg {
                self.make_one(true); // a
            } else {
                self.make_zero(); // b
            }
            return;
        }

        let correction_needed =
            is_neg && Self::rshift_is_inexact(&self.vec, dig_shift, bit_shift);

        if dig_shift > 0 {
            self.vec.copy_within(dig_shift.., 0);
        }

        if bit_shift > 0 {
            ishr(&mut self.vec[..new_size], bit_shift);
            if self.vec[new_size - 1] == 0 {
                new_size -= 1;
            }
        }

        self.vec.truncate(new_size);

        if correction_needed {
            Self::increment_magnitude(&mut self.vec);
        }

        self.set_negative(is_neg);
        self.trim();
    }

    /// If some of the low `dig_shift * Digit::BITS + bit_shift` bits of
    /// `digits` is set.
    fn rshift_is_inexact(
        digits: &[Digit],
        dig_shift: usize,
        bit_shift: u32,
    ) -> bool {
        let mask = ((1 as Digit) << bit_shift) - 1;
        (digits[dig_shift] & mask) != 0
            || (Self::dslice_trimmed_size(&digits[..dig_shift], dig_shift) != 0)
    }

    /// Add 1 to magnitude
    fn increment_magnitude<V: DigitBuf>(vec: &mut V) {
        let mut carry: Digit = 1;
        for digit in vec.iter_mut() {
            *digit = digit.wrapping_add(carry);
            carry = Digit::from(*digit == 0);
            if carry == 0 {
                break;
            }
        }
        if carry > 0 {
            vec.push(carry);
        }
    }

    /// Digits of floor(x / 2^e) are pushed/extended onto `to`, except for the
    /// last digit (0 possible), which is returned.
    ///
    /// 0 < e < Digit::BITS.
    fn extend_with_shr(
        to: &mut impl Extend<Digit>,
        x: &[Digit],
        e: u32,
    ) -> Digit {
        debug_assert!(e > 0 && e < Digit::BITS);
        let compl_e = Digit::BITS - e;
        let mut carry: Digit = x[0] >> e;
        to.extend(x[1..].iter().map(|&x_i| {
            let digit = (x_i << compl_e) | carry;
            carry = x_i >> e;
            digit
        }));
        carry
    }

    /// Digits of floor(x / 2^e), plus one if `round_up`, are pushed/extended
    /// onto `to`, an empty buffer.
    ///
    /// `to` will not have a MSD that is zero.
    ///
    /// 0 <= e < Digit::BITS.
    #[inline(always)]
    fn extend_with_rshifted<V: DigitBuf>(
        to: &mut V,
        x: &[Digit],
        e: u32,
        round_up: bool,
    ) {
        if e == 0 {
            to.extend_from_slice(x);
        } else {
            let top = Self::extend_with_shr(to, x, e);
            if top != 0 {
                to.push(top);
            }
        }
        if round_up {
            Self::increment_magnitude(to);
        }
    }

    /// Return the three digits (least significant first) of
    /// |floor(x / 2^{bits})|, if |x| is stored inline with at most two digits
    /// and `bits` is less than the width of a double digit. The sign of the
    /// result is that of x.
    #[inline(always)]
    fn arithmetic_rshift_inline(
        x: &Self,
        bits: BitCount,
    ) -> Option<[Digit; 3]> {
        let magnitude = x.vec.as_inline()?;
        if bits >= 2 * Digit::BITS as BitCount {
            return None;
        }
        let bits = bits as u32;
        if bits < Digit::BITS {
            let (x_0, x_1) =
                (magnitude as Digit, (magnitude >> Digit::BITS) as Digit);
            let rest = Digit::BITS - 1 - bits;
            let round_up = x.is_negative() && (x_0 << 1 << rest) != 0;
            let (low, carry) = ((x_0 >> bits) | (x_1 << 1 << rest))
                .overflowing_add(round_up as Digit);
            return Some([low, (x_1 >> bits) + carry as Digit, 0]);
        }
        let mut shifted = magnitude >> bits;
        // Round towards neg inf
        if x.is_negative() && (shifted << bits) != magnitude {
            shifted += 1;
        }
        Some([shifted as Digit, (shifted >> Digit::BITS) as Digit, 0])
    }

    /// Returns floor(x / (2 ** bits)), allocated once at its final size.
    #[inline]
    pub(crate) fn arithmetic_rshift_ref(x: &Self, bits: BitCount) -> Self {
        if let Some(digits) = Self::arithmetic_rshift_inline(x, bits) {
            return Self::from_parts(
                Digits::from_three(digits),
                x.is_negative(),
            );
        }
        Self::arithmetic_rshift_ref_general(x, bits)
    }

    fn arithmetic_rshift_ref_general(x: &Self, bits: BitCount) -> Self {
        let (digits, neg): (&[Digit], bool) = (&x.vec, x.is_negative());
        let dig_shift: usize = (bits / Digit::BITS as BitCount)
            .try_into()
            .unwrap_or(usize::MAX);
        let bit_shift = (bits % Digit::BITS as BitCount) as u32;
        if dig_shift >= digits.len() {
            return if neg { Self::neg_one() } else { Self::zero() };
        }

        let src = &digits[dig_shift..];
        // Round towards neg inf
        let round_up =
            neg && Self::rshift_is_inexact(digits, dig_shift, bit_shift);
        if src.len() <= Digits::INLINE_CAPACITY {
            return Self::rshifted_inline(src, neg, bit_shift, round_up);
        }
        let mut vec = Vec::with_capacity(src.len());
        Self::extend_with_rshifted(&mut vec, src, bit_shift, round_up);
        let neg = neg && !vec.is_empty();
        Self {
            vec: Digits::on_heap(vec, neg),
        }
    }

    #[inline(never)]
    fn rshifted_inline(
        src: &[Digit],
        neg: bool,
        bit_shift: u32,
        round_up: bool,
    ) -> Self {
        let mut ret = Self::zero();
        Self::extend_with_rshifted(&mut ret.vec, src, bit_shift, round_up);
        ret.set_negative(neg && !ret.vec.is_empty());
        ret
    }
}

/* !impl_shr_integral */
macro_rules! impl_shr_integral {
    ($($bitcount:ty),*) => {
        $(

/// Return an integer representing this integer right-shifted `rhs` bit
/// positions.
///
/// This is an arithmetic right shift with sign extension.
///
/// Mathematically, the value of the resulting integer is \\(
/// \frac{x}{2^{\text{shift}}} \\), rounded down:
/// \\[
///     \left\lfloor \frac{x}{2^{\text{shift}}} \right\rfloor
/// \\]
/// where \\( x \\) is the big integer.
///
/// The right-hand-side (RHS) of a right shift operation can be a nonnegative
/// value of any primitive integer type.
///
/// # Panics
/// Panics if `rhs` is negative.
///
/// # Note
/// Right-shifting a reference to an `Arbi` (`&Arbi`) allocates the result. To
/// avoid the allocation, prefer using the in-place right-shift operator
/// `>>=` on a mutable reference (`&mut Arbi`), or the move-based right-shift
/// operator `>>` on an `Arbi` instance.
///
/// # Examples
/// ```
/// use arbi::Arbi;
/// let mut a = Arbi::from(-987654321);
/// // In-place
/// a >>= 1;
/// assert_eq!(a, -493827161);
/// // Also in-place
/// a = a >> 1;
/// assert_eq!(a, -246913581);
/// // Allocates the result
/// a = &a >> 1;
/// assert_eq!(a, -123456791);
/// ```
///
/// Negative shifts cause a panic:
/// ```should_panic
/// use arbi::Arbi;
/// let _ = Arbi::zero() >> -1;
/// ```
///
/// # Complexity
/// \\( O(n) \\)
impl Shr<$bitcount> for &Arbi {
    type Output = Arbi;
    #[allow(unused_comparisons)]
    #[inline]
    fn shr(self, rhs: $bitcount) -> Arbi {
        assert!(rhs >= 0, "Only nonnegative shifts are supported");
        Arbi::arithmetic_rshift_ref(self, rhs.try_into().unwrap_or(BitCount::MAX))
    }
}

/// See, for example, [`impl Shr<u32> for &Arbi`](#impl-Shr<u32>-for-%26Arbi).
impl<'a> Shr<&'a $bitcount> for &Arbi {
    type Output = Arbi;
    fn shr(self, rhs: &'a $bitcount) -> Arbi {
        self >> *rhs
    }
}

/// See, for example, [`impl Shr<u32> for &Arbi`](#impl-Shr<u32>-for-%26Arbi).
impl Shr<$bitcount> for Arbi {
    type Output = Arbi;
    #[allow(unused_comparisons)]
    fn shr(mut self, rhs: $bitcount) -> Arbi {
        assert!(rhs >= 0, "Only nonnegative shifts are supported");
        if let Some(digits) = Arbi::arithmetic_rshift_inline(
            &self,
            rhs.try_into().unwrap_or(BitCount::MAX),
        ) {
            return Arbi::from_parts(Digits::from_three(digits), self.is_negative());
        }
        self >>= rhs;
        self
    }
}

/// See, for example, [`impl Shr<u32> for &Arbi`](#impl-Shr<u32>-for-%26Arbi).
impl Shr<&$bitcount> for Arbi {
    type Output = Arbi;
    fn shr(self, rhs: &$bitcount) -> Arbi {
        self >> *rhs
    }
}

/// See, for example, [`impl Shr<u32> for &Arbi`](#impl-Shr<u32>-for-%26Arbi).
impl ShrAssign<$bitcount> for Arbi {
    #[allow(unused_comparisons)]
    fn shr_assign(&mut self, rhs: $bitcount) {
        assert!(rhs >= 0, "Only nonnegative shifts are supported");
        self.arithmetic_rshift(rhs.try_into().unwrap_or(BitCount::MAX));
    }
}

/// See, for example, [`impl Shr<u32> for &Arbi`](#impl-Shr<u32>-for-%26Arbi).
impl ShrAssign<&$bitcount> for Arbi {
    fn shr_assign(&mut self, rhs: &$bitcount) {
        *self >>= *rhs;
    }
}

        )*
    };
}
/* impl_shr_integral! */

for_all_ints!(impl_shr_integral);

#[cfg(test)]
mod test_arithmetic_rshift {
    #[cfg(not(target_pointer_width = "64"))]
    use crate::util::qdigit::get_uniform_sqdigit_die;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    #[cfg(not(target_pointer_width = "64"))]
    use crate::SQDigit;
    use crate::{Arbi, Assign, BitCount, DDigit, Digit, SDDigit, SDigit};
    #[cfg(not(target_pointer_width = "64"))]
    use alloc::vec;

    #[test]
    fn test_mark_a() {
        let mut a = Arbi::from(i128::MIN);
        a.arithmetic_rshift(128);
        assert_eq!(a, -1);

        a.assign(i128::MIN);
        a.arithmetic_rshift(BitCount::MAX);
        assert_eq!(a, -1);
    }

    #[test]
    fn test_mark_b() {
        let mut a = Arbi::from(u128::MAX);
        a.arithmetic_rshift(128);
        assert_eq!(a, 0);

        a.assign(u128::MAX);
        a.arithmetic_rshift(BitCount::MAX);
        assert_eq!(a, 0);
    }

    #[test]
    fn test_correction_needed_with_empty_vec() {
        let mut a = Arbi::from(-207774159847821504_i64);
        a.arithmetic_rshift(58);
        assert_eq!(a, -1);
    }

    #[cfg(not(target_pointer_width = "64"))]
    #[test]
    fn test_correction_needed_with_nonempty_vec() {
        let mut a = Arbi::from(-128965486767644366027235583800544990179_i128);
        a.arithmetic_rshift(1);
        assert_eq!(a, -64482743383822183013617791900272495090_i128);

        a.assign(-99215550095170700947331081298107047598_i128);
        a.arithmetic_rshift(2);
        assert_eq!(a, -24803887523792675236832770324526761900_i128);

        a.assign(-7385860160935551244_i64);
        a.arithmetic_rshift(3);
        assert_eq!(a, -923232520116943906_i64);

        let mut a =
            Arbi::from_digits(vec![0xFFFFFFFF, 0x00000000, 0xFFFFFFFF], true);
        a.arithmetic_rshift(1);
        assert_eq!(
            a,
            Arbi::from_digits(vec![0x80000000, 0x80000000, 0x7fffffff], true)
        );
    }

    #[test]
    fn right_shift_smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die_sd = get_uniform_die(SDigit::MIN, SDigit::MAX);
        let die_sdd = get_uniform_die(SDDigit::MIN, SDDigit::MAX);
        #[cfg(not(target_pointer_width = "64"))]
        let die_sqd = get_uniform_sqdigit_die(SQDigit::MIN, SQDigit::MAX);

        for _ in i16::MIN..i16::MAX {
            let r = die_sd.sample(&mut rng);
            for shift in 0..(Digit::BITS as BitCount) {
                let mut a = Arbi::from(r);
                a.arithmetic_rshift(shift);
                assert_eq!(
                    a,
                    r >> shift,
                    "Right shift failed r = {r}, shift = {shift}"
                );
            }

            let r = die_sdd.sample(&mut rng);
            for shift in 0..(2 * Digit::BITS as BitCount) {
                let mut a = Arbi::from(r);
                a.arithmetic_rshift(shift);
                assert_eq!(a, r >> shift);
            }

            #[cfg(not(target_pointer_width = "64"))]
            {
                let r = die_sqd.sample(&mut rng);
                for shift in 0..(4 * Digit::BITS as BitCount) {
                    let mut a = Arbi::from(r);
                    a.arithmetic_rshift(shift);
                    assert_eq!(a, r >> shift as u32);
                }
            }
        }
    }

    #[cfg(not(target_pointer_width = "64"))]
    #[test]
    fn test_correction_with_nonzero_carries_within_loop() {
        // 2-digit number with carries
        let mut a = Arbi::from_digits(vec![0xFFFFFFFF, 1], true);
        assert_eq!(a, -0x1FFFFFFFF_i64);
        a.arithmetic_rshift(1);
        assert_eq!(a, Arbi::from_digits(vec![0, 1], true));
        assert_eq!(a, -0x100000000_i64);

        // 3-digit number with carries
        let mut b = Arbi::from_digits(vec![0xFFFFFFFF, 0xFFFFFFFF, 1], true);
        assert_eq!(b, -0x1FFFFFFFFFFFFFFFF_i128);
        b.arithmetic_rshift(1);
        assert_eq!(b, Arbi::from_digits(vec![0, 0, 1], true));
        assert_eq!(b, -18446744073709551616_i128);
    }

    #[cfg(not(target_pointer_width = "64"))]
    #[test]
    fn test_edge_shifts() {
        let mut a = Arbi::from_digits(vec![0xFFFFFFFF, 0x1], true);
        a.arithmetic_rshift(31);
        assert_eq!(a, Arbi::from_digits(vec![0x4], true));

        let mut b = Arbi::from_digits(vec![0xFFFFFFFF, 0xFFFFFFFF], true);
        b.arithmetic_rshift(33);
        assert_eq!(b, Arbi::from_digits(vec![0x80000000], true));

        let mut c =
            Arbi::from_digits(vec![0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF], true);
        c.arithmetic_rshift(65);
        assert_eq!(c, Arbi::from_digits(vec![0x80000000], true));

        let mut d = Arbi::from_digits(vec![0x1], true);
        d.arithmetic_rshift(1);
        assert_eq!(d, Arbi::from_digits(vec![0x1], true));
    }

    #[test]
    fn test_right_shift_to_zero_more_than_max_bits() {
        let a = Arbi::from(123456789) >> (Arbi::MAX_BITS + 1);
        assert_eq!(a, 0);

        let a = Arbi::from(-123456789) >> (Arbi::MAX_BITS + 1);
        assert_eq!(a, -1);
    }

    #[test]
    fn test_right_shift_to_zero_max_bits() {
        let a = Arbi::from(123456789) >> Arbi::MAX_BITS;
        assert_eq!(a, 0);

        let a = Arbi::from(-123456789) >> Arbi::MAX_BITS;
        assert_eq!(a, -1);
    }

    #[test]
    #[should_panic = "Only nonnegative shifts are supported"]
    fn test_negative_shift_panics() {
        let _ = Arbi::zero() >> -1;
    }

    #[test]
    fn test_right_shift_assign() {
        let mut zero = Arbi::zero();
        zero >>= 1;
        assert_eq!(zero, 0);

        let mut a = Arbi::from(Digit::MAX as DDigit * 2);
        a >>= Digit::BITS as BitCount;
        assert_eq!(a, 1);

        let mut a = Arbi::from(3619132862646584885328_u128);
        a >>= 1;
        assert_eq!(a, 1809566431323292442664_u128);
        a >>= 21;
        assert_eq!(a, 862868514691969_u64);
        a >>= 50;
        assert_eq!(a, 0);

        let mut a = Arbi::from(16);
        a >>= 3;
        assert_eq!(a, 2);

        let mut a = Arbi::from(4);
        a >>= 4;
        assert_eq!(a, 0);
    }

    #[test]
    fn test_right_shift() {
        assert_eq!(Arbi::zero() >> 1, 0);
        assert_eq!(Arbi::from(Digit::MAX as DDigit * 2) >> Digit::BITS, 1);
        assert_eq!(
            Arbi::from_str_base(
                "3619132862646584885328",
                10.try_into().unwrap()
            )
            .unwrap()
                >> 1,
            Arbi::from_str_base(
                "1809566431323292442664",
                10.try_into().unwrap()
            )
            .unwrap()
        );

        let pos = Arbi::from(16);
        assert_eq!(&pos >> 3, 2);
        assert_eq!(&pos >> 0, 16);
        assert_eq!(&pos >> (Digit::BITS * 2), 0);

        let neg = Arbi::from(-16);
        assert_eq!(&neg >> 2, -4);
        assert_eq!(&neg >> 0, -16);
        assert_eq!(&neg >> (Digit::BITS * 2), -1);

        let mon = Arbi::neg_one();
        assert_eq!(&mon >> 0, -1);
        assert_eq!((&mon) >> 1, -1);
        assert_eq!(&mon >> (Digit::BITS + 1), -1);
    }

    #[test]
    fn test_right_shift_smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(SDDigit::MIN, SDDigit::MAX);

        for i in i16::MIN..i16::MAX {
            let r: SDDigit = die.sample(&mut rng);

            for shift in 0..=((2 * Digit::BITS) - 1) {
                assert_eq!(
                    Arbi::from(r) >> shift,
                    r >> shift,
                    "Shift = {}, r = {}, Arbi = {}, i = {}",
                    shift,
                    r,
                    Arbi::from(r) >> shift,
                    i
                );
            }
        }
    }

    #[test]
    fn all_forms_match_floor_division_by_power_of_two() {
        use crate::util::test::random_arbi;
        let bits = Digit::BITS as usize;
        let sizes = [
            0,
            1,
            bits - 1,
            bits,
            bits + 1,
            2 * bits,
            3 * bits + 8,
            7 * bits,
            8 * bits,
            9 * bits - 1,
            15 * bits + 1,
            16 * bits,
            17 * bits,
            31 * bits,
            32 * bits,
            33 * bits + 7,
            65 * bits,
            100 * bits + 3,
        ];
        let shifts = [
            0,
            1,
            5,
            bits - 1,
            bits,
            bits + 1,
            2 * bits,
            3 * bits + 13,
            8 * bits + 1,
            32 * bits,
            33 * bits + 1,
            101 * bits,
        ];
        for &size in &sizes {
            for &shift in &shifts {
                let a = random_arbi(size);
                let mut power = Arbi::zero();
                power.vec.resize(shift / bits, 0);
                power.vec.push((1 as Digit) << (shift % bits));
                let b = &a << shift;
                for a in [a.negate_ref(), a, b.negate_ref(), b] {
                    let expected = a.divrem_floor_ref(&power).0;
                    let by_ref = &a >> shift;
                    assert_eq!(by_ref, expected, "a = {}, s = {}", a, shift);
                    assert!(!by_ref.is_zero() || !by_ref.is_negative());
                    assert_eq!(a.clone() >> shift, expected);
                    let mut x = a.clone();
                    x >>= shift;
                    assert_eq!(x, expected, "a = {}, s = {}", a, shift);
                }
            }
        }
    }

    #[test]
    fn reference_shifted_by_more_than_max_bits() {
        assert_eq!(&Arbi::from(-5) >> u128::MAX, -1);
        assert_eq!(&Arbi::from(5) >> u128::MAX, 0);
        assert_eq!(&Arbi::zero() >> 3, 0);
        let mut a: Arbi = Arbi::one() << (2 * Digit::BITS);
        a -= 1;
        a.negate_mut();
        assert_eq!(&a >> 0, a);
        assert_eq!(&a >> 1, -(Arbi::one() << (2 * Digit::BITS - 1)));
    }

    #[test]
    #[should_panic = "Only nonnegative shifts are supported"]
    fn test_negative_shift_of_reference_panics() {
        let _ = &Arbi::one() >> -1;
    }

    #[test]
    fn test_shr_by_reference_to_shift_amount() {
        macro_rules! check {
            ($($t:ty),*) => {$(
                for (value, shift) in [
                    (0_i128, 5_u8),
                    (1, 77),
                    (-1, 77),
                    (0x1234_5678_9abc, 77),
                    (-0x1234_5678_9abc, 77),
                    (i128::MAX / 3, 0),
                    (i128::MIN / 3, 1),
                    (i128::MIN, 101),
                ] {
                    let expected = value >> shift;
                    let shift = shift as $t;
                    let a = Arbi::from(value);
                    assert_eq!(&a >> &shift, expected);
                    assert_eq!(a.clone() >> &shift, expected);
                    let mut b = a.clone();
                    b >>= &shift;
                    assert_eq!(b, expected);
                }
            )*};
        }
        check!(i8, u8, i16, u16, i32, u32, i64, u64, i128, u128, isize, usize);
    }
}
