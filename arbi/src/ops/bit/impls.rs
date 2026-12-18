use crate::digits::{DigitBuf, Digits};
use crate::ops::add::impls::s_as_ddigit;
use crate::util::view::ArbiLikeView;
use crate::{Arbi, Assign, DDigit, Digit};

#[derive(Debug, Copy, Clone)]
pub enum BitwiseOp {
    And,
    Ior,
    Xor,
}

struct TwosComplement {
    mask: Digit,
    carry: bool,
}

impl TwosComplement {
    #[inline(always)]
    fn new(negative: bool) -> Self {
        Self {
            mask: if negative { Digit::MAX } else { 0 },
            carry: negative,
        }
    }

    #[inline(always)]
    fn next(&mut self, digit: Digit) -> Digit {
        let inverted = digit ^ self.mask;
        let converted = inverted.wrapping_add(Digit::from(self.carry));
        self.carry &= inverted == Digit::MAX;
        converted
    }
}

/// Whether x op y is negative, given whether x and y are.
#[inline(always)]
fn result_is_negative(x_neg: bool, y_neg: bool, op: BitwiseOp) -> bool {
    match op {
        BitwiseOp::And => x_neg & y_neg,
        BitwiseOp::Ior => x_neg | y_neg,
        BitwiseOp::Xor => x_neg ^ y_neg,
    }
}

/// The number of digits x op y can have, before a carry out of them
#[inline(always)]
fn result_size(
    longer: usize,
    shorter: usize,
    shorter_neg: bool,
    op: BitwiseOp,
) -> usize {
    match (op, shorter_neg) {
        (BitwiseOp::And, false) | (BitwiseOp::Ior, true) => shorter,
        _ => longer,
    }
}

/// Replace the digits of x in `z` with those of x op y.
#[inline(always)]
fn combine_into_first(
    z: &mut [Digit],
    y: &[Digit],
    [x_neg, y_neg, z_neg]: [bool; 3],
    f: impl Fn(Digit, Digit) -> Digit,
) -> bool {
    let mut x_form = TwosComplement::new(x_neg);
    let mut y_form = TwosComplement::new(y_neg);
    let mut z_form = TwosComplement::new(z_neg);

    // While a one is carried, which rarely passes the first digit
    let mut carried = 0;
    while carried < z.len() && (x_form.carry | y_form.carry | z_form.carry) {
        let y_digit = y.get(carried).copied().unwrap_or(0);
        z[carried] =
            z_form.next(f(x_form.next(z[carried]), y_form.next(y_digit)));
        carried += 1;
    }

    // The rest, without carries
    let (x_mask, y_mask, z_mask) = (x_form.mask, y_form.mask, z_form.mask);
    let z = &mut z[carried..];
    let y = y.get(carried..).unwrap_or(&[]);
    let (z_lo, z_hi) = z.split_at_mut(z.len().min(y.len()));
    for (z_digit, &y_digit) in z_lo.iter_mut().zip(y) {
        *z_digit = f(*z_digit ^ x_mask, y_digit ^ y_mask) ^ z_mask;
    }
    for z_digit in z_hi {
        *z_digit = f(*z_digit ^ x_mask, y_mask) ^ z_mask;
    }
    z_form.carry
}

/// As [`combine_into_first()`].
///
/// Assumes num_digits(x) >= num_digits(z) >= num_digits(y)
#[inline(always)]
fn combine_into(
    z: &mut [Digit],
    x: &[Digit],
    y: &[Digit],
    [x_neg, y_neg, z_neg]: [bool; 3],
    f: impl Fn(Digit, Digit) -> Digit,
) -> bool {
    debug_assert!(x.len() >= z.len() && z.len() >= y.len());
    let mut x_form = TwosComplement::new(x_neg);
    let mut y_form = TwosComplement::new(y_neg);
    let mut z_form = TwosComplement::new(z_neg);

    // While a one is carried, which is seldom past the first digit
    let mut carried = 0;
    while carried < z.len() && (x_form.carry | y_form.carry | z_form.carry) {
        let y_digit = y.get(carried).copied().unwrap_or(0);
        z[carried] =
            z_form.next(f(x_form.next(x[carried]), y_form.next(y_digit)));
        carried += 1;
    }

    // The rest, without carries
    let (x_mask, y_mask, z_mask) = (x_form.mask, y_form.mask, z_form.mask);
    let (z, x) = (&mut z[carried..], &x[carried..]);
    let y = y.get(carried..).unwrap_or(&[]);
    let (z_lo, z_hi) = z.split_at_mut(y.len());
    let (x_lo, x_hi) = x.split_at(y.len());
    for ((z_digit, &x_digit), &y_digit) in z_lo.iter_mut().zip(x_lo).zip(y) {
        *z_digit = f(x_digit ^ x_mask, y_digit ^ y_mask) ^ z_mask;
    }
    for (z_digit, &x_digit) in z_hi.iter_mut().zip(x_hi) {
        *z_digit = f(x_digit ^ x_mask, y_mask) ^ z_mask;
    }
    z_form.carry
}

/// [`combine_into_first()`] for `op`, with a loop for each operation.
#[inline]
fn bitwise_op_into_first(
    z: &mut [Digit],
    y: &[Digit],
    signs: [bool; 3],
    op: BitwiseOp,
) -> bool {
    match op {
        BitwiseOp::And => combine_into_first(z, y, signs, |a, b| a & b),
        BitwiseOp::Ior => combine_into_first(z, y, signs, |a, b| a | b),
        BitwiseOp::Xor => combine_into_first(z, y, signs, |a, b| a ^ b),
    }
}

/// [`combine_into()`] for `op`, with a loop for each operation.
#[inline]
fn bitwise_op_into(
    z: &mut [Digit],
    x: &[Digit],
    y: &[Digit],
    signs: [bool; 3],
    op: BitwiseOp,
) -> bool {
    match op {
        BitwiseOp::And => combine_into(z, x, y, signs, |a, b| a & b),
        BitwiseOp::Ior => combine_into(z, x, y, signs, |a, b| a | b),
        BitwiseOp::Xor => combine_into(z, x, y, signs, |a, b| a ^ b),
    }
}

#[inline]
fn inplace_bitwise_op_nonneg(x: &mut Digits, y: &[Digit], op: BitwiseOp) {
    let x_size = x.len();
    let y_size = y.len();
    let common = if x_size < y_size { x_size } else { y_size };

    // Common digits
    let x_common = &mut x[..common];
    let y_common = &y[..common];
    match op {
        BitwiseOp::And => {
            for j in 0..common {
                x_common[j] &= y_common[j];
            }
        }
        BitwiseOp::Ior => {
            for j in 0..common {
                x_common[j] |= y_common[j];
            }
        }
        BitwiseOp::Xor => {
            for j in 0..common {
                x_common[j] ^= y_common[j];
            }
        }
    }

    // Larger operand
    match op {
        // z & 0 = 0
        BitwiseOp::And => x.truncate(common),
        // z | 0 = z ^ 0 = z
        BitwiseOp::Ior | BitwiseOp::Xor => {
            if y_size > x_size {
                x.extend_from_slice(&y[common..]);
            }
        }
    }
}

#[inline]
fn assign_bitwise_op_nonneg<V: DigitBuf>(
    z: &mut V,
    x: &[Digit],
    y: &[Digit],
    op: BitwiseOp,
) {
    debug_assert!(x.len() >= y.len());
    let (x_lo, x_hi) = x.split_at(y.len());
    z.clear();
    match op {
        BitwiseOp::And => {
            z.extend(x_lo.iter().zip(y).map(|(a, b)| a & b));
        }
        BitwiseOp::Ior => {
            z.reserve(x.len());
            z.extend(x_lo.iter().zip(y).map(|(a, b)| a | b));
            z.extend_from_slice(x_hi);
        }
        BitwiseOp::Xor => {
            z.reserve(x.len());
            z.extend(x_lo.iter().zip(y).map(|(a, b)| a ^ b));
            z.extend_from_slice(x_hi);
        }
    }
}

/// x op y, for double digits.
#[inline(always)]
fn s_bitwise_op_ddigits(x: DDigit, y: DDigit, op: BitwiseOp) -> [Digit; 3] {
    let z = match op {
        BitwiseOp::And => x & y,
        BitwiseOp::Ior => x | y,
        BitwiseOp::Xor => x ^ y,
    };
    [z as Digit, (z >> Digit::BITS) as Digit, 0]
}

macro_rules! inplace_bitwise_op {
    ($self:expr, $other:expr, $op:expr) => {{
        if !$self.is_negative() && !$other.is_negative() {
            if let (Some(x), Some(y)) =
                ($self.vec.as_inline(), s_as_ddigit(&$other.vec))
            {
                $self.vec.assign_three(s_bitwise_op_ddigits(x, y, $op));
                return;
            }
            inplace_bitwise_op_nonneg(&mut $self.vec, &$other.vec, $op);
            $self.trim();
            return;
        }
        if $other.is_zero() {
            if let BitwiseOp::And = $op {
                $self.make_zero();
            }
            return;
        }
        if $self.is_zero() {
            if let BitwiseOp::Ior | BitwiseOp::Xor = $op {
                $self.assign($other);
            }
            return;
        }
        $self.inplace_bitwise_op_signed(&$other.vec, $other.is_negative(), $op);
    }};
}

impl Arbi {
    /// x op y, if both are nonnegative and stored inline, in which case no
    /// memory allocation occurs.
    #[inline(always)]
    pub(crate) fn bitwise_op_inline(
        x: &Arbi,
        y: &Arbi,
        op: BitwiseOp,
    ) -> Option<Arbi> {
        if x.is_negative() || y.is_negative() {
            return None;
        }
        let (x, y) = (x.vec.as_inline()?, y.vec.as_inline()?);
        Some(Arbi::from_parts(
            Digits::from_three(s_bitwise_op_ddigits(x, y, op)),
            false,
        ))
    }

    /// x op y, as a new integer.
    pub(crate) fn bitwise_op_ref(x: &Arbi, y: &Arbi, op: BitwiseOp) -> Arbi {
        let capacity = if x.is_negative() || y.is_negative() {
            let z_is_neg =
                result_is_negative(x.is_negative(), y.is_negative(), op);
            x.size().max(y.size()) + usize::from(z_is_neg)
        } else {
            match op {
                BitwiseOp::And => x.size().min(y.size()),
                BitwiseOp::Ior | BitwiseOp::Xor => x.size().max(y.size()),
            }
        };
        let mut ret = Arbi::with_capacity(capacity);
        ret.assign_bitwise_operation(x, y, op);
        ret
    }

    pub(crate) fn inplace_bitwise_op(&mut self, other: &Arbi, op: BitwiseOp) {
        inplace_bitwise_op!(self, other, op);
    }

    pub(crate) fn assign_bitwise_operation(
        &mut self,
        x: &Arbi,
        y: &Arbi,
        op: BitwiseOp,
    ) {
        let (x, y, x_size, y_size): (&Arbi, &Arbi, usize, usize) =
            if x.size() < y.size() {
                (y, x, y.size(), x.size())
            } else {
                (x, y, x.size(), y.size())
            };
        if !x.is_negative() && !y.is_negative() {
            if let (Some(x), Some(y)) = (x.vec.as_inline(), y.vec.as_inline()) {
                self.vec.assign_three(s_bitwise_op_ddigits(x, y, op));
                self.set_negative(false);
                return;
            }
            match self.vec.as_mut_vec() {
                Some(vec) => assign_bitwise_op_nonneg(vec, &x.vec, &y.vec, op),
                None => {
                    assign_bitwise_op_nonneg(&mut self.vec, &x.vec, &y.vec, op)
                }
            }
            self.set_negative(false);
            self.trim();
            return;
        }
        if y_size == 0 {
            match op {
                BitwiseOp::And => self.make_zero(),
                _ => self.assign(x),
            }
            return;
        }
        let signs @ [_, y_neg, z_neg] = {
            let (x_neg, y_neg) = (x.is_negative(), y.is_negative());
            [x_neg, y_neg, result_is_negative(x_neg, y_neg, op)]
        };
        let z_size = result_size(x_size, y_size, y_neg, op);
        self.vec.resize(z_size, 0);
        let carry = bitwise_op_into(&mut self.vec, &x.vec, &y.vec, signs, op);
        self.finish_bitwise_op(z_neg, carry);
    }

    /// self op= y, for operands that are not both nonnegative.
    fn inplace_bitwise_op_signed(
        &mut self,
        y: &[Digit],
        y_neg: bool,
        op: BitwiseOp,
    ) {
        let (x_size, x_neg) = (self.size(), self.is_negative());
        let z_neg = result_is_negative(x_neg, y_neg, op);
        let z_size = if x_size >= y.len() {
            result_size(x_size, y.len(), y_neg, op)
        } else {
            result_size(y.len(), x_size, x_neg, op)
        };
        if z_size != x_size {
            self.vec.resize(z_size, 0);
        }
        let signs = [x_neg, y_neg, z_neg];
        let carry = bitwise_op_into_first(&mut self.vec, y, signs, op);
        self.finish_bitwise_op(z_neg, carry);
    }

    /// The digits are already in place, except maybe a carry if `carry`. Sign
    /// might not be set as well, so finish here.
    #[inline(always)]
    fn finish_bitwise_op(&mut self, z_neg: bool, carry: bool) {
        if carry {
            self.vec.push(1);
        }
        self.set_negative(z_neg);
        self.trim();
    }

    pub(crate) fn inplace_bitwise_op_with_arbi_like_view(
        &mut self,
        other: ArbiLikeView,
        op: BitwiseOp,
    ) {
        inplace_bitwise_op!(self, other, op);
    }

    #[inline]
    pub(crate) fn inplace_bitwise_and(&mut self, other: &Arbi) {
        self.inplace_bitwise_op(other, BitwiseOp::And);
    }

    #[inline]
    pub(crate) fn inplace_bitwise_ior(&mut self, other: &Arbi) {
        self.inplace_bitwise_op(other, BitwiseOp::Ior);
    }

    #[inline]
    pub(crate) fn inplace_bitwise_xor(&mut self, other: &Arbi) {
        self.inplace_bitwise_op(other, BitwiseOp::Xor);
    }

    #[cfg(test)]
    pub(crate) fn assign_bitwise_and(&mut self, a: &Arbi, b: &Arbi) {
        self.assign_bitwise_operation(a, b, BitwiseOp::And)
    }

    #[cfg(test)]
    pub(crate) fn assign_bitwise_ior(&mut self, a: &Arbi, b: &Arbi) {
        self.assign_bitwise_operation(a, b, BitwiseOp::Ior)
    }

    #[cfg(test)]
    pub(crate) fn assign_bitwise_xor(&mut self, a: &Arbi, b: &Arbi) {
        self.assign_bitwise_operation(a, b, BitwiseOp::Xor)
    }
}

#[cfg(test)]
mod tests {
    use super::BitwiseOp;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::{Arbi, DDigit, Digit};
    use alloc::{format, vec};
    use core::ops::RangeInclusive;

    #[test]
    fn test_bitwise_operations_multi_digit() {
        use crate::util::test::{random_arbi, Rng};

        fn reference(x: &Arbi, y: &Arbi, op: BitwiseOp) -> Arbi {
            assert!(!x.is_negative() && !y.is_negative());
            let n = x.size().max(y.size());
            let digit = |a: &Arbi, i: usize| a.vec.get(i).copied().unwrap_or(0);
            let mut z = Arbi::zero();
            for i in 0..n {
                z.vec.push(match op {
                    BitwiseOp::And => digit(x, i) & digit(y, i),
                    BitwiseOp::Ior => digit(x, i) | digit(y, i),
                    BitwiseOp::Xor => digit(x, i) ^ digit(y, i),
                });
            }
            z.trim();
            z
        }

        let (mut rng, _) = get_seedable_rng();
        let mut result = Arbi::from(-1);
        for x_digits in 0..=9_usize {
            for y_digits in 0..=9_usize {
                for _ in 0..40 {
                    let x = random_arbi(x_digits * Digit::BITS as usize);
                    let mut y = random_arbi(y_digits * Digit::BITS as usize);
                    if rng.gen::<bool>() && x.size() == y.size() {
                        let keep = rng.gen_range(0..=y.size());
                        y.vec[keep..].copy_from_slice(&x.vec[keep..]);
                        y.trim();
                    }
                    for op in [BitwiseOp::And, BitwiseOp::Ior, BitwiseOp::Xor] {
                        let expected = reference(&x, &y, op);

                        result.assign_bitwise_operation(&x, &y, op);
                        assert_eq!(result, expected, "{:?} {} {}", op, x, y);
                        assert!(!result.is_negative());

                        let mut t = x.clone();
                        t.inplace_bitwise_op(&y, op);
                        assert_eq!(t, expected, "{:?} {} {}", op, x, y);

                        let mut t = y.clone();
                        t.inplace_bitwise_op(&x, op);
                        assert_eq!(t, expected, "{:?} {} {}", op, y, x);

                        let mut t = x.clone();
                        t.inplace_bitwise_op_with_arbi_like_view(
                            y.as_arbi_like_view(),
                            op,
                        );
                        assert_eq!(t, expected, "{:?} {} {}", op, x, y);
                    }

                    // x + y == 2 * (x & y) + (x ^ y) == (x & y) + (x | y)
                    for (a, b) in
                        [(x.clone(), y.clone()), (-&x, y.clone()), (-&x, -&y)]
                    {
                        let sum = &a + &b;
                        assert_eq!((&a ^ &b) + ((&a & &b) << 1_u32), sum);
                        assert_eq!((&a | &b) + (&a & &b), sum);
                    }
                }
            }
        }
    }

    #[test]
    fn signed_operands_with_carries() {
        const WIDTH: usize = 6;

        fn twos_complement(digits: &mut [Digit; WIDTH]) {
            let mut carry = true;
            for digit in digits {
                let (negated, overflow) =
                    (!*digit).overflowing_add(carry as Digit);
                *digit = negated;
                carry = overflow;
            }
        }

        fn form(a: &Arbi) -> [Digit; WIDTH] {
            let mut digits = [0; WIDTH];
            digits[..a.size()].copy_from_slice(&a.vec);
            if a.is_negative() {
                twos_complement(&mut digits);
            }
            digits
        }

        fn reference(x: &Arbi, y: &Arbi, op: BitwiseOp) -> Arbi {
            let (x, y) = (form(x), form(y));
            let mut z = [0; WIDTH];
            for i in 0..WIDTH {
                z[i] = match op {
                    BitwiseOp::And => x[i] & y[i],
                    BitwiseOp::Ior => x[i] | y[i],
                    BitwiseOp::Xor => x[i] ^ y[i],
                };
            }
            let negative = z[WIDTH - 1] >> (Digit::BITS - 1) != 0;
            if negative {
                twos_complement(&mut z);
            }
            Arbi::from_digits(z.to_vec(), negative)
        }

        let patterns = [0, 1, Digit::MAX, 1 << (Digit::BITS - 1)];
        let mut values = vec![Arbi::zero()];
        for size in 1..=4_usize {
            for code in 0..patterns.len().pow(size as u32) {
                let digits: vec::Vec<Digit> = (0..size)
                    .map(|i| patterns[code / patterns.len().pow(i as u32) % 4])
                    .collect();
                if digits[size - 1] != 0 {
                    values.push(Arbi::from_digits(digits.clone(), false));
                    values.push(Arbi::from_digits(digits, true));
                }
            }
        }

        let mut result = Arbi::zero();
        for x in &values {
            for y in &values {
                for op in [BitwiseOp::And, BitwiseOp::Ior, BitwiseOp::Xor] {
                    let expected = reference(x, y, op);

                    result.assign_bitwise_operation(x, y, op);
                    assert_eq!(result, expected, "{:?} {} {}", op, x, y);
                    assert_eq!(Arbi::bitwise_op_ref(x, y, op), expected);

                    let mut t = x.clone();
                    t.inplace_bitwise_op(y, op);
                    assert_eq!(t, expected, "{:?} {} {}", op, x, y);

                    let mut t = x.clone();
                    t.inplace_bitwise_op_with_arbi_like_view(
                        y.as_arbi_like_view(),
                        op,
                    );
                    assert_eq!(t, expected, "{:?} {} {}", op, x, y);
                }
            }
        }
    }

    struct BitwiseTestCase {
        name: &'static str,
        lrng: RangeInclusive<i128>,
        rrng: RangeInclusive<i128>,
    }

    fn test_bitwise_operation(
        result: &mut Arbi,
        r_1: i128,
        r_2: i128,
        op: BitwiseOp,
    ) -> i128 {
        let arbi_1 = Arbi::from(r_1);
        let arbi_2 = Arbi::from(r_2);
        match op {
            BitwiseOp::And => {
                let mut t_1 = Arbi::from(r_1);
                let t_2 = Arbi::from(r_2);
                t_1.inplace_bitwise_and(&t_2);
                assert_eq!(t_1, r_1 & r_2);

                result.assign_bitwise_and(&arbi_1, &arbi_2);
                r_1 & r_2
            }
            BitwiseOp::Ior => {
                let mut t_1 = Arbi::from(r_1);
                let t_2 = Arbi::from(r_2);
                t_1.inplace_bitwise_ior(&t_2);
                assert_eq!(t_1, r_1 | r_2);

                result.assign_bitwise_ior(&arbi_1, &arbi_2);
                r_1 | r_2
            }
            BitwiseOp::Xor => {
                let mut t_1 = Arbi::from(r_1);
                let t_2 = Arbi::from(r_2);
                t_1.inplace_bitwise_xor(&t_2);
                assert_eq!(t_1, r_1 ^ r_2);

                result.assign_bitwise_xor(&arbi_1, &arbi_2);
                r_1 ^ r_2
            }
        }
    }

    #[test]
    fn test_bitwise_operations() {
        let test_cases = vec![
            BitwiseTestCase {
                name: "32-bit integers",
                lrng: (i32::MIN as i128)..=(i32::MAX as i128),
                rrng: (i32::MIN as i128)..=(i32::MAX as i128),
            },
            BitwiseTestCase {
                name: "64-bit integers",
                lrng: (i64::MIN as i128)..=(i64::MAX as i128),
                rrng: (i64::MIN as i128)..=(i64::MAX as i128),
            },
            BitwiseTestCase {
                name: "128-bit integers",
                lrng: i128::MIN..=i128::MAX,
                rrng: i128::MIN..=i128::MAX,
            },
            BitwiseTestCase {
                name: "(32-bit LHS, 64-bit RHS)",
                lrng: (i32::MIN as i128)..=(i32::MAX as i128),
                rrng: (i64::MIN as i128)..=(i64::MAX as i128),
            },
            BitwiseTestCase {
                name: "(Nonnegative 32-bit LHS, complete 64-bit RHS)",
                lrng: 0..=(i32::MAX as i128),
                rrng: (i64::MIN as i128)..=(i64::MAX as i128),
            },
            BitwiseTestCase {
                name: "(Negative 32-bit LHS, complete 64-bit RHS)",
                lrng: (i32::MIN as i128)..=-1,
                rrng: (i64::MIN as i128)..=(i64::MAX as i128),
            },
            BitwiseTestCase {
                name: "(Nonnegative 64-bit LHS, complete 128-bit RHS)",
                lrng: 0..=(i64::MAX as i128),
                rrng: i128::MIN..=i128::MAX,
            },
            BitwiseTestCase {
                name: "(Negative 64-bit LHS, complete 128-bit RHS)",
                lrng: (i64::MIN as i128)..=1,
                rrng: i128::MIN..=i128::MAX,
            },
            BitwiseTestCase {
                name: "(Nonnegative 32-bit LHS, complete 128-bit RHS)",
                lrng: 0..=(i32::MAX as i128),
                rrng: (i64::MIN as i128)..=(i64::MAX as i128),
            },
            BitwiseTestCase {
                name: "(Negative 32-bit LHS, complete 128-bit RHS)",
                lrng: (i32::MIN as i128)..=-1,
                rrng: i128::MIN..=i128::MAX,
            },
        ];

        let operations = [BitwiseOp::And, BitwiseOp::Ior, BitwiseOp::Xor];

        let (mut rng, seed) = get_seedable_rng();
        let mut result = Arbi::zero();

        for test_case in test_cases {
            let lhs_die =
                get_uniform_die(*test_case.lrng.start(), *test_case.lrng.end());
            let rhs_die =
                get_uniform_die(*test_case.rrng.start(), *test_case.rrng.end());

            for &op in &operations {
                let test_name = format!(
                    "{} with {:?} [LHS range: {}-{}, RHS range: {}-{}]",
                    test_case.name,
                    op,
                    *test_case.lrng.start(),
                    *test_case.lrng.end(),
                    *test_case.rrng.start(),
                    *test_case.rrng.end()
                );

                for _ in 0..i16::MAX {
                    let r_1 = lhs_die.sample(&mut rng);
                    let r_2 = rhs_die.sample(&mut rng);

                    let expected =
                        test_bitwise_operation(&mut result, r_1, r_2, op);

                    assert_eq!(
                        result, expected,
                        "Failed {} test with LHS {}, RHS {}, and seed {}",
                        test_name, r_1, r_2, seed
                    );
                }
            }
        }
    }

    #[test]
    fn test_bitwise_special_cases_and_patterns() {
        let mut result = Arbi::zero();
        let operations = [BitwiseOp::And, BitwiseOp::Ior, BitwiseOp::Xor];

        let test_values = [
            (0, "zero"),
            (84, "small positive"),
            (-84, "small negative"),
            (-1, "all 1s"),
            (-1_i128 >> 1, "-1 >> 1"),
            (0x5555_5555_5555_5555_i128, "...010101"),
            (0xAAAA_AAAA_AAAA_AAAA_i128, "...101010"),
            (i32::MIN as i128, "32-bit min"),
            (i32::MAX as i128, "32-bit max"),
            (i64::MIN as i128, "64-bit min"),
            (i64::MAX as i128, "64-bit max"),
            (i128::MIN, "128-bit min"),
            (i128::MAX, "128-bit max"),
            (Digit::MAX as i128, "digit max"),
            (DDigit::MAX as i128, "double digit max"),
            (1_i128 << 31, "1 << 31"),
            (1_i128 << 32, "1 << 32"),
            (1_i128 << 63, "1 << 63"),
            (1_i128 << 64, "1 << 64"),
            (1_i128 << 127, "1 << 127"),
            (0xFFFF_i128, "16 ones"),
            (0xFFFF_FFFF_i128, "32 ones"),
            (0xFFFF_FFFF_FFFF_FFFF_i128, "64 ones"),
            (0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_i128, "96 ones"),
        ];

        for (a, a_description) in test_values {
            for (b, b_description) in test_values {
                for &op in &operations {
                    let expected =
                        test_bitwise_operation(&mut result, a, b, op);
                    assert_eq!(
                        result, expected,
                        "Failed special test with {} ({}) {:?} {} ({})",
                        a_description, a, op, b_description, b
                    );
                }
            }
        }
    }
}
