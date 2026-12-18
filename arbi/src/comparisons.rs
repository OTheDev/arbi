use crate::Arbi;
use crate::{DDigit, Digit};
use core::cmp::Ordering;

impl Ord for Arbi {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match small_nonnegative(self, other) {
            Some((a, b)) => a.cmp(&b),
            None => {
                not_inline();
                Self::cmp_(self, other)
            }
        }
    }
}

impl PartialOrd for Arbi {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }

    #[inline]
    fn lt(&self, other: &Self) -> bool {
        match small_nonnegative(self, other) {
            Some((a, b)) => a < b,
            None => {
                not_inline();
                Self::lt_(self, other)
            }
        }
    }

    #[inline]
    fn le(&self, other: &Self) -> bool {
        !other.lt(self)
    }

    #[inline]
    fn gt(&self, other: &Self) -> bool {
        other.lt(self)
    }

    #[inline]
    fn ge(&self, other: &Self) -> bool {
        !self.lt(other)
    }
}

#[inline(always)]
fn small_nonnegative(x: &Arbi, y: &Arbi) -> Option<(DDigit, DDigit)> {
    if (x.vec.heap_or_neg() | y.vec.heap_or_neg()) == 0 {
        if let (Some(a), Some(b)) = (x.vec.as_inline(), y.vec.as_inline()) {
            return Some((a, b));
        }
    }
    not_inline();
    None
}

pub(crate) const EQ_DIGITWISE_CUTOFF: usize = 2;

/// a == b, a.len() == b.len() assumed
#[inline(always)]
fn s_eq_digitwise(a: &[Digit], b: &[Digit]) -> bool {
    debug_assert_eq!(a.len(), b.len());
    let mut j = 0;
    while j < a.len() {
        if a[j] != b[j] {
            return false;
        }
        j += 1;
    }
    true
}

impl PartialEq for Arbi {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        // Function same as `Self::cmp_(self, other) == Ordering::Equal`
        if let (Some(a), Some(b)) =
            (self.vec.as_inline(), other.vec.as_inline())
        {
            return self.is_negative() == other.is_negative() && a == b;
        }
        not_inline();
        let (a, b): (&[Digit], &[Digit]) =
            match (self.vec.as_vec(), other.vec.as_vec()) {
                (Some(a), Some(b)) => (a, b),
                _ => (&self.vec, &other.vec),
            };
        self.is_negative() == other.is_negative() && s_eq(a, b)
    }
}

/// a == b, for the digits of integers
fn s_eq(a: &[Digit], b: &[Digit]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    if let (Some(a_0), Some(b_0)) = (a.first(), b.first()) {
        if a_0 != b_0 {
            return false;
        }
    }
    if a.len() <= EQ_DIGITWISE_CUTOFF {
        // Slice comparisons involve a function call, so this can be faster
        // when there are a small number of digits
        s_eq_digitwise(a, b)
    } else {
        a == b
    }
}

impl Eq for Arbi {}

#[inline(always)]
pub(crate) fn s_size(digits: &[Digit]) -> usize {
    let mut len = digits.len();
    while len > 0 && digits[len - 1] == 0 {
        len -= 1;
    }
    len
}

pub(crate) fn s_cmp_impl(
    a: &[Digit],
    b: &[Digit],
    assume_normalized: bool,
) -> Ordering {
    let (a_size, b_size) = if assume_normalized {
        (a.len(), b.len())
    } else {
        (s_size(a), s_size(b))
    };
    match a_size.cmp(&b_size) {
        Ordering::Equal => {
            for i in (0..a_size).rev() {
                match a[i].cmp(&b[i]) {
                    Ordering::Equal => continue,
                    other => return other,
                }
            }
            Ordering::Equal
        }
        other => other,
    }
}

pub(crate) fn s_cmp(a: &[Digit], b: &[Digit]) -> Ordering {
    s_cmp_impl(a, b, false)
}

pub(crate) fn s_cmp_normalized(a: &[Digit], b: &[Digit]) -> Ordering {
    debug_assert!(
        a.is_empty() || a.last() != Some(&0),
        "slice a not normalized"
    );
    debug_assert!(
        b.is_empty() || b.last() != Some(&0),
        "slice b not normalized"
    );
    s_cmp_impl(a, b, true)
}

#[allow(dead_code)]
pub(crate) fn s_cmp_aligned(a: &[Digit], b: &[Digit]) -> Ordering {
    debug_assert_eq!(a.len(), b.len());
    for i in (0..a.len()).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => continue,
            other => return other,
        }
    }
    Ordering::Equal
}

/// Compare two trimmed/normalized magnitudes represented by a and b (last
/// digit of slice assumed / must be nonzero).
#[inline(always)]
fn s_cmp_magnitudes(a: &[Digit], b: &[Digit]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for (x, y) in a.iter().rev().zip(b.iter().rev()) {
        if x != y {
            return x.cmp(y);
        }
    }
    Ordering::Equal
}

impl Arbi {
    /// x < y, for when the digits of at least one of them are not stored
    /// inline, or one of them is negative.
    #[inline(always)]
    fn lt_(x: &Self, y: &Self) -> bool {
        let (x, y) = if x.is_negative() | y.is_negative() {
            unlikely();
            if x.is_negative() != y.is_negative() {
                return x.is_negative();
            }
            // Both negative, x < y <==> |y| < |x|
            (y, x)
        } else {
            (x, y)
        };
        let (a, b): (&[Digit], &[Digit]) =
            match (x.vec.as_vec(), y.vec.as_vec()) {
                (Some(a), Some(b)) => (a, b),
                _ => {
                    unlikely();
                    (&x.vec, &y.vec)
                }
            };
        if a.len() != b.len() {
            return a.len() < b.len();
        }
        match (a.last(), b.last()) {
            (Some(a_top), Some(b_top)) if a_top != b_top => a_top < b_top,
            _ => {
                unlikely();
                s_lt_magnitudes_outlined(a, b)
            }
        }
    }
}

/// Marks the branch that calls it as rarely taken. The two operands are not
/// both small and nonnegative.
#[cold]
#[inline(always)]
fn not_inline() {}

/// Marks the branch that calls it as rarely taken. See [`not_inline()`].
#[cold]
#[inline(always)]
fn unlikely() {}

/// a < b
#[inline(always)]
fn s_lt_magnitudes(a: &[Digit], b: &[Digit]) -> bool {
    if a.len() != b.len() {
        return a.len() < b.len();
    }
    for (a_i, b_i) in a.iter().rev().zip(b.iter().rev()) {
        if a_i != b_i {
            return a_i < b_i;
        }
    }
    false
}

impl Arbi {
    /// Compare |x| with |y|.
    #[inline]
    pub(crate) fn cmp_abs(x: &Self, y: &Self) -> Ordering {
        s_cmp_magnitudes(&x.vec, &y.vec)
    }

    /// Return `Ordering::Less`, `Ordering::Equal`, or `Ordering::Greater`
    /// depending if x < y, x == y, or x > y, for when the digits of at least
    /// one of them are not stored inline.
    ///
    /// The signs are compared in the caller.
    #[inline(always)]
    fn cmp_(x: &Self, y: &Self) -> Ordering {
        // Compares |x| with |y|
        let (x, y) = if x.is_negative() | y.is_negative() {
            unlikely();
            if x.is_negative() != y.is_negative() {
                return if x.is_negative() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                };
            }
            // Both negative, so x compare with y same as |y| compare with |x|
            (y, x)
        } else {
            (x, y)
        };
        let (a, b): (&[Digit], &[Digit]) =
            match (x.vec.as_vec(), y.vec.as_vec()) {
                (Some(a), Some(b)) => (a, b),
                _ => {
                    unlikely();
                    (&x.vec, &y.vec)
                }
            };
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        match (a.last(), b.last()) {
            (Some(a_top), Some(b_top)) if a_top != b_top => a_top.cmp(b_top),
            _ => {
                unlikely();
                s_cmp_magnitudes_outlined(a, b)
            }
        }
    }
}

/// `s_cmp_magnitudes()`, as a function to call.
#[inline(never)]
fn s_cmp_magnitudes_outlined(a: &[Digit], b: &[Digit]) -> Ordering {
    s_cmp_magnitudes(a, b)
}

/// `s_lt_magnitudes()`, as a function to call.
#[inline(never)]
fn s_lt_magnitudes_outlined(a: &[Digit], b: &[Digit]) -> bool {
    s_lt_magnitudes(a, b)
}

#[cfg(test)]
mod tests {
    use crate::{Arbi, DDigit, Digit, SDDigit};
    use core::cmp::Ordering;

    #[test]
    fn less_than_for_magnitudes() {
        use super::{s_lt_magnitudes, s_lt_magnitudes_outlined};
        let cases: [(&[Digit], &[Digit], bool); 9] = [
            (&[], &[], false),
            (&[], &[1], true),
            (&[1], &[], false),
            (&[Digit::MAX], &[0, 1], true),
            (&[0, 1], &[Digit::MAX], false),
            (&[1, 2, 3], &[1, 2, 3], false),
            (&[2, 2, 3], &[1, 2, 3], false),
            (&[1, 2, 3], &[2, 2, 3], true),
            (&[9, 9, 2], &[0, 0, 3], true),
        ];
        for (a, b, expected) in cases {
            assert_eq!(s_lt_magnitudes(a, b), expected);
            assert_eq!(s_lt_magnitudes_outlined(a, b), expected);
        }
    }

    /// ```text
    /// cargo test --release --features "std,rand" -p arbi comparisons::tests::tune_eq_digitwise_cutoff -- --ignored --nocapture
    /// ```
    #[test]
    #[ignore]
    fn tune_eq_digitwise_cutoff() {
        extern crate std;
        use crate::util::test::{min_secs, random_arbi};
        use alloc::vec::Vec;
        use std::println;

        let mut sink = 0usize;
        println!(
            "{:>8}{:>14}{:>14}{:>8}",
            "digits", "digitwise", "slices", "ratio"
        );
        for digits in [1usize, 2, 3, 4, 5, 6, 8, 12, 16, 32] {
            let pairs: Vec<(Arbi, Arbi)> = (0..256)
                .map(|_| {
                    let mut a = random_arbi(digits * Digit::BITS as usize);
                    a.vec.resize(digits, 1);
                    (a.clone(), a)
                })
                .collect();
            let digitwise = min_secs(
                9,
                || {
                    for (a, b) in &pairs {
                        sink += super::s_eq_digitwise(&a.vec, &b.vec) as usize;
                    }
                },
                2000,
            );
            let slices = min_secs(
                9,
                || {
                    for (a, b) in &pairs {
                        sink += (a.vec == b.vec) as usize;
                    }
                },
                2000,
            );
            println!(
                "{:>8}{:>14.3e}{:>14.3e}{:>8.3}",
                digits,
                digitwise,
                slices,
                digitwise / slices
            );
        }
        println!("(checksum {})", sink);
    }

    #[test]
    fn eq_agrees_with_cmp() {
        use crate::util::test::{get_seedable_rng, random_arbi, Rng};

        fn check(a: &Arbi, b: &Arbi) {
            assert_eq!(a == b, a.cmp(b) == Ordering::Equal, "{} {}", a, b);
            assert_eq!(b == a, a == b);
            assert_eq!(a != b, !(a == b));
        }

        let (mut rng, _) = get_seedable_rng();
        for digits in 0..=40_usize {
            for _ in 0..50 {
                let mut a = random_arbi(digits * Digit::BITS as usize);
                if rng.gen::<bool>() {
                    a = -a;
                }
                let mut b = Arbi::with_capacity(digits + 7);
                b += &a;
                assert_eq!(a, b);
                check(&a, &b);
                check(&a, &-&a);
                if a.size() > 0 {
                    let i = rng.gen_range(0..a.size());
                    let mut c = a.clone();
                    c.vec[i] ^= 1 << rng.gen_range(0..Digit::BITS);
                    c.trim();
                    assert_ne!(a, c);
                    check(&a, &c);
                }
                check(&a, &(&a << Digit::BITS));
                check(&a, &(&a >> Digit::BITS));
                check(&a, &random_arbi(digits * Digit::BITS as usize));
            }
        }
    }

    #[test]
    fn cmp_agrees_with_sign_of_difference() {
        use crate::util::test::{get_seedable_rng, random_arbi, Rng};

        fn check(a: &Arbi, b: &Arbi) {
            let diff = a - b;
            let expected = if diff.is_zero() {
                Ordering::Equal
            } else if diff.is_negative() {
                Ordering::Less
            } else {
                Ordering::Greater
            };
            assert_eq!(a.cmp(b), expected, "{} {}", a, b);
            assert_eq!(b.cmp(a), expected.reverse(), "{} {}", b, a);
            assert_eq!(Arbi::cmp_abs(a, b), a.abs_ref().cmp(&b.abs_ref()));
        }

        let (mut rng, _) = get_seedable_rng();
        for digits in 0..=12_usize {
            for _ in 0..200 {
                let mut a = random_arbi(digits * Digit::BITS as usize);
                let mut b = random_arbi(
                    rng.gen_range(0..=digits + 1) * Digit::BITS as usize,
                );
                if rng.gen::<bool>() {
                    a = -a;
                }
                if rng.gen::<bool>() {
                    b = -b;
                }
                check(&a, &b);
                check(&a, &a);
                check(&a, &-&a);
                if a.size() > 0 {
                    let i = rng.gen_range(0..a.size());
                    let mut c = a.clone();
                    c.vec[i] ^= 1 << rng.gen_range(0..Digit::BITS);
                    c.trim();
                    check(&a, &c);
                    check(&a, &-&c);
                }
            }
        }
    }

    #[test]
    fn test_comparison_small_positive_numbers() {
        let a: Arbi = 123.into();
        let b: Arbi = 456.into();

        assert_eq!(a.cmp(&b), Ordering::Less);
        assert!(a < b);
        assert_eq!(b.cmp(&a), Ordering::Greater);
        assert!(b > a);

        let c: Arbi = 123.into();
        assert_eq!(a.cmp(&c), Ordering::Equal);
        assert!(a == c);
    }

    #[test]
    fn test_comparison_small_negative_numbers() {
        let a: Arbi = (-123).into();
        let b: Arbi = (-456).into();

        assert_eq!(a.cmp(&b), Ordering::Greater);
        assert!(a > b);
        assert_eq!(b.cmp(&a), Ordering::Less);
        assert!(b < a);

        let c: Arbi = (-123).into();
        assert_eq!(a.cmp(&c), Ordering::Equal);
        assert!(a == c);
    }

    #[test]
    fn test_comparison_small_positive_and_negative() {
        let a: Arbi = 123.into();
        let b: Arbi = (-456).into();

        assert_eq!(a.cmp(&b), Ordering::Greater);
        assert!(a > b);
        assert_eq!(b.cmp(&a), Ordering::Less);
        assert!(b < a);
    }

    #[test]
    fn test_comparison_magnitude_equal_numbers() {
        let a: Arbi = 123.into();
        let b: Arbi = (-123).into();

        assert_eq!(a.cmp(&b), Ordering::Greater);
        assert!(a > b);
        assert_eq!(b.cmp(&a), Ordering::Less);
        assert!(b < a);
    }

    #[test]
    fn test_zero_comparison() {
        let a: Arbi = 0.into();
        let b: Arbi = 0.into();

        assert_eq!(a.cmp(&b), Ordering::Equal);
        assert!(a == b);

        let c: Arbi = (-0).into();
        assert_eq!(a.cmp(&c), Ordering::Equal);
        assert!(a == c);
    }

    #[test]
    fn test_comparison_large_values() {
        let a: Arbi = ((Digit::MAX as DDigit) + 1).into();
        let b: Arbi = Digit::MAX.into();

        assert_eq!(a.cmp(&b), Ordering::Greater);
        assert!(a > b);

        assert_eq!(b.cmp(&a), Ordering::Less);
        assert!(b < a);

        let c: Arbi = ((Digit::MAX as SDDigit) + 1).into();
        assert_eq!(a.cmp(&c), Ordering::Equal);
        assert!(a == c);
    }

    #[test]
    fn test_gte() {
        let x = Arbi::from(10);
        let y = Arbi::from(10);
        let z = Arbi::from(-10);
        let zero = Arbi::zero();

        assert!(x >= y);
        assert!(x >= z);
        assert!(!(z >= x));
        assert!(!(zero >= x));
        assert!(x >= zero);
    }

    #[test]
    fn test_lte() {
        let x = Arbi::from(10);
        let y = Arbi::from(10);
        let z = Arbi::from(-10);
        let zero = Arbi::zero();

        assert!(x <= y);
        assert!(!(x <= z));
        assert!(z <= x);
        assert!(zero <= x);
        assert!(!(x <= zero));
    }

    #[test]
    fn test_gt() {
        let x = Arbi::from(10);
        let y = Arbi::from(-10);
        let zero = Arbi::zero();

        assert!(!(y > x));
        assert!(x > y);
        assert!(!(zero > x));
        assert!(x > zero);
        assert!(zero > y);
    }

    #[test]
    fn test_lt() {
        let x = Arbi::from(10);
        let y = Arbi::from(-10);
        let zero = Arbi::zero();

        assert!(y < x);
        assert!(!(x < y));
        assert!(zero < x);
        assert!(y < zero);
        assert!(!(x < zero));
    }

    #[test]
    fn test_ne() {
        let x = Arbi::from(10);
        let y = Arbi::from(10);
        let z = Arbi::from(-10);
        let zero = Arbi::zero();

        assert!(!(x != y));
        assert!(x != z);
        assert!(x != zero);
    }

    #[test]
    fn test_eq() {
        let x = Arbi::from(10);
        let y = Arbi::from(10);
        let z = Arbi::from(-10);
        let zero = Arbi::zero();

        assert!(x == y);
        assert!(!(x == z));
        assert!(!(x == zero));
    }

    enum BinOp {
        Eq,
        Ne,
        Gt,
        Lt,
        Gte,
        Lte,
    }

    fn test_binary_op_(op: BinOp) {
        use crate::util::test::{
            get_seedable_rng, get_uniform_die, Distribution,
        };

        let (mut rng, _) = get_seedable_rng();
        let die = get_uniform_die(SDDigit::MIN, SDDigit::MAX);

        for _ in 0..i16::MAX {
            let (a_in, b_in) = (die.sample(&mut rng), die.sample(&mut rng));
            let (a, b) = (Arbi::from(a_in), Arbi::from(b_in));

            match op {
                BinOp::Eq => assert_eq!(a == b, a_in == b_in),
                BinOp::Ne => assert_eq!(a != b, a_in != b_in),
                BinOp::Gt => assert_eq!(a > b, a_in > b_in),
                BinOp::Lt => assert_eq!(a < b, a_in < b_in),
                BinOp::Gte => assert_eq!(a >= b, a_in >= b_in),
                BinOp::Lte => assert_eq!(a <= b, a_in <= b_in),
            }
        }
    }

    #[test]
    fn test_binary_op() {
        let ops = [
            BinOp::Eq,
            BinOp::Ne,
            BinOp::Gt,
            BinOp::Lt,
            BinOp::Gte,
            BinOp::Lte,
        ];

        for op in ops {
            test_binary_op_(op);
        }
    }

    #[test]
    fn partial_cmp_matches_primitive_integers() {
        let values = [
            SDDigit::MIN,
            -(Digit::MAX as SDDigit) - 1,
            -(Digit::MAX as SDDigit),
            -1,
            0,
            1,
            Digit::MAX as SDDigit,
            Digit::MAX as SDDigit + 1,
            SDDigit::MAX,
        ];
        for a in values {
            for b in values {
                assert_eq!(
                    Arbi::from(a).partial_cmp(&Arbi::from(b)),
                    a.partial_cmp(&b)
                );
            }
        }

        // More than two digits
        let big: Arbi = Arbi::from(DDigit::MAX) + 1;
        let neg_big = -big.clone();
        assert_eq!(big.partial_cmp(&big), Some(Ordering::Equal));
        assert_eq!(big.partial_cmp(&neg_big), Some(Ordering::Greater));
        assert_eq!(neg_big.partial_cmp(&big), Some(Ordering::Less));
        assert_eq!(
            big.partial_cmp(&Arbi::from(DDigit::MAX)),
            Some(Ordering::Greater)
        );
        assert_eq!(
            neg_big.partial_cmp(&Arbi::from(SDDigit::MIN)),
            Some(Ordering::Less)
        );
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "slice a not normalized")]
    fn s_cmp_normalized_rejects_unnormalized_a() {
        super::s_cmp_normalized(&[1, 0], &[1]);
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "slice b not normalized")]
    fn s_cmp_normalized_rejects_unnormalized_b() {
        super::s_cmp_normalized(&[1], &[1, 0]);
    }
}
