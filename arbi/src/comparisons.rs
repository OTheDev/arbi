/*
Copyright 2024-2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

use crate::Arbi;
use crate::Digit;
use core::cmp::Ordering;

impl Ord for Arbi {
    fn cmp(&self, other: &Self) -> Ordering {
        Self::cmp_(self, other)
    }
}

impl PartialOrd for Arbi {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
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
    fn eq(&self, other: &Self) -> bool {
        // Function same as `Self::cmp_(self, other) == Ordering::Equal`
        if self.neg != other.neg || self.vec.len() != other.vec.len() {
            return false;
        }
        if self.vec.len() <= EQ_DIGITWISE_CUTOFF {
            // Slice comparisons involve a function call, so this can be faster
            // when there are a small number of digits
            s_eq_digitwise(&self.vec, &other.vec)
        } else {
            self.vec == other.vec
        }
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
    /// Compare |x| with |y|.
    #[inline]
    pub(crate) fn cmp_abs(x: &Self, y: &Self) -> Ordering {
        s_cmp_magnitudes(&x.vec, &y.vec)
    }

    /// Return `Ordering::Less`, `Ordering::Equal`, or `Ordering::Greater`
    /// depending if x < y, x == y, or x > y.
    #[inline]
    fn cmp_(x: &Self, y: &Self) -> Ordering {
        if x.neg != y.neg {
            return if x.neg {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        // Same sign
        let ordering = s_cmp_magnitudes(&x.vec, &y.vec);
        if x.neg {
            ordering.reverse()
        } else {
            ordering
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Arbi, DDigit, Digit, SDDigit};
    use core::cmp::Ordering;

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
}
