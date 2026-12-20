use crate::digits::Digits;
use crate::uints::UnsignedUtilities;
use crate::{Arbi, BitCount, Digit};
use alloc::vec;
use core::cmp::Ordering;

pub(crate) const NOT_POSITIVE: &str = "upper bound is not positive";
pub(crate) const EMPTY_RANGE: &str = "empty range";

/// Source of independent and uniformly distributed digits and bits.
pub(crate) trait RandomDigits {
    /// Set each digit of `digits` to a digit drawn uniformly from
    /// [0, [`Digit::MAX`]].
    fn fill(&mut self, digits: &mut [Digit]);

    /// Draw a digit uniformly from [0, [`Digit::MAX`]].
    fn digit(&mut self) -> Digit;

    /// Draw a bit uniformly from {false, true}.
    fn bit(&mut self) -> bool;
}

#[inline]
fn zeros(n: usize) -> Arbi {
    let digits = if n <= Digits::INLINE_CAPACITY {
        let mut digits = Digits::new();
        digits.resize(n, 0);
        digits
    } else {
        Digits::on_heap(vec![0; n], false)
    };
    Arbi::from_parts(digits, false)
}

/// Number of digits of 2^bits - 1.
#[inline]
fn bits_to_digits(bits: BitCount) -> usize {
    let n_digits = BitCount::div_ceil_(bits, Digit::BITS as BitCount);
    n_digits.try_into().unwrap_or(usize::MAX)
}

/// Set `digits` (digits of 2^bits - 1) to an integer drawn uniformly from
/// [0, 2^bits - 1]. If `exact`, drawn from [2^{bits - 1}, 2^bits - 1].
/// bits != 0 unless `digits` is empty.
#[inline]
fn fill_bits<S: RandomDigits + ?Sized>(
    source: &mut S,
    digits: &mut [Digit],
    bits: BitCount,
    exact: bool,
) {
    source.fill(digits);
    if let Some(last_digit) = digits.last_mut() {
        // Bits of 2^bits - 1 in its MSD minus one
        let top = ((bits - 1) % Digit::BITS as BitCount) as u32;
        *last_digit &= Digit::MAX >> (Digit::BITS - 1 - top);
        if exact {
            // Bits below uniform over [0, 2^{bits - 1} - 1]
            *last_digit |= 1 << top;
        }
    }
}

#[inline]
fn bits_impl<S: RandomDigits + ?Sized>(
    source: &mut S,
    bits: BitCount,
    exact: bool,
) -> Arbi {
    let n = bits_to_digits(bits);
    if n <= Digits::INLINE_CAPACITY {
        let mut digits = [0; 3];
        fill_bits(source, &mut digits[..n], bits, exact);
        return Arbi::from_parts(Digits::from_three(digits), false);
    }
    let mut arbi = zeros(n);
    fill_bits(source, &mut arbi.vec[..], bits, exact);
    arbi.trim();
    arbi
}

/// Return an integer drawn uniformly from [0, 2^bits - 1].
#[inline]
pub(crate) fn bits<S: RandomDigits + ?Sized>(
    source: &mut S,
    bits: BitCount,
) -> Arbi {
    bits_impl(source, bits, false)
}

/// Set arbi to an integer drawn uniformly from [0, 2^bits - 1].
pub(crate) fn bits_into<S: RandomDigits + ?Sized>(
    source: &mut S,
    bits: BitCount,
    arbi: &mut Arbi,
) {
    arbi.vec.resize(bits_to_digits(bits), 0);
    arbi.set_negative(false);
    fill_bits(source, &mut arbi.vec[..], bits, false);
    arbi.trim();
}

/// Return an integer drawn uniformly from [2^{bits - 1}, 2^bits - 1] or zero if
/// `bits` is zero.
#[inline]
pub(crate) fn exact_bits<S: RandomDigits + ?Sized>(
    source: &mut S,
    bits: BitCount,
) -> Arbi {
    bits_impl(source, bits, true)
}

pub(crate) fn exact_bits_into<S: RandomDigits + ?Sized>(
    source: &mut S,
    bits: BitCount,
    arbi: &mut Arbi,
) {
    arbi.vec.resize(bits_to_digits(bits), 0);
    arbi.set_negative(false);
    fill_bits(source, &mut arbi.vec[..], bits, true);
    arbi.trim();
}

/// Given arbi drawn uniformly from [0, 2^bits - 1], set it to an integer
/// drawn uniformly from [-(2^bits - 1), 2^bits - 1].
fn sign<S: RandomDigits + ?Sized>(
    source: &mut S,
    bits: BitCount,
    arbi: &mut Arbi,
) {
    // Suppose arbi has each integer in [0, 2^{bits} - 1] with a probability
    // of 1/2^{bits}.
    //
    // If the integer is not zero, that is, it is positive, suppose we
    // negate it with probability 0.5. Then the probability of an integer in
    // [1, 2^{bits} - 1] is 0.5/2^{bits} and symmetrically, the probability
    // of an integer in [-(2^{bits} - 1), -1] is 0.5/2^{bits}.
    //
    // If the integer is zero, without any adjustment, the probability would
    // be 1/2^{bits} > 0.5/2^{bits}. Consequently, an adjustment is needed
    // to ensure zero is not more likely than each possible positive or
    // negative value.
    if bits == 0 {
        // [0, 0]
        return;
    }
    while arbi.is_zero() {
        if source.bit() {
            return;
        }
        bits_into(source, bits, arbi);
    }
    arbi.set_negative(source.bit());
}

/// Return an integer drawn uniformly from [-(2^bits - 1), 2^bits - 1].
pub(crate) fn signed_bits<S: RandomDigits + ?Sized>(
    source: &mut S,
    bits: BitCount,
) -> Arbi {
    let mut arbi = self::bits(source, bits);
    sign(source, bits, &mut arbi);
    arbi
}

/// Set arbi to an integer drawn uniformly from [-(2^bits - 1), 2^bits - 1].
pub(crate) fn signed_bits_into<S: RandomDigits + ?Sized>(
    source: &mut S,
    bits: BitCount,
    arbi: &mut Arbi,
) {
    bits_into(source, bits, arbi);
    sign(source, bits, arbi);
}

/// Set arbi to an integer drawn uniformly from [0, upper - 1]. upper has MSD
/// nonzero.
fn fill_below<S: RandomDigits + ?Sized>(
    source: &mut S,
    arbi: &mut Arbi,
    upper_excl: &[Digit],
) {
    let n = upper_excl.len();
    debug_assert!(n > 0 && upper_excl[n - 1] != 0);
    debug_assert!(arbi.vec.len() == n && !arbi.is_negative());
    // 2^b - 1 = mask β^{n - 1} + (β^{n - 1} - 1)
    let mask = Digit::MAX >> upper_excl[n - 1].leading_zeros();
    let h = n.saturating_sub(2);
    let (x0, x1) = arbi.vec.split_at_mut(h);
    let (u0, u1) = upper_excl.split_at(h);
    loop {
        for digit in x1.iter_mut() {
            *digit = source.digit();
        }
        x1[n - h - 1] &= mask;
        // From MSD
        let leading = x1.iter().rev().cmp(u1.iter().rev());
        if leading == Ordering::Greater {
            continue;
        }
        source.fill(x0);
        if leading == Ordering::Less
            || x0.iter().rev().cmp(u0.iter().rev()) == Ordering::Less
        {
            break;
        }
    }
    arbi.trim();
}

#[inline]
fn is_power_of_two(upper: &[Digit]) -> bool {
    match upper.split_last() {
        Some((top, rest)) => {
            top.is_power_of_two() && rest.iter().all(|&digit| digit == 0)
        }
        None => false,
    }
}

/// Return an integer drawn uniformly from [0, upper - 1].
///
/// # Panic
/// Panics if upper <= 0.
pub(crate) fn below<S: RandomDigits + ?Sized>(
    source: &mut S,
    upper: &Arbi,
) -> Arbi {
    if upper.is_zero() || upper.is_negative() {
        panic!("{}", NOT_POSITIVE);
    }
    if is_power_of_two(&upper.vec) {
        return bits(source, upper.size_bits() - 1);
    }
    let mut arbi = zeros(upper.vec.len());
    fill_below(source, &mut arbi, &upper.vec[..]);
    arbi
}

/// Set arbi to an integer drawn uniformly from [0, upper - 1].
///
/// # Panic
/// Panics if upper <= 0.
pub(crate) fn below_into<S: RandomDigits + ?Sized>(
    source: &mut S,
    upper: &Arbi,
    arbi: &mut Arbi,
) {
    if upper.is_zero() || upper.is_negative() {
        panic!("{}", NOT_POSITIVE);
    }
    if is_power_of_two(&upper.vec) {
        return bits_into(source, upper.size_bits() - 1, arbi);
    }
    arbi.vec.resize(upper.vec.len(), 0);
    arbi.set_negative(false);
    fill_below(source, arbi, &upper.vec[..]);
}

/// Return an integer drawn uniformly from [lower, upper - 1].
///
/// # Panic
/// Panics if lower >= upper.
pub(crate) fn range<S: RandomDigits + ?Sized>(
    source: &mut S,
    lower: &Arbi,
    upper: &Arbi,
) -> Arbi {
    let mut arbi = Arbi::zero();
    range_into(source, lower, upper, &mut arbi);
    arbi
}

/// Set arbi to an integer drawn uniformly from [lower, upper - 1].
///
/// # Panic
/// Panics if lower >= upper.
pub(crate) fn range_into<S: RandomDigits + ?Sized>(
    source: &mut S,
    lower: &Arbi,
    upper: &Arbi,
    arbi: &mut Arbi,
) {
    if lower >= upper {
        panic!("{}", EMPTY_RANGE);
    }
    if lower.is_zero() {
        return below_into(source, upper, arbi);
    }
    let delta = upper - lower;
    below_into(source, &delta, arbi);
    *arbi += lower;
}

/// Return an integer drawn uniformly from [lower, upper].
///
/// # Panic
/// Panics if lower > upper.
pub(crate) fn range_inclusive<S: RandomDigits + ?Sized>(
    source: &mut S,
    lower: &Arbi,
    upper: &Arbi,
) -> Arbi {
    let mut arbi = Arbi::zero();
    range_inclusive_into(source, lower, upper, &mut arbi);
    arbi
}

/// Set arbi to an integer drawn uniformly from [lower, upper].
///
/// # Panic
/// Panics if lower > upper.
pub(crate) fn range_inclusive_into<S: RandomDigits + ?Sized>(
    source: &mut S,
    lower: &Arbi,
    upper: &Arbi,
    arbi: &mut Arbi,
) {
    if lower > upper {
        panic!("{}", EMPTY_RANGE);
    }
    let mut delta = upper - lower;
    delta += 1;
    below_into(source, &delta, arbi);
    *arbi += lower;
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::DDigit;
    use alloc::vec;
    use alloc::vec::Vec;

    /// SplitMix64 by Steele, Lea and Flood;
    /// "Fast Splittable Pseudorandom Number Generator"
    pub(crate) struct SplitMix(pub(crate) u64);

    impl SplitMix {
        pub(crate) fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        }
    }

    impl RandomDigits for SplitMix {
        fn fill(&mut self, digits: &mut [Digit]) {
            for digit in digits {
                *digit = self.next() as Digit;
            }
        }

        fn digit(&mut self) -> Digit {
            self.next() as Digit
        }

        fn bit(&mut self) -> bool {
            self.next() >> 63 == 1
        }
    }

    struct Scripted {
        stream: Vec<Digit>,
        drawn: usize,
    }

    impl RandomDigits for Scripted {
        fn fill(&mut self, digits: &mut [Digit]) {
            for digit in digits {
                *digit = self.stream[self.drawn];
                self.drawn += 1;
            }
        }

        fn digit(&mut self) -> Digit {
            self.drawn += 1;
            self.stream[self.drawn - 1]
        }

        fn bit(&mut self) -> bool {
            unreachable!()
        }
    }

    fn to_arbi(digits: &[Digit]) -> Arbi {
        let mut arbi = Arbi::zero();
        for &digit in digits.iter().rev() {
            arbi <<= Digit::BITS;
            arbi += digit;
        }
        arbi
    }

    #[test]
    fn below_is_below_upper() {
        let mut source = SplitMix(1);
        for n in 1..=6 {
            for top in [1, 2, 3, Digit::MAX / 2 + 1, Digit::MAX] {
                let mut upper = vec![0; n];
                source.fill(&mut upper);
                upper[n - 1] = top;
                let upper = to_arbi(&upper);
                for _ in 0..200 {
                    let x = below(&mut source, &upper);
                    assert!(!x.is_negative() && x < upper);
                }
            }
        }
    }

    #[test]
    fn below_small_upper_frequencies() {
        let mut source = SplitMix(2);
        for upper in [1usize, 2, 3, 5, 8, 13, 64, 100] {
            let draws = 2000 * upper;
            let mut count = vec![0usize; upper];
            let upper = Arbi::from(upper);
            for _ in 0..draws {
                let x = below(&mut source, &upper);
                count[x.wrapping_to_usize()] += 1;
            }
            for c in count {
                assert!(1700 < c && c < 2300, "upper = {upper}, count = {c}");
            }
        }
    }

    #[test]
    fn below_halves() {
        let mut source = SplitMix(3);
        for n in [2usize, 3, 4, 9] {
            let mut upper = vec![0; n];
            source.fill(&mut upper);
            upper[n - 1] = 0b101;
            let upper = to_arbi(&upper);
            let middle = &upper >> 1u32;
            let draws = 20000;
            let mut lower_half = 0;
            for _ in 0..draws {
                if below(&mut source, &upper) < middle {
                    lower_half += 1;
                }
            }
            assert!(9400 < lower_half && lower_half < 10600, "n = {n}");
        }
    }

    #[test]
    fn below_definition() {
        let mut rng = SplitMix(4);
        for n in 1..=5usize {
            let h = n.saturating_sub(2);
            for case in 0..400 {
                let mut upper = vec![0; n];
                rng.fill(&mut upper);
                upper[n - 1] = match case % 4 {
                    0 => 1,
                    1 => Digit::MAX,
                    2 => (rng.next() as Digit) | 1,
                    _ => 1 << (rng.next() % Digit::BITS as u64),
                };
                let mask = Digit::MAX >> upper[n - 1].leading_zeros();
                let mut stream = vec![0; 64 * n];
                rng.fill(&mut stream);
                if case % 5 == 1 {
                    stream[..n - h].copy_from_slice(&upper[h..]);
                    if case % 2 == 1 && h > 0 {
                        stream[n - h..n].copy_from_slice(&upper[..h]);
                    }
                }

                let mut expected = vec![0; n];
                let mut expected_drawn = 0;
                loop {
                    let lead = &stream[expected_drawn..expected_drawn + n - h];
                    expected[h..].copy_from_slice(lead);
                    expected_drawn += n - h;
                    expected[n - 1] &= mask;
                    let x1 = to_arbi(&expected[h..]);
                    let u1 = to_arbi(&upper[h..]);
                    if x1 > u1 {
                        continue;
                    }
                    let rest = &stream[expected_drawn..expected_drawn + h];
                    expected[..h].copy_from_slice(rest);
                    expected_drawn += h;
                    if to_arbi(&expected) < to_arbi(&upper) {
                        break;
                    }
                }

                let mut source = Scripted { stream, drawn: 0 };
                let mut x = zeros(n);
                fill_below(&mut source, &mut x, &upper);
                assert_eq!(x, to_arbi(&expected), "n = {n}, case = {case}");
                assert_eq!(source.drawn, expected_drawn);
            }
        }
    }

    #[test]
    fn below_digits_drawn() {
        let mut rng = SplitMix(5);
        for n in [3usize, 10, 100] {
            let mut upper = vec![0; n];
            upper[0] = 1;
            upper[n - 1] = 1;
            let draws = 2000;
            let mut stream = vec![0; 8 * n * draws];
            rng.fill(&mut stream);
            let mut source = Scripted { stream, drawn: 0 };
            for _ in 0..draws {
                let mut x = zeros(n);
                fill_below(&mut source, &mut x, &upper);
            }
            assert!(source.drawn <= (n + 4) * draws);
            assert!(source.drawn >= n * draws);
        }
    }

    #[test]
    fn below_power_of_two() {
        let mut rng = SplitMix(9);
        for k in 0..=(3 * Digit::BITS as usize) {
            let upper = Arbi::one() << k;
            let n = (k + Digit::BITS as usize - 1) / Digit::BITS as usize;
            let mut stream = vec![0; 50 * n];
            rng.fill(&mut stream);
            let mut source = Scripted { stream, drawn: 0 };
            let mut or = Arbi::zero();
            for _ in 0..50 {
                let x = below(&mut source, &upper);
                assert!(!x.is_negative() && x < upper);
                or |= x;
            }
            assert_eq!(source.drawn, 50 * n);
            assert_eq!(or, &upper - 1);
        }
    }

    #[test]
    fn bits_all_set() {
        let mut source = SplitMix(6);
        for bits in 0..=(3 * Digit::BITS as BitCount + 1) {
            let mut or = Arbi::zero();
            for _ in 0..200 {
                let x = super::bits(&mut source, bits);
                assert!(!x.is_negative() && x.size_bits() <= bits);
                or |= x;
            }
            assert_eq!(or.size_bits(), bits);
            assert_eq!(or.count_ones(), Some(bits));
        }
    }

    #[test]
    fn signed_bits_signs_and_zero() {
        let mut source = SplitMix(7);
        // Each integer approx 1/3 probability.
        let mut count = [0usize; 3];
        for _ in 0..30000 {
            let x = signed_bits(&mut source, 1);
            count[(x.wrapping_to_i32() + 1) as usize] += 1;
        }
        for c in count {
            assert!(9500 < c && c < 10500, "count = {c}");
        }
        assert_eq!(signed_bits(&mut source, 0), 0);
    }

    #[test]
    fn range_is_in_range() {
        let mut source = SplitMix(8);
        let b = Arbi::from(DDigit::MAX);
        let ranges = [
            (Arbi::from(-3), Arbi::from(-2)),
            (Arbi::from(-3), Arbi::from(4)),
            (Arbi::zero(), Arbi::from(4)),
            (Arbi::from(5), Arbi::from(Digit::MAX)),
            (-&b, b.clone()),
            (-&b - 9, -&b),
            (b.clone(), &b * &b),
        ];
        for (lower, upper) in ranges {
            let (mut least, mut greatest) = (upper.clone(), lower.clone());
            for _ in 0..300 {
                let x = range(&mut source, &lower, &upper);
                assert!(lower <= x && x < upper);
                if x < least {
                    least = x.clone();
                }
                if x > greatest {
                    greatest = x;
                }
            }
            if &upper - &lower <= 9 {
                assert_eq!(least, lower);
                assert_eq!(greatest, &upper - 1);
            }
        }
    }

    #[test]
    fn exact_bits_size() {
        let mut source = SplitMix(10);
        assert_eq!(exact_bits(&mut source, 0), 0);
        for bits in 1..=(3 * Digit::BITS as BitCount + 1) {
            let (mut or, mut and) = (Arbi::zero(), Arbi::from(-1));
            for _ in 0..200 {
                let x = exact_bits(&mut source, bits);
                assert!(!x.is_negative());
                assert_eq!(x.size_bits(), bits);
                or |= &x;
                and &= x;
            }
            assert_eq!(or.count_ones(), Some(bits));
            assert_eq!(and, Arbi::one() << (bits - 1));
        }
    }

    #[test]
    fn into_is_as_returned() {
        let mut rng = SplitMix(11);
        let was = [
            Arbi::zero(),
            Arbi::from(-1),
            Arbi::from(Digit::MAX),
            -(Arbi::one() << (5 * Digit::BITS)),
        ];
        for case in 0..300u64 {
            let seed = rng.next();
            let mut x = was[(case % 4) as usize].clone();

            let bits = (rng.next() % (4 * Digit::BITS as u64)) as BitCount;
            bits_into(&mut SplitMix(seed), bits, &mut x);
            assert_eq!(x, super::bits(&mut SplitMix(seed), bits));
            assert!(!x.is_negative());

            let mut upper = super::bits(&mut rng, bits) + 1;
            if case % 3 == 0 {
                upper = Arbi::one() << bits;
            }
            below_into(&mut SplitMix(seed), &upper, &mut x);
            assert_eq!(x, below(&mut SplitMix(seed), &upper));
            assert!(!x.is_negative() && x < upper);

            exact_bits_into(&mut SplitMix(seed), bits, &mut x);
            assert_eq!(x, exact_bits(&mut SplitMix(seed), bits));
            assert_eq!(x.size_bits(), bits);

            signed_bits_into(&mut SplitMix(seed), bits, &mut x);
            assert_eq!(x, signed_bits(&mut SplitMix(seed), bits));

            let lower = -super::bits(&mut rng, bits + 3) + 1;
            if lower < upper {
                let mut y = was[(case % 4) as usize].clone();
                range_into(&mut SplitMix(seed), &lower, &upper, &mut y);
                assert!(lower <= y && y < upper);
            }
            if lower <= upper {
                let mut y = was[((case + 1) % 4) as usize].clone();
                range_inclusive_into(
                    &mut SplitMix(seed),
                    &lower,
                    &upper,
                    &mut y,
                );
                assert!(lower <= y && y <= upper);
            }
        }
    }

    #[test]
    fn range_inclusive_is_in_range() {
        let mut source = SplitMix(12);
        let b = Arbi::from(DDigit::MAX);
        let ranges = [
            (Arbi::from(-3), Arbi::from(-3)),
            (Arbi::zero(), Arbi::zero()),
            (Arbi::from(-3), Arbi::from(4)),
            (Arbi::zero(), Arbi::from(4)),
            (-&b, b.clone()),
            (b.clone(), &b + 6),
        ];
        for (lower, upper) in ranges {
            let (mut least, mut greatest) = (upper.clone(), lower.clone());
            for _ in 0..300 {
                let x = range_inclusive(&mut source, &lower, &upper);
                assert!(lower <= x && x <= upper);
                if x < least {
                    least = x.clone();
                }
                if x > greatest {
                    greatest = x;
                }
            }
            if &upper - &lower <= 9 {
                assert_eq!(least, lower);
                assert_eq!(greatest, upper);
            }
        }
    }
}
