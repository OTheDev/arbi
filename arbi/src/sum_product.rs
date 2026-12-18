//! [`Sum`] and [`Product`], for iterators of integers.

use crate::ops::mul::MUL_KARATSUBA_CUTOFF;
use crate::Arbi;
use alloc::vec::Vec;
use core::iter::{Product, Sum};

/// The sum of the integers of an iterator. `0` if the iterator is empty.
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// let total: Arbi = (1..=100).map(Arbi::from).sum();
/// assert_eq!(total, 5050);
///
/// let none: Arbi = core::iter::empty::<Arbi>().sum();
/// assert_eq!(none, 0);
/// ```
impl Sum for Arbi {
    fn sum<I: Iterator<Item = Arbi>>(mut iter: I) -> Self {
        let Some(mut total) = iter.next() else {
            return Arbi::zero();
        };
        for term in iter {
            total += term;
        }
        total
    }
}

/// The sum of the integers of an iterator. `0` if the iterator is empty.
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// let terms = [Arbi::from(u128::MAX), Arbi::from(1), Arbi::from(-2)];
/// let total: Arbi = terms.iter().sum();
/// assert_eq!(total, u128::MAX - 1);
/// ```
impl<'a> Sum<&'a Arbi> for Arbi {
    fn sum<I: Iterator<Item = &'a Arbi>>(iter: I) -> Self {
        let mut total = Arbi::zero();
        for term in iter {
            total += term;
        }
        total
    }
}

/// The product of the integers of an iterator. `1` if the iterator is empty.
///
/// This can be used to efficiently calculate a factorial.
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// // 25!
/// let factorial: Arbi = (1..=25).map(Arbi::from).product();
/// assert_eq!(factorial.to_string(), "15511210043330985984000000");
///
/// let none: Arbi = core::iter::empty::<Arbi>().product();
/// assert_eq!(none, 1);
/// ```
impl Product for Arbi {
    fn product<I: Iterator<Item = Arbi>>(iter: I) -> Self {
        product(iter)
    }
}

/// The product of the integers of an iterator. `1` if the iterator is empty.
///
/// This can be used to efficiently calculate a factorial.
///
/// # Examples
/// ```
/// use arbi::Arbi;
///
/// let factors = [Arbi::from(u64::MAX), Arbi::from(-3), Arbi::from(2)];
/// let product: Arbi = factors.iter().product();
/// assert_eq!(product, -6 * i128::from(u64::MAX));
/// ```
impl<'a> Product<&'a Arbi> for Arbi {
    fn product<I: Iterator<Item = &'a Arbi>>(iter: I) -> Self {
        product(iter)
    }
}

/// An integer or a reference to one.
trait Factor {
    fn into_arbi(self) -> Arbi;
    fn multiply_into(self, product: &mut Arbi);
}

impl Factor for Arbi {
    #[inline(always)]
    fn into_arbi(self) -> Arbi {
        self
    }

    #[inline(always)]
    fn multiply_into(self, product: &mut Arbi) {
        *product *= self;
    }
}

impl Factor for &Arbi {
    #[inline(always)]
    fn into_arbi(self) -> Arbi {
        self.clone()
    }

    #[inline(always)]
    fn multiply_into(self, product: &mut Arbi) {
        *product *= self;
    }
}

/// Consecutive factors are multiplied one after another, in place, until
/// their product has this many digits.
///
/// Below the size at which multiplication is faster than quadratic, a product
/// tree does not save work.
const SEQUENTIAL_DIGITS: usize = MUL_KARATSUBA_CUTOFF;

fn product<T: Factor>(mut factors: impl Iterator<Item = T>) -> Arbi {
    // The leaves of the tree, products of consecutive factors, each with at
    // least `SEQUENTIAL_DIGITS` digits (apart from the last).
    let mut leaves: Vec<Arbi> = Vec::new();
    let Some(first) = factors.next() else {
        return Arbi::one();
    };
    let mut leaf = first.into_arbi();
    loop {
        while leaf.size() < SEQUENTIAL_DIGITS {
            match factors.next() {
                Some(factor) => factor.multiply_into(&mut leaf),
                None => {
                    // Products that stay small end here
                    if leaves.is_empty() {
                        return leaf;
                    }
                    leaves.push(leaf);
                    return product_tree(&mut leaves);
                }
            }
        }
        leaves.push(leaf);
        match factors.next() {
            Some(factor) => leaf = factor.into_arbi(),
            None => return product_tree(&mut leaves),
        }
    }
}

/// See Bernstein's "Fast multiplication and its applications" (2008), Section
/// 12 on product trees (in particular, 12.4 and 12.5).
fn product_tree(leaves: &mut [Arbi]) -> Arbi {
    match leaves {
        [] => Arbi::one(),
        [only] => core::mem::take(only),
        _ => {
            let middle = (leaves.len() + 1) / 2;
            let (first_half, rest) = leaves.split_at_mut(middle);
            product_tree(first_half) * product_tree(rest)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{product_tree, SEQUENTIAL_DIGITS};
    use crate::util::test::{get_seedable_rng, random_arbi, Rng};
    use crate::{Arbi, Digit};
    use alloc::string::ToString;
    use alloc::vec::Vec;

    fn sequential_product(factors: &[Arbi]) -> Arbi {
        let mut product = Arbi::one();
        for factor in factors {
            product *= factor;
        }
        product
    }

    fn sequential_sum(terms: &[Arbi]) -> Arbi {
        let mut total = Arbi::zero();
        for term in terms {
            total += term;
        }
        total
    }

    #[test]
    fn empty_iterators() {
        let none: [Arbi; 0] = [];
        assert_eq!(none.iter().sum::<Arbi>(), 0);
        assert_eq!(none.iter().product::<Arbi>(), 1);
        assert_eq!(none.clone().into_iter().sum::<Arbi>(), 0);
        assert_eq!(none.into_iter().product::<Arbi>(), 1);
        assert_eq!(product_tree(&mut []), 1);
    }

    #[test]
    fn every_count_up_to_several_levels_of_the_tree() {
        // Small factors, whose product stays one leaf, and factors that are
        // each a leaf of the tree
        for shift in [0, SEQUENTIAL_DIGITS * Digit::BITS as usize] {
            let factors: Vec<Arbi> =
                (2..=70_u32).map(|i| Arbi::from(i) << shift).collect();
            every_count(&factors);
        }
    }

    fn every_count(factors: &[Arbi]) {
        for count in 0..=factors.len() {
            let factors = &factors[..count];
            let product = sequential_product(factors);
            let total = sequential_sum(factors);
            assert_eq!(factors.iter().product::<Arbi>(), product, "{}", count);
            assert_eq!(
                factors.iter().cloned().product::<Arbi>(),
                product,
                "{}",
                count
            );
            assert_eq!(factors.iter().sum::<Arbi>(), total, "{}", count);
            assert_eq!(
                factors.iter().cloned().sum::<Arbi>(),
                total,
                "{}",
                count
            );
        }
    }

    #[test]
    fn integers_of_many_sizes_and_both_signs() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..200 {
            let count = rng.gen_range(0..40_usize);
            let integers: Vec<Arbi> = (0..count)
                .map(|_| random_arbi(rng.gen_range(0..400_usize)))
                .collect();
            let product = sequential_product(&integers);
            let total = sequential_sum(&integers);
            assert_eq!(integers.iter().product::<Arbi>(), product);
            assert_eq!(integers.clone().into_iter().product::<Arbi>(), product);
            assert_eq!(integers.iter().sum::<Arbi>(), total);
            assert_eq!(integers.into_iter().sum::<Arbi>(), total);
        }
    }

    #[test]
    fn a_zero_or_a_one_among_the_factors() {
        for position in 0..9 {
            for special in [0_i32, 1, -1] {
                let mut factors: Vec<Arbi> =
                    (3..11_i32).map(Arbi::from).collect();
                factors.insert(position, Arbi::from(special));
                let expected = sequential_product(&factors);
                assert_eq!(factors.iter().product::<Arbi>(), expected);
                assert_eq!(factors.into_iter().product::<Arbi>(), expected);
            }
        }
    }

    #[test]
    fn factorial_of_one_thousand() {
        let factorial: Arbi = (1..=1000_u32).map(Arbi::from).product();
        let factors: Vec<Arbi> = (1..=1000_u32).map(Arbi::from).collect();
        assert_eq!(factorial, sequential_product(&factors));
        let digits = factorial.to_string();
        assert_eq!(digits.len(), 2568);
        assert_eq!(digits.trim_end_matches('0').len(), 2568 - 249);
    }

    #[test]
    fn an_iterator_is_not_asked_again_after_it_ends() {
        struct Restarting(u32);
        impl Iterator for Restarting {
            type Item = Arbi;
            fn next(&mut self) -> Option<Arbi> {
                self.0 += 1;
                match self.0 {
                    4 => None,
                    n => Some(Arbi::from(n)),
                }
            }
        }
        assert_eq!(Restarting(0).product::<Arbi>(), 6);
        assert_eq!(Restarting(1).product::<Arbi>(), 6);
        assert_eq!(Restarting(2).product::<Arbi>(), 3);
        assert_eq!(Restarting(3).product::<Arbi>(), 1);

        // By reference
        struct RestartingRefs<'a>(&'a [Arbi], usize);
        impl<'a> Iterator for RestartingRefs<'a> {
            type Item = &'a Arbi;
            fn next(&mut self) -> Option<&'a Arbi> {
                self.1 += 1;
                match self.1 {
                    4 => None,
                    n => self.0.get(n - 1),
                }
            }
        }
        let integers: Vec<Arbi> = (2..9_u32).map(Arbi::from).collect();
        assert_eq!(RestartingRefs(&integers, 0).product::<Arbi>(), 24);
        assert_eq!(RestartingRefs(&integers, 1).product::<Arbi>(), 12);
        assert_eq!(RestartingRefs(&integers, 2).product::<Arbi>(), 4);

        // With integers that are each a leaf of the tree
        let shift = SEQUENTIAL_DIGITS * Digit::BITS as usize;
        let leaves: Vec<Arbi> =
            (2..9_u32).map(|i| Arbi::from(i) << shift).collect();
        assert_eq!(
            RestartingRefs(&leaves, 0).product::<Arbi>(),
            Arbi::from(24) << (3 * shift)
        );
        assert_eq!(
            RestartingRefs(&leaves, 1).product::<Arbi>(),
            Arbi::from(12) << (2 * shift)
        );
        assert_eq!(RestartingRefs(&leaves, 2).product::<Arbi>(), leaves[2]);
    }
}
