//! Random [`Arbi`](crate::Arbi) integers with version 0.8 of
//! [rand](https://docs.rs/rand/0.8).
//!
//! [`RandomArbi`] adds methods to the random number generators of rand 0.8.
//! [`Arbi`](crate::Arbi) implements `SampleUniform` so that it works
//! with the ranges and the `Uniform` distribution of rand.
//!
//! # Examples
//! ```
//! use arbi::rand_0_8::RandomArbi;
//! use arbi::{Arbi, Pow};
//!
//! use rand::distributions::{Distribution, Uniform};
//! use rand::rngs::StdRng;
//! use rand::{Rng, SeedableRng};
//!
//! let mut rng = StdRng::seed_from_u64(42);
//!
//! // At most 256 bits, exactly 256 bits, and with a sign
//! let a = rng.random_arbi_bits(256);
//! assert!(a >= 0 && a.size_bits() <= 256);
//! let a = rng.random_arbi_exact_bits(256);
//! assert_eq!(a.size_bits(), 256);
//! let a = rng.random_arbi_signed_bits(256);
//! assert!(a.size_bits() <= 256);
//!
//! // In [0, 10^30), [-10^30, 10^30) and [-10^30, 10^30]
//! let upper = Arbi::from(10).pow(30_usize);
//! let lower = -&upper;
//! let a = rng.random_arbi_below(&upper);
//! assert!(a >= 0 && a < upper);
//! let a = rng.random_arbi_range(&lower, &upper);
//! assert!(lower <= a && a < upper);
//! let a = rng.random_arbi_range_inclusive(&lower, &upper);
//! assert!(lower <= a && a <= upper);
//!
//! // Many integers in the memory of one
//! let mut a = Arbi::zero();
//! for _ in 0..100 {
//!     rng.random_arbi_below_into(&upper, &mut a);
//!     assert!(a >= 0 && a < upper);
//! }
//!
//! // Many integers from one interval. Length is computed once
//! let length = &upper - &lower;
//! for _ in 0..100 {
//!     rng.random_arbi_below_into(&length, &mut a);
//!     a += &lower;
//!     assert!(lower <= a && a < upper);
//! }
//!
//! // With rand, a range and a distribution that computes the length once
//! let a = rng.gen_range(lower.clone()..upper.clone());
//! assert!(lower <= a && a < upper);
//! let uniform = Uniform::new(&lower, &upper);
//! for _ in 0..100 {
//!     let a = uniform.sample(&mut rng);
//!     assert!(lower <= a && a < upper);
//! }
//! ```

// See https://docs.rs/rand/0.8.5/rand/distributions/uniform/index.html#extending-uniform-to-support-a-custom-type

use rand::distributions::uniform::{
    SampleBorrow, SampleUniform, UniformSampler,
};
use rand::Rng;

// https://docs.rs/rand/0.8.5/rand/trait.Rng.html#generic-usage
define_random_arbi!("[rand 0.8](https://docs.rs/rand/0.8)", Rng, fill, gen);

impl UniformSampler for UniformArbi {
    type X = Arbi;

    fn new<B1, B2>(lo_incl: B1, hi_excl: B2) -> Self
    where
        B1: SampleBorrow<Self::X> + Sized,
        B2: SampleBorrow<Self::X> + Sized,
    {
        UniformArbi::from_range(lo_incl.borrow(), hi_excl.borrow())
            .expect(generate::EMPTY_RANGE)
    }

    fn new_inclusive<B1, B2>(lo_incl: B1, hi_incl: B2) -> Self
    where
        B1: SampleBorrow<Self::X> + Sized,
        B2: SampleBorrow<Self::X> + Sized,
    {
        UniformArbi::from_range_inclusive(lo_incl.borrow(), hi_incl.borrow())
            .expect(generate::EMPTY_RANGE)
    }

    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> Self::X {
        self.sample_from(&mut Source(rng))
    }

    fn sample_single<R: Rng + ?Sized, B1, B2>(
        lo_incl: B1,
        hi_excl: B2,
        rng: &mut R,
    ) -> Self::X
    where
        B1: SampleBorrow<Self::X> + Sized,
        B2: SampleBorrow<Self::X> + Sized,
    {
        generate::range(&mut Source(rng), lo_incl.borrow(), hi_excl.borrow())
    }

    fn sample_single_inclusive<R: Rng + ?Sized, B1, B2>(
        lo_incl: B1,
        hi_incl: B2,
        rng: &mut R,
    ) -> Self::X
    where
        B1: SampleBorrow<Self::X> + Sized,
        B2: SampleBorrow<Self::X> + Sized,
    {
        generate::range_inclusive(
            &mut Source(rng),
            lo_incl.borrow(),
            hi_incl.borrow(),
        )
    }
}

impl SampleUniform for Arbi {
    type Sampler = UniformArbi;
}

#[cfg(test)]
mod tests {
    use super::RandomArbi;
    use crate::Arbi;
    use rand::rngs::mock::StepRng;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    mod common {
        random_arbi_tests!(
            rand::RngCore,
            <rand::rngs::StdRng as rand::SeedableRng>::seed_from_u64
        );
    }

    #[test]
    #[should_panic(expected = "upper bound is not positive")]
    fn test_random_arbi_below_where_upper_is_zero() {
        let mut rng = StepRng::new(42, 0);
        let upper_excl = Arbi::zero();
        let _ = rng.random_arbi_below(&upper_excl);
    }

    #[test]
    #[should_panic(expected = "upper bound is not positive")]
    fn test_random_arbi_below_where_upper_is_negative() {
        let mut rng = StepRng::new(42, 0);
        let upper_excl = Arbi::from(-5);
        let _ = rng.random_arbi_below(&upper_excl);
    }

    #[test]
    #[should_panic(expected = "empty range")]
    fn test_random_arbi_range_where_range_is_invalid() {
        let mut rng = StepRng::new(42, 0);
        let lower_incl = Arbi::zero();
        let upper_excl = Arbi::from(-1000);
        let _ = rng.random_arbi_range(&lower_incl, &upper_excl);
    }

    #[test]
    #[should_panic(expected = "capacity overflow")]
    fn test_random_arbi_bits_panics_if_max_bits_exceeded() {
        let mut rng = StepRng::new(42, 1);
        let _ = rng.random_arbi_bits(Arbi::MAX_BITS + 1);
    }

    #[test]
    #[should_panic(expected = "capacity overflow")]
    fn test_random_arbi_signed_bits_panics_if_max_bits_exceeded() {
        let mut rng = StepRng::new(42, 1);
        let _ = rng.random_arbi_signed_bits(Arbi::MAX_BITS + 1);
    }

    #[test]
    fn test_random_arbi_bits_is_zero_if_bits_is_zero() {
        let mut rng = StepRng::new(42, 1);
        let a = rng.random_arbi_bits(0);
        assert_eq!(a, 0);
    }

    #[test]
    fn test_random_arbi_signed_bits_is_zero_if_bits_is_zero() {
        let mut rng = StepRng::new(42, 1);
        let a = rng.random_arbi_signed_bits(0);
        assert_eq!(a, 0);
    }

    #[test]
    fn test_random_arbi_range_is_zero_for_0_to_1() {
        let mut rng = StepRng::new(42, 1);
        let a = rng.random_arbi_range(&Arbi::ZERO, &Arbi::from(1));
        assert_eq!(a, 0);
    }

    #[test]
    fn test_random_arbi_below_is_zero_for_1_upperbound() {
        let mut rng = StepRng::new(42, 1);
        let a = rng.random_arbi_below(&Arbi::from(1));
        assert_eq!(a, 0);
    }

    #[test]
    fn test_random_arbi_bits_repeated() {
        let mut rng = StdRng::seed_from_u64(42);
        let mid = Arbi::from_str_radix(
            "3138550867693340381917894711603833208051177722232017256447",
            10,
        )
        .unwrap();
        let mut num_above = 0;
        let mut num_below = 0;
        for _ in 0..i16::MAX {
            let arbi = rng.random_arbi_bits(192);
            assert!(arbi >= 0);
            assert!(arbi.size_bits() <= 192);
            if arbi > mid {
                num_above += 1;
            } else if arbi < mid {
                num_below += 1;
            }
        }
        let ratio = num_above as f64 / num_below as f64;
        assert!(0.95 < ratio && ratio < 1.05);
    }

    #[test]
    fn test_random_arbi_signed_bits_repeated() {
        let mut rng = StdRng::seed_from_u64(42);
        let mid = 0;
        let mut num_above = 0;
        let mut num_below = 0;
        for _ in 0..i16::MAX {
            let arbi = rng.random_arbi_signed_bits(256);
            assert!(arbi.size_bits() <= 256);
            if arbi > mid {
                num_above += 1;
            } else if arbi < mid {
                num_below += 1;
            }
        }
        let ratio = num_above as f64 / num_below as f64;
        assert!(0.95 < ratio && ratio < 1.05);
    }

    #[test]
    fn test_random_arbi_below_repeated() {
        let mut rng = StdRng::seed_from_u64(42);
        let upper_excl = Arbi::from_str_radix(
            // 2**256 - 1
            "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            16,
        )
        .unwrap();
        let mid = upper_excl.clone() >> 1;
        let mut num_above = 0;
        let mut num_below = 0;
        for _ in 0..i16::MAX {
            let arbi = rng.random_arbi_below(&upper_excl);
            assert!(arbi >= 0 && arbi < upper_excl);
            if arbi > mid {
                num_above += 1;
            } else if arbi < mid {
                num_below += 1;
            }
        }
        let ratio = num_above as f64 / num_below as f64;
        assert!(0.95 < ratio && ratio < 1.05);
    }

    #[test]
    fn test_random_arbi_range_repeated() {
        let mut rng = StdRng::seed_from_u64(42);
        // -(2**256 - 1)
        let lower = Arbi::from_str_radix(
            "-ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            16,
        )
        .unwrap();
        // 2**256 - 1
        let upper = Arbi::from_str_radix(
            "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            16,
        )
        .unwrap();
        let mid = 0;
        let mut num_above = 0;
        let mut num_below = 0;
        for _ in 0..i16::MAX {
            let arbi = rng.random_arbi_range(&lower, &upper);
            assert!(arbi >= lower && arbi < upper);
            if arbi > mid {
                num_above += 1;
            } else if arbi < mid {
                num_below += 1;
            }
        }
        let ratio = num_above as f64 / num_below as f64;
        assert!(0.95 < ratio && ratio < 1.05);
    }
}
