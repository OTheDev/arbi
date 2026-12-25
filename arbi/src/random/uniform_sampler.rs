// See https://docs.rs/rand/0.8.5/rand/distributions/uniform/index.html#extending-uniform-to-support-a-custom-type

use crate::random::generate::{self, RandomDigits};
use crate::Arbi;

/// Sampler of [`Arbi`] integers uniformly distributed over a range.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniformArbi {
    // Instead of the following representation, we could just store lo, hi.
    // However, that approach leads to more memory allocations.
    lower: Arbi,
    delta: Arbi,
}

impl UniformArbi {
    /// Sampler for [lo_incl, hi_excl). `None` if the range is empty.
    pub(crate) fn from_range(lo_incl: &Arbi, hi_excl: &Arbi) -> Option<Self> {
        if lo_incl < hi_excl {
            Some(UniformArbi {
                lower: lo_incl.clone(),
                delta: hi_excl - lo_incl,
            })
        } else {
            None
        }
    }

    /// Sampler for [lo_incl, hi_incl]. `None` if the range is empty.
    pub(crate) fn from_range_inclusive(
        lo_incl: &Arbi,
        hi_incl: &Arbi,
    ) -> Option<Self> {
        if lo_incl <= hi_incl {
            let mut delta = hi_incl - lo_incl;
            delta += 1;
            Some(UniformArbi {
                lower: lo_incl.clone(),
                delta,
            })
        } else {
            None
        }
    }

    /// Draw an integer from the range.
    pub(crate) fn sample_from<S: RandomDigits + ?Sized>(
        &self,
        source: &mut S,
    ) -> Arbi {
        let mut arbi = generate::below(source, &self.delta);
        arbi += &self.lower;
        arbi
    }
}

#[cfg(all(test, feature = "rand_0_8"))]
mod test_uniform_sampler {
    use crate::{Arbi, DDigit, QDigit};
    use rand::distributions::uniform::Uniform;
    use rand::distributions::Distribution;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    #[should_panic]
    fn test_new_panics_on_invalid_range() {
        let (low, high) = (Arbi::from(DDigit::MAX), Arbi::from(DDigit::MAX));
        let _ = Uniform::new(&low, &high);
    }

    #[test]
    #[should_panic]
    fn test_new_inclusive_panics_on_invalid_range() {
        let (low, high) = (
            Arbi::from(QDigit::from(DDigit::MAX) + QDigit::from(1u8)),
            Arbi::from(DDigit::MAX),
        );
        let _ = Uniform::new_inclusive(&low, &high);
    }

    #[test]
    fn test_uniform_repeated() {
        let mut rng = StdRng::seed_from_u64(42);
        // -(2**256 - 1)
        let lower = Arbi::from_str_radix(
            "-ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            16,
        )
        .unwrap();
        // -(2**128 - 1)
        let mut upper = Arbi::from(u128::MAX);
        upper.negate_mut();
        let mid = Arbi::from_str_radix(
            "-800000000000000000000000000000007fffffffffffffffffffffffffffffff",
            16,
        )
        .unwrap();
        let uniform = Uniform::new(&lower, &upper);
        let mut num_above = 0;
        let mut num_below = 0;
        for _ in 0..(i16::MAX >> 1) {
            let arbi = uniform.sample(&mut rng);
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

    #[test]
    fn test_uniform_inclusive_repeated() {
        let mut rng = StdRng::seed_from_u64(42);
        // 2**128 - 1
        let lower = Arbi::from(u128::MAX);
        // 2**256 - 1
        let upper = Arbi::from_str_radix(
            "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            16,
        )
        .unwrap();
        let mid = Arbi::from_str_radix(
            "800000000000000000000000000000007fffffffffffffffffffffffffffffff",
            16,
        )
        .unwrap();
        let uniform = Uniform::new_inclusive(&lower, &upper);
        let mut num_above = 0;
        let mut num_below = 0;
        for _ in 0..(i16::MAX >> 1) {
            let arbi = uniform.sample(&mut rng);
            assert!(arbi >= lower && arbi <= upper);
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
    #[should_panic]
    fn test_sample_single_panics_on_invalid_range() {
        use rand::distributions::uniform::{SampleUniform, UniformSampler};
        let mut rng = StdRng::seed_from_u64(42);
        let (low, high) = (Arbi::from(DDigit::MAX), Arbi::from(DDigit::MAX));
        let _ = <Arbi as SampleUniform>::Sampler::sample_single(
            &low, &high, &mut rng,
        );
    }

    #[test]
    fn test_sample_single_repeated() {
        use rand::distributions::uniform::{SampleUniform, UniformSampler};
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
        for _ in 0..(i16::MAX >> 1) {
            let arbi = <Arbi as SampleUniform>::Sampler::sample_single(
                &lower, &upper, &mut rng,
            );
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

    #[test]
    fn test_uniform_small() {
        let mut rng = StdRng::seed_from_u64(42);

        let lower = Arbi::from(1);
        let upper = Arbi::from(4);

        let uniform = Uniform::new(&lower, &upper);
        let mut count_1 = 0;
        let mut count_2 = 0;
        let mut count_3 = 0;

        for _ in 0..5000 {
            let arbi = uniform.sample(&mut rng);
            assert!(arbi >= lower && arbi < upper);
            match arbi.wrapping_to_i32() {
                1 => count_1 += 1,
                2 => count_2 += 1,
                3 => count_3 += 1,
                _ => panic!("Unexpected value: {}", arbi.wrapping_to_i32()),
            }
        }

        assert!(count_1 > 0, "Value 1 was never sampled");
        assert!(count_2 > 0, "Value 2 was never sampled");
        assert!(count_3 > 0, "Value 3 was never sampled");
    }

    #[test]
    fn test_uniform_inclusive_small() {
        let mut rng = StdRng::seed_from_u64(42);

        let lower = Arbi::from(1);
        let upper = Arbi::from(3);

        let uniform = Uniform::new_inclusive(&lower, &upper);
        let mut count_1 = 0;
        let mut count_2 = 0;
        let mut count_3 = 0;

        for _ in 0..5000 {
            let arbi = uniform.sample(&mut rng);
            assert!(arbi >= lower && arbi <= upper);
            match arbi.wrapping_to_i32() {
                1 => count_1 += 1,
                2 => count_2 += 1,
                3 => count_3 += 1,
                _ => panic!("Unexpected value: {}", arbi.wrapping_to_i32()),
            }
        }

        assert!(count_1 > 0, "Value 1 was never sampled");
        assert!(count_2 > 0, "Value 2 was never sampled");
        assert!(count_3 > 0, "Value 3 was never sampled");
    }
}
