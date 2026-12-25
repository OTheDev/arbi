#![cfg(any(feature = "rand_0_8", feature = "rand_0_9", feature = "rand_0_10"))]

mod generate;
mod uniform_sampler;

macro_rules! define_random_arbi {
    ($rand:literal, $Rng:path, $fill:ident, $value:ident) => {
        use crate::random::generate::{self, RandomDigits};
        pub use crate::random::uniform_sampler::UniformArbi;
        use crate::{Arbi, BitCount, Digit};

        /// RNG
        pub(crate) struct Source<'a, R: ?Sized>(pub(crate) &'a mut R);

        impl<R: $Rng + ?Sized> RandomDigits for Source<'_, R> {
            #[inline(always)]
            fn fill(&mut self, digits: &mut [Digit]) {
                self.0.$fill(digits)
            }

            #[inline(always)]
            fn digit(&mut self) -> Digit {
                self.0.$value()
            }

            #[inline(always)]
            fn bit(&mut self) -> bool {
                self.0.$value()
            }
        }

        mod sealed {
            pub trait Sealed {}
        }

        impl<T: $Rng + ?Sized> sealed::Sealed for T {}

        #[doc = concat!(
            "Random [`Arbi`] integers from the random number generators of ",
            $rand, "."
        )]
        ///
        /// Each integer in a given range is equally likely given a uniformly
        /// distributed random number generator.
        ///
        /// For secrets, use a cryptographically secure generator.
        ///
        /// The integers drawn from a generator in a given state are not
        /// guaranteed to be the same in another version of arbi, with another
        /// version of rand, or on a platform with another [`Digit`] size.
        pub trait RandomArbi: sealed::Sealed {
            /// Return a random integer in the closed interval
            /// \\( [0, \\; 2^{\text{bits}} - 1] \\).
            ///
            /// # Panics
            /// Panics if `Vec`'s maximum capacity is exceeded, that is, `bits`
            /// exceeds [`Arbi::MAX_BITS`] (or if the allocator reports
            /// allocation failure).
            fn random_arbi_bits(&mut self, bits: BitCount) -> Arbi;

            /// Set `dest` to a random integer in the closed interval
            /// \\( [0, \\; 2^{\text{bits}} - 1] \\), reusing its memory if
            /// it has enough.
            ///
            /// The integer is the one [`random_arbi_bits()`] would return.
            ///
            /// [`random_arbi_bits()`]: RandomArbi::random_arbi_bits
            ///
            /// # Panics
            /// Panics if `Vec`'s maximum capacity is exceeded, that is, `bits`
            /// exceeds [`Arbi::MAX_BITS`] (or if the allocator reports
            /// allocation failure).
            fn random_arbi_bits_into(
                &mut self,
                bits: BitCount,
                dest: &mut Arbi,
            );

            /// Return a random integer in the closed interval
            /// \\( [2^{\text{bits} - 1}, \\; 2^{\text{bits}} - 1] \\)
            /// (zero if `bits` is zero).
            ///
            /// [`Arbi::size_bits()`] of the integer is `bits`.
            ///
            /// # Panics
            /// Panics if `Vec`'s maximum capacity is exceeded, that is, `bits`
            /// exceeds [`Arbi::MAX_BITS`] (or if the allocator reports
            /// allocation failure).
            fn random_arbi_exact_bits(&mut self, bits: BitCount) -> Arbi;

            /// Set `dest` to a random integer in the closed interval
            /// \\( [2^{\text{bits} - 1}, \\; 2^{\text{bits}} - 1] \\)
            /// (zero if `bits` is zero), reusing its memory if it has enough.
            ///
            /// The integer is the one [`random_arbi_exact_bits()`] would
            /// return.
            ///
            /// [`random_arbi_exact_bits()`]: RandomArbi::random_arbi_exact_bits
            ///
            /// # Panics
            /// Panics if `Vec`'s maximum capacity is exceeded, that is, `bits`
            /// exceeds [`Arbi::MAX_BITS`] (or if the allocator reports
            /// allocation failure).
            fn random_arbi_exact_bits_into(
                &mut self,
                bits: BitCount,
                dest: &mut Arbi,
            );

            /// Return a random integer in the closed interval
            /// \\( [-(2^{\text{bits}} - 1), \\; 2^{\text{bits}} - 1] \\).
            ///
            /// # Panics
            /// Panics if `Vec`'s maximum capacity is exceeded, that is, `bits`
            /// exceeds [`Arbi::MAX_BITS`] (or if the allocator reports
            /// allocation failure).
            fn random_arbi_signed_bits(&mut self, bits: BitCount) -> Arbi;

            /// Set `dest` to a random integer in the closed interval
            /// \\( [-(2^{\text{bits}} - 1), \\; 2^{\text{bits}} - 1] \\),
            /// reusing its memory if it has enough.
            ///
            /// The integer is the one [`random_arbi_signed_bits()`] would
            /// return.
            ///
            /// [`random_arbi_signed_bits()`]:
            ///     RandomArbi::random_arbi_signed_bits
            ///
            /// # Panics
            /// Panics if `Vec`'s maximum capacity is exceeded, that is, `bits`
            /// exceeds [`Arbi::MAX_BITS`] (or if the allocator reports
            /// allocation failure).
            fn random_arbi_signed_bits_into(
                &mut self,
                bits: BitCount,
                dest: &mut Arbi,
            );

            /// Return a random integer in the half-open interval
            /// \\( [0, \\; \text{upper_excl}) \\).
            ///
            /// # Panics
            /// Panics if `upper_excl` is zero or negative.
            fn random_arbi_below(&mut self, upper_excl: &Arbi) -> Arbi;

            /// Set `dest` to a random integer in the half-open interval
            /// \\( [0, \\; \text{upper_excl}) \\), reusing its memory if it has
            /// enough.
            ///
            /// The integer is the one [`random_arbi_below()`] would return.
            ///
            /// [`random_arbi_below()`]: RandomArbi::random_arbi_below
            ///
            /// # Panics
            /// Panics if `upper_excl` is zero or negative.
            fn random_arbi_below_into(
                &mut self,
                upper_excl: &Arbi,
                dest: &mut Arbi,
            );

            /// Return a random integer in the half-open interval
            /// \\( [\text{lower_incl}, \\; \text{upper_excl}) \\).
            ///
            /// # Panics
            /// Panics if `lower_incl >= upper_excl`.
            fn random_arbi_range(
                &mut self,
                lower_incl: &Arbi,
                upper_excl: &Arbi,
            ) -> Arbi;

            /// Set `dest` to a random integer in the half-open interval
            /// \\( [\text{lower_incl}, \\; \text{upper_excl}) \\), reusing
            /// its memory if it has enough.
            ///
            /// The integer is the one [`random_arbi_range()`] would return.
            ///
            /// [`random_arbi_range()`]: RandomArbi::random_arbi_range
            ///
            /// # Panics
            /// Panics if `lower_incl >= upper_excl`.
            fn random_arbi_range_into(
                &mut self,
                lower_incl: &Arbi,
                upper_excl: &Arbi,
                dest: &mut Arbi,
            );

            /// Return a random integer in the closed interval
            /// \\( [\text{lower_incl}, \\; \text{upper_incl}] \\).
            ///
            /// # Panics
            /// Panics if `lower_incl > upper_incl`.
            fn random_arbi_range_inclusive(
                &mut self,
                lower_incl: &Arbi,
                upper_incl: &Arbi,
            ) -> Arbi;

            /// Set `dest` to a random integer in the closed interval
            /// \\( [\text{lower_incl}, \\; \text{upper_incl}] \\), reusing
            /// its memory if it has enough.
            ///
            /// The integer is the one [`random_arbi_range_inclusive()`]
            /// would return.
            ///
            /// [`random_arbi_range_inclusive()`]:
            ///     RandomArbi::random_arbi_range_inclusive
            ///
            /// # Panics
            /// Panics if `lower_incl > upper_incl`.
            fn random_arbi_range_inclusive_into(
                &mut self,
                lower_incl: &Arbi,
                upper_incl: &Arbi,
                dest: &mut Arbi,
            );
        }

        impl<T: $Rng + ?Sized> RandomArbi for T {
            fn random_arbi_bits(&mut self, bits: BitCount) -> Arbi {
                generate::bits(&mut Source(self), bits)
            }

            fn random_arbi_bits_into(
                &mut self,
                bits: BitCount,
                dest: &mut Arbi,
            ) {
                generate::bits_into(&mut Source(self), bits, dest)
            }

            fn random_arbi_exact_bits(&mut self, bits: BitCount) -> Arbi {
                generate::exact_bits(&mut Source(self), bits)
            }

            fn random_arbi_signed_bits(&mut self, bits: BitCount) -> Arbi {
                generate::signed_bits(&mut Source(self), bits)
            }

            fn random_arbi_below(&mut self, upper_excl: &Arbi) -> Arbi {
                generate::below(&mut Source(self), upper_excl)
            }

            fn random_arbi_below_into(
                &mut self,
                upper_excl: &Arbi,
                dest: &mut Arbi,
            ) {
                generate::below_into(&mut Source(self), upper_excl, dest)
            }

            fn random_arbi_range(
                &mut self,
                lower_incl: &Arbi,
                upper_excl: &Arbi,
            ) -> Arbi {
                generate::range(&mut Source(self), lower_incl, upper_excl)
            }

            fn random_arbi_range_inclusive(
                &mut self,
                lower_incl: &Arbi,
                upper_incl: &Arbi,
            ) -> Arbi {
                generate::range_inclusive(
                    &mut Source(self),
                    lower_incl,
                    upper_incl,
                )
            }

            fn random_arbi_exact_bits_into(
                &mut self,
                bits: BitCount,
                dest: &mut Arbi,
            ) {
                generate::exact_bits_into(&mut Source(self), bits, dest)
            }

            fn random_arbi_signed_bits_into(
                &mut self,
                bits: BitCount,
                dest: &mut Arbi,
            ) {
                generate::signed_bits_into(&mut Source(self), bits, dest)
            }

            fn random_arbi_range_into(
                &mut self,
                lower_incl: &Arbi,
                upper_excl: &Arbi,
                dest: &mut Arbi,
            ) {
                generate::range_into(
                    &mut Source(self),
                    lower_incl,
                    upper_excl,
                    dest,
                )
            }

            fn random_arbi_range_inclusive_into(
                &mut self,
                lower_incl: &Arbi,
                upper_incl: &Arbi,
                dest: &mut Arbi,
            ) {
                generate::range_inclusive_into(
                    &mut Source(self),
                    lower_incl,
                    upper_incl,
                    dest,
                )
            }
        }
    };
}

#[cfg(any(feature = "rand_0_9", feature = "rand_0_10"))]
macro_rules! impl_sample_uniform {
    ($($uniform:ident)::+, $Rng:path) => {
        use $($uniform)::+::{
            Error, SampleBorrow, SampleUniform, UniformSampler,
        };

        impl UniformSampler for UniformArbi {
            type X = Arbi;

            fn new<B1, B2>(lo_incl: B1, hi_excl: B2) -> Result<Self, Error>
            where
                B1: SampleBorrow<Self::X> + Sized,
                B2: SampleBorrow<Self::X> + Sized,
            {
                UniformArbi::from_range(lo_incl.borrow(), hi_excl.borrow())
                    .ok_or(Error::EmptyRange)
            }

            fn new_inclusive<B1, B2>(
                lo_incl: B1,
                hi_incl: B2,
            ) -> Result<Self, Error>
            where
                B1: SampleBorrow<Self::X> + Sized,
                B2: SampleBorrow<Self::X> + Sized,
            {
                UniformArbi::from_range_inclusive(
                    lo_incl.borrow(),
                    hi_incl.borrow(),
                )
                .ok_or(Error::EmptyRange)
            }

            fn sample<R: $Rng + ?Sized>(&self, rng: &mut R) -> Self::X {
                self.sample_from(&mut Source(rng))
            }

            fn sample_single<R: $Rng + ?Sized, B1, B2>(
                lo_incl: B1,
                hi_excl: B2,
                rng: &mut R,
            ) -> Result<Self::X, Error>
            where
                B1: SampleBorrow<Self::X> + Sized,
                B2: SampleBorrow<Self::X> + Sized,
            {
                let (lo, hi): (&Arbi, &Arbi) =
                    (lo_incl.borrow(), hi_excl.borrow());
                if lo >= hi {
                    return Err(Error::EmptyRange);
                }
                Ok(generate::range(&mut Source(rng), lo, hi))
            }

            fn sample_single_inclusive<R: $Rng + ?Sized, B1, B2>(
                lo_incl: B1,
                hi_incl: B2,
                rng: &mut R,
            ) -> Result<Self::X, Error>
            where
                B1: SampleBorrow<Self::X> + Sized,
                B2: SampleBorrow<Self::X> + Sized,
            {
                let (lo, hi): (&Arbi, &Arbi) =
                    (lo_incl.borrow(), hi_incl.borrow());
                if lo > hi {
                    return Err(Error::EmptyRange);
                }
                Ok(generate::range_inclusive(&mut Source(rng), lo, hi))
            }
        }

        impl SampleUniform for Arbi {
            type Sampler = UniformArbi;
        }
    };
}

#[cfg(test)]
macro_rules! random_arbi_tests {
    ($DynRng:path, $rng:expr) => {
        use super::RandomArbi;
        use crate::{Arbi, BitCount, Digit};

        #[test]
        #[should_panic(expected = "upper bound is not positive")]
        fn below_zero() {
            let _ = $rng(1).random_arbi_below(&Arbi::zero());
        }

        #[test]
        #[should_panic(expected = "upper bound is not positive")]
        fn below_negative() {
            let _ = $rng(1).random_arbi_below(&Arbi::from(-5));
        }

        #[test]
        #[should_panic(expected = "upper bound is not positive")]
        fn below_into_zero() {
            let mut x = Arbi::from(3);
            $rng(1).random_arbi_below_into(&Arbi::zero(), &mut x);
        }

        #[test]
        #[should_panic(expected = "empty range")]
        fn range_empty() {
            let _ = $rng(1).random_arbi_range(&Arbi::from(2), &Arbi::from(2));
        }

        #[test]
        #[should_panic(expected = "empty range")]
        fn range_inclusive_empty() {
            let _ = $rng(1)
                .random_arbi_range_inclusive(&Arbi::from(2), &Arbi::from(1));
        }

        #[test]
        #[should_panic(expected = "empty range")]
        fn range_into_empty() {
            let mut x = Arbi::zero();
            $rng(1).random_arbi_range_into(
                &Arbi::from(2),
                &Arbi::from(2),
                &mut x,
            );
        }

        #[test]
        #[should_panic(expected = "empty range")]
        fn range_inclusive_into_empty() {
            let mut x = Arbi::zero();
            $rng(1).random_arbi_range_inclusive_into(
                &Arbi::from(2),
                &Arbi::from(1),
                &mut x,
            );
        }

        #[test]
        #[should_panic(expected = "capacity overflow")]
        fn bits_more_than_max_bits() {
            let _ = $rng(1).random_arbi_bits(Arbi::MAX_BITS + 1);
        }

        #[test]
        #[should_panic(expected = "capacity overflow")]
        fn exact_bits_more_than_max_bits() {
            let _ = $rng(1).random_arbi_exact_bits(Arbi::MAX_BITS + 1);
        }

        #[test]
        #[should_panic(expected = "capacity overflow")]
        fn signed_bits_more_than_max_bits() {
            let _ = $rng(1).random_arbi_signed_bits(Arbi::MAX_BITS + 1);
        }

        /// Panic doesn't change integer
        #[test]
        fn into_more_than_max_bits() {
            extern crate std;
            use std::panic::{catch_unwind, AssertUnwindSafe};

            let bits = Arbi::MAX_BITS + 1;
            let mut x = Arbi::from(-5);
            for method in 0..3 {
                let result = catch_unwind(AssertUnwindSafe(|| {
                    let mut rng = $rng(1);
                    match method {
                        0 => rng.random_arbi_bits_into(bits, &mut x),
                        1 => rng.random_arbi_exact_bits_into(bits, &mut x),
                        _ => rng.random_arbi_signed_bits_into(bits, &mut x),
                    }
                }));
                assert!(result.is_err());
                assert_eq!(x, -5);
            }
        }

        #[test]
        fn random_arbi() {
            let mut rng = $rng(2);
            let two = Arbi::from(2);
            assert_eq!(rng.random_arbi_bits(0), 0);
            assert_eq!(rng.random_arbi_exact_bits(0), 0);
            assert_eq!(rng.random_arbi_exact_bits(1), 1);
            assert_eq!(rng.random_arbi_signed_bits(0), 0);
            assert_eq!(rng.random_arbi_below(&Arbi::from(1)), 0);
            assert_eq!(
                rng.random_arbi_range(&Arbi::from(-1), &Arbi::zero()),
                -1
            );
            assert_eq!(rng.random_arbi_range_inclusive(&two, &two), 2);

            let bits = 3 * Digit::BITS as BitCount - 1;
            let upper = Arbi::from(3) << (bits - 2);
            let lower = -&upper;
            let (mut negative, mut upper_half, mut below_upper_half) =
                (0, 0, 0);
            let mut into = Arbi::from(-1);
            let draws = 4000;
            for _ in 0..draws {
                let x = rng.random_arbi_bits(bits);
                assert!(!x.is_negative() && x.size_bits() <= bits);
                if x.size_bits() == bits {
                    upper_half += 1;
                }

                rng.random_arbi_bits_into(bits, &mut into);
                assert!(!into.is_negative() && into.size_bits() <= bits);

                let x = rng.random_arbi_exact_bits(bits);
                assert!(!x.is_negative() && x.size_bits() == bits);

                let x = rng.random_arbi_signed_bits(bits);
                assert!(x.size_bits() <= bits);
                if x.is_negative() {
                    negative += 1;
                }

                let x = rng.random_arbi_below(&upper);
                assert!(!x.is_negative() && x < upper);
                if x.size_bits() == bits {
                    below_upper_half += 1;
                }

                rng.random_arbi_below_into(&upper, &mut into);
                assert!(!into.is_negative() && into < upper);

                rng.random_arbi_exact_bits_into(bits, &mut into);
                assert!(!into.is_negative() && into.size_bits() == bits);

                rng.random_arbi_signed_bits_into(bits, &mut into);
                assert!(into.size_bits() <= bits);

                rng.random_arbi_range_into(&lower, &upper, &mut into);
                assert!(lower <= into && into < upper);

                rng.random_arbi_range_inclusive_into(&lower, &upper, &mut into);
                assert!(lower <= into && into <= upper);

                let x = rng.random_arbi_range(&lower, &upper);
                assert!(lower <= x && x < upper);

                let x = rng.random_arbi_range_inclusive(&lower, &upper);
                assert!(lower <= x && x <= upper);
            }
            // Probabilities 1/2, 1/2 and 1/3
            assert!(1800 < upper_half && upper_half < 2200);
            assert!(1800 < negative && negative < 2200);
            assert!(1150 < below_upper_half && below_upper_half < 1520);
        }

        #[test]
        fn random_arbi_dyn() {
            let mut rng = $rng(3);
            let rng: &mut dyn $DynRng = &mut rng;
            let upper = Arbi::from(1000);
            let mut into = Arbi::zero();
            assert!(rng.random_arbi_bits(70).size_bits() <= 70);
            assert!(rng.random_arbi_exact_bits(70).size_bits() == 70);
            assert!(rng.random_arbi_signed_bits(70).size_bits() <= 70);
            assert!(rng.random_arbi_below(&upper) < upper);
            assert!(rng.random_arbi_range(&Arbi::from(999), &upper) == 999);
            assert!(rng.random_arbi_range_inclusive(&upper, &upper) == 1000);
            rng.random_arbi_bits_into(70, &mut into);
            assert!(into.size_bits() <= 70);
            rng.random_arbi_below_into(&upper, &mut into);
            assert!(into < upper);
        }
    };
}

#[cfg(all(test, any(feature = "rand_0_9", feature = "rand_0_10")))]
macro_rules! sample_uniform_tests {
    ($rand:ident, $RngExt:path, $rng:expr) => {
        #[test]
        fn sample_uniform() {
            use $RngExt as _;
            use $rand::distr::uniform::{Error, Uniform};
            use $rand::distr::Distribution;

            let mut rng = $rng(4);
            let (lo, hi) = (Arbi::from(-3), Arbi::from(4));
            assert_eq!(Uniform::new(&hi, &lo).unwrap_err(), Error::EmptyRange);
            assert_eq!(Uniform::new(&lo, &lo).unwrap_err(), Error::EmptyRange);
            assert_eq!(
                Uniform::new_inclusive(&hi, &lo).unwrap_err(),
                Error::EmptyRange
            );

            // [-3, 4) and [-3, 4]
            let all_but_4 = [true, true, true, true, true, true, true, false];
            let mut seen = [false; 8];
            let uniform = Uniform::new(&lo, &hi).unwrap();
            for _ in 0..500 {
                let x = uniform.sample(&mut rng);
                assert!(lo <= x && x < hi);
                seen[(x.wrapping_to_i32() + 3) as usize] = true;
            }
            assert_eq!(seen, all_but_4);
            let uniform = Uniform::new_inclusive(&lo, &hi).unwrap();
            for _ in 0..500 {
                let x = uniform.sample(&mut rng);
                assert!(lo <= x && x <= hi);
                seen[(x.wrapping_to_i32() + 3) as usize] = true;
            }
            assert_eq!(seen, [true; 8]);

            // sample_single(), sample_single_inclusive()
            let mut seen = [false; 8];
            for _ in 0..500 {
                let x = rng.random_range(lo.clone()..hi.clone());
                assert!(lo <= x && x < hi);
                seen[(x.wrapping_to_i32() + 3) as usize] = true;
            }
            assert_eq!(seen, all_but_4);
            for _ in 0..500 {
                let x = rng.random_range(lo.clone()..=hi.clone());
                assert!(lo <= x && x <= hi);
                seen[(x.wrapping_to_i32() + 3) as usize] = true;
            }
            assert_eq!(seen, [true; 8]);

            // One int
            let uniform = Uniform::new_inclusive(&lo, &lo).unwrap();
            assert_eq!(uniform.sample(&mut rng), lo);
            assert_eq!(rng.random_range(lo.clone()..=lo.clone()), lo);

            // Many digits
            let hi = Arbi::from(7) << 200u32;
            let lo = -(&hi) - 5;
            let uniform = Uniform::new(&lo, &hi).unwrap();
            let mut negative = 0;
            for _ in 0..2000 {
                let x = uniform.sample(&mut rng);
                assert!(lo <= x && x < hi);
                if x.is_negative() {
                    negative += 1;
                }
            }
            assert!(900 < negative && negative < 1100);
        }
    };
}

#[cfg(feature = "rand_0_10")]
#[cfg_attr(docsrs, doc(cfg(feature = "rand_0_10")))]
pub mod rand_0_10;
#[cfg(feature = "rand_0_8")]
#[cfg_attr(docsrs, doc(cfg(feature = "rand_0_8")))]
pub mod rand_0_8;
#[cfg(feature = "rand_0_9")]
#[cfg_attr(docsrs, doc(cfg(feature = "rand_0_9")))]
pub mod rand_0_9;
