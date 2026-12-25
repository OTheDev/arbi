//! Random [`Arbi`](crate::Arbi) integers with version 0.10 of
//! [rand](https://docs.rs/rand/0.10).
//!
//! Requires Rust 1.85 (the minimum supported Rust version of rand 0.10).
//!
//! [`RandomArbi`] adds methods to the random number generators of rand 0.10.
//! [`Arbi`](crate::Arbi) implements `SampleUniform` so that it works
//! with the ranges and the `Uniform` distribution of rand.
//!
//! # Examples
//! ```
//! # extern crate rand010 as rand;
//! use arbi::rand_0_10::RandomArbi;
//! use arbi::{Arbi, Pow};
//!
//! use rand::distr::{Distribution, Uniform};
//! use rand::{Rng, RngExt};
//!
//! fn examples<R: Rng>(rng: &mut R) {
//!     // At most 256 bits, exactly 256 bits, and with a sign
//!     let a = rng.random_arbi_bits(256);
//!     assert!(a >= 0 && a.size_bits() <= 256);
//!     let a = rng.random_arbi_exact_bits(256);
//!     assert_eq!(a.size_bits(), 256);
//!     let a = rng.random_arbi_signed_bits(256);
//!     assert!(a.size_bits() <= 256);
//!
//!     // In [0, 10^30), [-10^30, 10^30) and [-10^30, 10^30]
//!     let upper = Arbi::from(10).pow(30_usize);
//!     let lower = -&upper;
//!     let a = rng.random_arbi_below(&upper);
//!     assert!(a >= 0 && a < upper);
//!     let a = rng.random_arbi_range(&lower, &upper);
//!     assert!(lower <= a && a < upper);
//!     let a = rng.random_arbi_range_inclusive(&lower, &upper);
//!     assert!(lower <= a && a <= upper);
//!
//!     // Many integers in the memory of one
//!     let mut a = Arbi::zero();
//!     for _ in 0..100 {
//!         rng.random_arbi_below_into(&upper, &mut a);
//!         assert!(a >= 0 && a < upper);
//!     }
//!
//!     // Many integers from one interval. Length is computed once
//!     let length = &upper - &lower;
//!     for _ in 0..100 {
//!         rng.random_arbi_below_into(&length, &mut a);
//!         a += &lower;
//!         assert!(lower <= a && a < upper);
//!     }
//!
//!     // With rand, a range and a distribution that computes the length once
//!     let a = rng.random_range(lower.clone()..upper.clone());
//!     assert!(lower <= a && a < upper);
//!     let uniform = Uniform::new(&lower, &upper).unwrap();
//!     for _ in 0..100 {
//!         let a = uniform.sample(rng);
//!         assert!(lower <= a && a < upper);
//!     }
//! }
//! # struct Counter(u64);
//! # impl rand::rand_core::TryRng for Counter {
//! #     type Error = core::convert::Infallible;
//! #     fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
//! #         Ok((self.try_next_u64()? >> 32) as u32)
//! #     }
//! #     fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
//! #         self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
//! #         Ok(self.0 ^ (self.0 >> 29))
//! #     }
//! #     fn try_fill_bytes(
//! #         &mut self,
//! #         dst: &mut [u8],
//! #     ) -> Result<(), Self::Error> {
//! #         for byte in dst {
//! #             *byte = (self.try_next_u64()? >> 56) as u8;
//! #         }
//! #         Ok(())
//! #     }
//! # }
//! # fn main() {
//! #     examples(&mut Counter(1));
//! # }
//! ```

use rand010::{Rng, RngExt};

define_random_arbi!(
    "[rand 0.10](https://docs.rs/rand/0.10)",
    Rng,
    fill,
    random
);

impl_sample_uniform!(rand010::distr::uniform, Rng);

#[cfg(test)]
mod tests {
    use crate::random::generate::tests::SplitMix;
    use core::convert::Infallible;
    use rand010::rand_core::TryRng;

    impl TryRng for SplitMix {
        type Error = Infallible;

        fn try_next_u32(&mut self) -> Result<u32, Infallible> {
            Ok((self.next() >> 32) as u32)
        }

        fn try_next_u64(&mut self) -> Result<u64, Infallible> {
            Ok(self.next())
        }

        fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
            for chunk in dst.chunks_mut(8) {
                let bytes = self.next().to_le_bytes();
                chunk.copy_from_slice(&bytes[..chunk.len()]);
            }
            Ok(())
        }
    }

    random_arbi_tests!(rand010::Rng, SplitMix);
    sample_uniform_tests!(rand010, rand010::RngExt, SplitMix);
}
