/*
Copyright 2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

use crate::{Arbi, DDigit, Digit};
use core::hash::{Hash, Hasher};

/// Two equal `Arbi` integers have equal hashes.
///
/// An `Arbi` can be used as a key in hash-based collections such as
/// [`HashMap`](https://doc.rust-lang.org/std/collections/struct.HashMap.html)
/// and
/// [`HashSet`](https://doc.rust-lang.org/std/collections/struct.HashSet.html).
///
/// # Note
/// As with the primitive integer types, "\[d\]ue to differences in endianness
/// and type sizes, data fed by `Hash` to a `Hasher` should not be considered
/// portable across platforms". See
/// <https://doc.rust-lang.org/std/hash/trait.Hash.html#portability>.
///
/// # Examples
/// ```
/// use arbi::{Arbi, Pow};
/// use std::collections::HashSet;
///
/// let mut set = HashSet::new();
/// set.insert(Arbi::from(10).pow(30_usize));
/// set.insert(Arbi::from(-7));
///
/// assert!(set.contains(&Arbi::from_str_radix("-7", 10).unwrap()));
/// assert!(set.contains(&(Arbi::from(10).pow(29_usize) * 10)));
/// assert!(!set.contains(&Arbi::from(7)));
/// ```
impl Hash for Arbi {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // See Arbi::cmp_()
        let header = (self.vec.len() << 1) | usize::from(self.neg);
        match self.vec[..] {
            [] => state.write_usize(header),
            [digit] => {
                // one digit case
                // usize should never be wider than a Digit
                let (header, digit) = (header as DDigit, digit as DDigit);
                let both = if cfg!(target_endian = "little") {
                    (digit << Digit::BITS) | header
                } else {
                    (header << Digit::BITS) | digit
                };
                both.hash(state);
            }
            _ => {
                state.write_usize(header);
                Digit::hash_slice(&self.vec, state);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use crate::util::test::{get_seedable_rng, random_arbi, Rng};
    use crate::{Arbi, Digit};
    use alloc::string::ToString;
    use core::hash::{Hash, Hasher};
    use std::collections::hash_map::DefaultHasher;
    use std::collections::{HashMap, HashSet};

    fn hash_of(x: &Arbi) -> u64 {
        let mut hasher = DefaultHasher::new();
        x.hash(&mut hasher);
        hasher.finish()
    }

    fn assert_eq_and_same_hash(x: &Arbi, y: &Arbi) {
        assert_eq!(x, y);
        assert_eq!(hash_of(x), hash_of(y), "{} hashed differently", x);
    }

    #[test]
    fn unequal_values_have_unequal_hashes() {
        fn assert_ne_and_different_hash(x: &Arbi, y: &Arbi) {
            assert_ne!(x, y);
            assert_ne!(hash_of(x), hash_of(y), "{} and {}", x, y);
        }

        let (mut rng, _) = get_seedable_rng();
        for digits in 1..=5_usize {
            for _ in 0..200 {
                let bits = (digits - 1) * Digit::BITS as usize
                    + rng.gen_range(1..=Digit::BITS as usize);
                let mut x = random_arbi(bits);
                if x.is_zero() {
                    continue;
                }
                if rng.gen::<bool>() {
                    x = -x;
                }

                assert_ne_and_different_hash(&x, &-&x);

                let mut y = x.clone();
                let i = rng.gen_range(0..y.size());
                y.vec[i] ^= 1 << rng.gen_range(0..Digit::BITS);
                y.trim();
                assert_ne_and_different_hash(&x, &y);

                assert_ne_and_different_hash(&x, &(&x << Digit::BITS));
                let mut y = x.clone();
                y.vec.pop();
                y.trim();
                assert_ne_and_different_hash(&x, &y);

                assert_ne_and_different_hash(&x, &Arbi::zero());
            }
        }
    }

    #[test]
    fn zero_has_one_hash() {
        let a = Arbi::from(Digit::MAX);
        let zeros = [
            Arbi::zero(),
            Arbi::new(),
            Arbi::default(),
            Arbi::from(0),
            Arbi::with_capacity(100),
            -Arbi::zero(),
            &a - &a,
            -&a + &a,
            &a * Arbi::zero(),
            Arbi::zero() * -&a,
            Arbi::zero() / &a,
            (-&a) % &a,
            &a >> 4096_u32,
            Arbi::from_str_radix("-0", 10).unwrap(),
        ];
        for z in &zeros {
            assert_eq_and_same_hash(z, &zeros[0]);
        }
    }

    #[test]
    fn capacity_does_not_affect_hash() {
        let x = Arbi::from(-123456789_i64);
        let mut y = Arbi::with_capacity(1000);
        y += &x;
        assert!(y.capacity() > x.capacity());
        assert_eq_and_same_hash(&x, &y);
    }

    #[test]
    fn equal_values_from_different_computations_have_equal_hashes() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..2000 {
            let mut x =
                random_arbi(rng.gen_range(0..=6 * Digit::BITS as usize));
            let mut y =
                random_arbi(rng.gen_range(0..=6 * Digit::BITS as usize));
            if rng.gen::<bool>() {
                x = -x;
            }
            if rng.gen::<bool>() {
                y = -y;
            }

            // Roundtrips
            assert_eq_and_same_hash(&x, &x.clone());
            assert_eq_and_same_hash(&x, &x.to_string().parse().unwrap());
            assert_eq_and_same_hash(
                &x,
                &Arbi::from_str_radix(&x.to_string_radix(16), 16).unwrap(),
            );
            assert_eq_and_same_hash(&x, &-(-&x));

            // Decrease back to x, potentially from more digits
            assert_eq_and_same_hash(&x, &((&x + &y) - &y));
            assert_eq_and_same_hash(&x, &((&x << 200_u32) >> 200_u32));
            assert_eq_and_same_hash(&(&x - &y), &-(&y - &x));
            assert_eq_and_same_hash(&(&x * &y), &(&y * &x));
            if !y.is_zero() {
                assert_eq_and_same_hash(&x, &((&x * &y) / &y));
                let (q, r) = x.divrem(&y);
                assert_eq_and_same_hash(&x, &(q * &y + r));
            }
            assert_eq_and_same_hash(&(&x ^ &y ^ &y), &x);
        }
    }

    #[test]
    fn works_as_hash_set_and_hash_map_key() {
        let (mut rng, _) = get_seedable_rng();
        let mut set: HashSet<Arbi> = HashSet::new();
        let mut map: HashMap<Arbi, usize> = HashMap::new();
        let mut distinct: alloc::vec::Vec<Arbi> = alloc::vec::Vec::new();
        for _ in 0..500 {
            let mut x = random_arbi(rng.gen_range(0..=200));
            if rng.gen::<bool>() {
                x = -x;
            }
            if !distinct.contains(&x) {
                distinct.push(x.clone());
            }
            let equal = (&x + 1) - 1;
            let is_new = !set.contains(&equal);
            assert_eq!(set.insert(x.clone()), is_new);
            *map.entry(equal).or_insert(0) += 1;
        }
        assert_eq!(set.len(), distinct.len());
        assert_eq!(map.len(), distinct.len());
        assert_eq!(map.values().sum::<usize>(), 500);
        for x in &distinct {
            assert!(set.contains(x));
            assert!(map.contains_key(x));
            // x and -x are different keys, unless x is zero
            assert_eq!(
                set.contains(&-x),
                x.is_zero() || distinct.contains(&-x)
            );
        }
    }
}
