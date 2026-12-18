use crate::ops::shr::impls::{s_ishr, s_shr};
use crate::util::test::{get_seedable_rng, Rng};
use crate::{Arbi, Digit};
use alloc::vec::Vec;

#[test]
fn shr_matches_arbi() {
    let (mut rng, _) = get_seedable_rng();
    for n in (1..=17).chain([31, 32, 33, 64, 65, 97]) {
        for shift in 1..Digit::BITS {
            let a: Vec<Digit> = (0..n).map(|_| rng.gen()).collect();
            let mut a_arbi = Arbi::zero();
            a_arbi.vec.set_digits(a.clone().into());
            a_arbi.trim();
            let expected = a_arbi >> shift;
            let expected_out = a[0] << (Digit::BITS - shift);

            let mut r: Vec<Digit> = (0..n).map(|_| rng.gen()).collect();
            assert_eq!(s_shr(&mut r, &a, shift), expected_out);
            let mut r_arbi = Arbi::zero();
            r_arbi.vec.set_digits(r.clone().into());
            r_arbi.trim();
            assert_eq!(r_arbi, expected);

            let mut b = a.clone();
            assert_eq!(s_ishr(&mut b, shift), expected_out);
            assert_eq!(b, r);
        }
    }
}
