use crate::ops::shl::impls::{s_ishl, s_shl};
use crate::util::test::{get_seedable_rng, Rng};
use crate::{Arbi, Digit};
use alloc::vec::Vec;

#[test]
fn shl_matches_arbi() {
    let (mut rng, _) = get_seedable_rng();
    for n in (1..=17).chain([31, 32, 33, 64, 65, 97]) {
        for shift in 1..Digit::BITS {
            let a: Vec<Digit> = (0..n).map(|_| rng.gen()).collect();
            let mut a_arbi = Arbi::zero();
            a_arbi.vec.set_digits(a.clone().into());
            a_arbi.trim();
            let expected = a_arbi << shift;

            let mut r: Vec<Digit> = (0..n).map(|_| rng.gen()).collect();
            let out = s_shl(&mut r, &a, shift);
            r.push(out);
            let mut r_arbi = Arbi::zero();
            r_arbi.vec.set_digits(r.clone().into());
            r_arbi.trim();
            assert_eq!(r_arbi, expected);

            let mut b = a.clone();
            let out = s_ishl(&mut b, shift);
            b.push(out);
            assert_eq!(b, r);
        }
    }
}
