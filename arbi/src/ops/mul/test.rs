/* TODO: clean up, and move what we can to integration tests */

use crate::ops::mul::impls::s_mul_gradeschool;
use crate::ops::mul::square::s_square;
use crate::ops::mul::MUL_KARATSUBA_CUTOFF;
use crate::{Arbi, Digit};

impl Arbi {
    // Performs `result = |a| * |b|`.
    fn dmul_standard(result: &mut Self, a: &[Digit], b: &[Digit]) {
        let m = a.len();
        let n = b.len();
        if m == 0 || n == 0 {
            result.make_zero();
            return;
        }
        result.vec.resize(m + n, 0);
        if core::ptr::eq(a, b) {
            s_square(&mut result.vec, a, &mut []);
        } else {
            if m >= n {
                s_mul_gradeschool(&mut result.vec, a, b);
            } else {
                s_mul_gradeschool(&mut result.vec, b, a);
            }
        }
        result.trim();
    }

    // Performs `result = |a| * |b|`.
    fn mul_standard(result: &mut Self, a: &Self, b: &Self) {
        Arbi::dmul_standard(result, &a.vec, &b.vec);
    }

    fn dmul_(
        w: &mut Self,
        u: &[Digit],
        v: &[Digit],
        u_is_neg: bool,
        v_is_neg: bool,
    ) {
        if u.len() < MUL_KARATSUBA_CUTOFF || v.len() < MUL_KARATSUBA_CUTOFF {
            Self::dmul_standard(w, u, v);
        } else {
            Self::dmul_karatsuba(w, u, v);
        }
        w.set_negative(u_is_neg != v_is_neg);
    }

    fn dbisect(x: &[Digit], lower: &mut Self, upper: &mut Self, n: usize) {
        let bisect_point = core::cmp::min(n, x.len());
        lower.vec.set_digits(x[..bisect_point].to_vec().into());
        upper.vec.set_digits(x[bisect_point..].to_vec().into());
        lower.trim();
        upper.trim();
    }

    fn dmul_karatsuba(w: &mut Self, u: &[Digit], v: &[Digit]) {
        let n: usize = core::cmp::min(u.len(), v.len()) >> 1;
        let (mut u0, mut u1, mut v0, mut v1) =
            (Arbi::zero(), Arbi::zero(), Arbi::zero(), Arbi::zero());
        Self::dbisect(u, &mut u0, &mut u1, n);
        Self::dbisect(v, &mut v0, &mut v1, n);
        let (mut a, mut b, mut c) = (Arbi::zero(), Arbi::zero(), Arbi::zero());
        Self::dmul_(
            &mut a,
            &u1.vec,
            &v1.vec,
            u1.is_negative(),
            v1.is_negative(),
        ); // a = u1 * v1
        Self::dmul_(
            &mut b,
            &u0.vec,
            &v0.vec,
            u0.is_negative(),
            v0.is_negative(),
        ); // b = u0 * v0
        u1 += u0;
        v1 += v0;
        Self::dmul_(
            &mut c,
            &u1.vec,
            &v1.vec,
            u1.is_negative(),
            v1.is_negative(),
        );
        // c -= &a + &b; // c = (u1 + u0)(v1 + v0) - (u0v0 + u1v1)
        c.sub_sum_of_abs_gt(&a, &b);
        a <<= 2 * n * Digit::BITS as usize;
        c <<= n * Digit::BITS as usize;
        // *w = &a + &c + &b; // w = (Arbi::BASE ** 2n) * a + (Arbi::BASE ** n) * c + b
        w.add3_abs_assign(&a, &b, &c);
    }

    fn mul_karatsuba(w: &mut Self, u: &Self, v: &Self) {
        Self::dmul_karatsuba(w, &u.vec, &v.vec);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::{DDigit, SDDigit, SDigit};
    // use alloc::string::ToString;
    use crate::SQDigit;
    use rand::distributions::Distribution;
    use rand::distributions::Uniform;

    #[cfg(not(target_pointer_width = "64"))]
    #[test]
    fn test_mul_misc() {
        let a = Arbi::from(DDigit::MAX);
        let b = a.clone();

        assert_eq!(
            (&a * &b).to_string_base(10.try_into().unwrap()),
            "340282366920938463426481119284349108225"
        );

        let b = Arbi::from(SDDigit::MIN);

        assert_eq!(
            (&a * &b).to_string_base(10.try_into().unwrap()),
            "-170141183460469231722463931679029329920"
        );
    }

    #[test]
    fn test_mul() {
        let a = Arbi::from(10);
        let b = Arbi::from(-5);
        let zero = Arbi::new();

        assert_eq!(&a * &b, -50);
        assert_eq!(&b * &a, -50);
        assert_eq!(&a * &zero, 0);
        assert_eq!(&a * &a, 100);
        assert_eq!(&b * &b, 25);

        // Very small
        for i in i8::MIN..i8::MAX {
            for j in i8::MIN..i8::MAX {
                let mut a = Arbi::from(i);
                let b = Arbi::from(j);
                let expected = i as i32 * j as i32;

                assert_eq!(&a * &b, expected);

                a *= &b;
                assert_eq!(a, expected);
            }
        }

        let mut rng = rand::thread_rng();

        let die = Uniform::new_inclusive(Digit::MIN, Digit::MAX);
        for _ in 0..i16::MAX {
            let rval = die.sample(&mut rng);
            let arbi = Arbi::from(rval);

            let mask = Arbi::from(Digit::MAX);
            assert_eq!(&arbi * &mask, rval as DDigit * Digit::MAX as DDigit);

            let maskp2 = Arbi::from(Digit::MAX as DDigit + 2);
            assert_eq!(
                &arbi * &maskp2,
                rval as DDigit * (Digit::MAX as DDigit + 2)
            );
        }

        let die_s = Uniform::new_inclusive(SDigit::MIN, SDigit::MAX);
        for _ in 0..i16::MAX {
            let rval: SDigit = die_s.sample(&mut rng);
            let r = Arbi::from(rval);
            let mask = Arbi::from(Digit::MAX);
            assert_eq!(r * mask, rval as SDDigit * Digit::MAX as SDDigit);
        }

        // Large, multi-digit
        let distribution = Uniform::new_inclusive(SDDigit::MIN, SDDigit::MAX);
        for _ in 0..i16::MAX {
            let mut a_in: SQDigit =
                SQDigit::try_from(distribution.sample(&mut rng)).unwrap();
            let b_in: SQDigit =
                SQDigit::try_from(distribution.sample(&mut rng)).unwrap();

            let mut a = Arbi::from(a_in);
            let b = Arbi::from(b_in);

            assert_eq!(&a * &b, a_in * b_in);

            a *= &b;
            a_in *= b_in;
            assert_eq!(a, a_in);
        }

        // Small, single-digit
        let dist_small = Uniform::new_inclusive(SDigit::MIN, SDigit::MAX);
        for _ in 0..i16::MAX {
            let mut a_in: SDDigit = dist_small.sample(&mut rng) as SDDigit;
            let b_in: SDDigit = dist_small.sample(&mut rng) as SDDigit;

            let mut a = Arbi::from(a_in);
            let b = Arbi::from(b_in);

            assert_eq!(&a * &b, a_in * b_in);

            a *= &b;
            a_in *= b_in;
            assert_eq!(a, a_in);
        }
    }

    #[test]
    fn test_mult_assign() {
        let mut a = Arbi::from(10);
        let b = Arbi::from(-5);
        a *= &b;
        assert_eq!(a, -50);

        #[cfg(not(target_pointer_width = "64"))]
        {
            let mut a = Arbi::from(DDigit::MAX);
            a *= Arbi::from(SDDigit::MIN);
            assert_eq!(
                a.to_string(),
                "-170141183460469231722463931679029329920"
            );
        }
    }

    // Can't do a *= &a.
    #[test]
    fn test_mult_assign_self_multiplication() {
        let mut a = Arbi::from(7);
        a *= a.clone();
        assert_eq!(a, 49);

        #[cfg(not(target_pointer_width = "64"))]
        {
            let mut a = Arbi::from(DDigit::MAX);
            a *= a.clone();
            assert_eq!(
                a.to_string(),
                "340282366920938463426481119284349108225"
            );

            let mut a = Arbi::from(SDDigit::MIN);
            a *= a.clone();
            assert_eq!(a.to_string(), "85070591730234615865843651857942052864");
        }
    }
}

#[cfg(test)]
mod karatsuba {
    use super::*;
    use crate::util::test::{
        get_seedable_rng, get_uniform_die, random_arbi, Distribution,
    };

    #[test]
    fn test_karatsuba() {
        let (mut rng, _) = get_seedable_rng();
        let die =
            get_uniform_die(MUL_KARATSUBA_CUTOFF * 3, MUL_KARATSUBA_CUTOFF * 3);

        let num_iterations = 1000;

        for _ in 0..num_iterations {
            let (mut x_k, mut x_n) = (Arbi::zero(), Arbi::zero());
            let r_1 = random_arbi(Digit::BITS as usize * die.sample(&mut rng));
            let r_2 = random_arbi(Digit::BITS as usize * die.sample(&mut rng));

            Arbi::mul_karatsuba(&mut x_k, &r_1, &r_2);
            Arbi::mul_standard(&mut x_n, &r_1, &r_2);

            assert_eq!(x_k, x_n);
        }

        let bernoulli = get_uniform_die(0, 1);
        for _ in 0..num_iterations {
            let mut r_1 =
                random_arbi(Digit::BITS as usize * die.sample(&mut rng));
            let mut r_2 =
                random_arbi(Digit::BITS as usize * die.sample(&mut rng));

            if r_1.size() == 0 || r_2.size() == 0 {
                continue;
            }

            // Negate at random
            if bernoulli.sample(&mut rng) != 0 {
                r_1.negate_mut();
            }
            if bernoulli.sample(&mut rng) != 0 {
                r_2.negate_mut();
            }

            let is_result_negative = r_1.is_negative() != r_2.is_negative();

            let x_karatsuba = &r_1 * &r_2;
            let mut x_standard = Arbi::zero();
            Arbi::mul_standard(&mut x_standard, &r_1, &r_2);
            if is_result_negative {
                x_standard.negate_mut();
            }

            assert_eq!(x_karatsuba, x_standard, "Test failed with {r_1} * {r_2}, right is correct, left is wrong");
        }
    }
}

#[cfg(test)]
mod square {
    use super::*;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    use crate::{DDigit, QDigit, SDDigit, SDigit, SQDigit};

    #[test]
    fn test_square_zero() {
        assert_eq!(Arbi::zero() * Arbi::zero(), 0);
    }

    #[test]
    fn test_squares_of_digit_boundaries() {
        for x in [
            SQDigit::try_from(SDigit::MIN).unwrap(),
            SQDigit::try_from(SDigit::MAX).unwrap(),
            SQDigit::try_from(SDDigit::MIN).unwrap(),
            SQDigit::try_from(SDDigit::MAX).unwrap(),
            SQDigit::try_from(Digit::MAX).unwrap()
                - SQDigit::try_from(1).unwrap(),
            SQDigit::try_from(Digit::MAX).unwrap(),
            SQDigit::try_from(Digit::MAX).unwrap()
                + SQDigit::try_from(1).unwrap(),
        ] {
            let s = Arbi::from(x);
            assert_eq!(
                &s * &s,
                x * x,
                "Square failed with x = {}, arbi = {}",
                x,
                s,
            );
        }

        let s = Arbi::from(DDigit::MAX);
        assert_eq!(
            &s * &s,
            QDigit::from(DDigit::MAX) * QDigit::from(DDigit::MAX)
        );
    }

    #[test]
    fn test_squares_misc() {
        let c = &[
            ("174440041", "30429327904081681"),
            ("3657500101", "13377306988815010201"),
            ("88362852307", "7807993667828695222249"),
            ("414507281407", "171816286339421887899649"),
            ("2428095424619", "5895647391055721911295161"),
            ("4952019383323", "24522495972806705210522329"),
            ("12055296811267", "145330181207744298218145289"),
            ("17461204521323", "304893663335470777561670329"),
            ("28871271685163", "833550328718494773794336569"),
            ("53982894593057", "2914152908645102685632605249"),
            ("340282366920938463463374607431768211456",
             "115792089237316195423570985008687907853269984665640564039457584007913129639936"),
            ("340282366920938463463374607431768211457",
             "115792089237316195423570985008687907853950549399482440966384333222776666062849"),
            ("57896044618658097711785492504343953926634992332820282019728792003956564819968",
             "3351951982485649274893506249551461531869841455148098344430890360930441007518386744200468574541725856922507964546621512713438470702986642486608412251521024")
        ];

        for x in c {
            let p = Arbi::from_str_base(x.0, 10.try_into().unwrap()).unwrap();
            let expected =
                Arbi::from_str_base(x.1, 10.try_into().unwrap()).unwrap();
            assert_eq!(&p * &p, expected);
        }
    }

    #[test]
    fn test_square_smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die_sing = get_uniform_die(SDigit::MIN, SDigit::MAX);
        let die_doub = get_uniform_die(SDDigit::MIN, SDDigit::MAX);

        for i in i16::MIN..i16::MAX {
            let r_sing = die_sing.sample(&mut rng);
            let a_sing = Arbi::from(r_sing);
            assert_eq!(
                &a_sing * &a_sing,
                r_sing as SDDigit * r_sing as SDDigit
            );

            let r_doub = die_doub.sample(&mut rng);
            let a_doub = Arbi::from(r_doub);
            assert_eq!(
                &a_doub + &a_doub,
                SQDigit::try_from(r_doub).unwrap()
                    + SQDigit::try_from(r_doub).unwrap()
            );

            assert_eq!(
                Arbi::from(i) * Arbi::from(i),
                i as SDDigit * i as SDDigit
            );
        }
    }
}

#[cfg(test)]
mod test_mul_with_integral {
    use super::*;
    use crate::util::test::{get_seedable_rng, get_uniform_die, Distribution};
    #[cfg(not(target_pointer_width = "64"))]
    use crate::SQDigit;
    use crate::{SDDigit, SDigit};

    #[test]
    #[allow(clippy::erasing_op)]
    fn test_mul_zero() {
        let mut a = Arbi::zero();
        assert_eq!(&a * 0, 0);
        a = Arbi::from(123456789);
        assert_eq!(a * 0, 0);

        let mut a = Arbi::zero();
        assert_eq!(0 * &a, 0);
        a = Arbi::from(123456789);
        assert_eq!(0 * a, 0);
    }

    #[test]
    fn test_mul_with_digit_or_less() {
        let mut a = Arbi::from(-932011);
        let rhs = 1216627769_i64;
        assert_eq!(&a * rhs, -1133910463613459_i64);
        a = Arbi::from(-rhs);
        assert_eq!(a * rhs, -1480183128301917361i128);

        let mut a = Arbi::from(-932011);
        let rhs = -1216627769;
        assert_eq!(rhs * &a, 1133910463613459i64);
        a = Arbi::from(rhs);
        assert_eq!(rhs * a, 1480183128301917361i128);
    }

    #[test]
    fn test_mul_with_more_than_a_digit() {
        let a = Arbi::from(-123456789101112i64);
        let rhs = 1118814392749466777i64;
        let expected = -138125232528959610630283137756024i128;
        assert_eq!(&a * rhs, expected);
        assert_eq!(a * rhs, expected);

        let a = Arbi::from(-123456789101112i64);
        let rhs = 1118814392749466777i64;
        let expected = -138125232528959610630283137756024i128;
        assert_eq!(rhs * &a, expected);
        assert_eq!(rhs * a, expected);
    }

    #[test]
    fn smoke() {
        let (mut rng, _) = get_seedable_rng();
        let die_sdigit = get_uniform_die(SDigit::MIN, SDigit::MAX);
        #[cfg(not(target_pointer_width = "64"))]
        let die_sddigit = get_uniform_die(SDDigit::MIN, SDDigit::MAX);

        for _ in 0..i16::MAX {
            #[cfg(not(target_pointer_width = "64"))]
            {
                let lhs = die_sddigit.sample(&mut rng);
                let mut lhs_arbi = Arbi::from(lhs);
                let rhs = die_sddigit.sample(&mut rng);
                let expected = lhs as SQDigit * rhs as SQDigit;
                assert_eq!(&lhs_arbi * rhs, expected);
                let mut lhs_clone = lhs_arbi.clone();
                lhs_clone *= rhs;
                assert_eq!(lhs_clone, expected);
                let rhs = die_sdigit.sample(&mut rng);
                let expected = lhs as SQDigit * rhs as SQDigit;
                assert_eq!(lhs_arbi.clone() * rhs, expected);
                lhs_arbi *= rhs;
                assert_eq!(lhs_arbi, expected);
            }

            let lhs = die_sdigit.sample(&mut rng);
            let lhs_arbi = Arbi::from(lhs);
            let rhs = die_sdigit.sample(&mut rng);
            let expected = lhs as SDDigit * rhs as SDDigit;
            assert_eq!(&lhs_arbi * rhs, expected);
            let mut lhs_clone = lhs_arbi.clone();
            lhs_clone *= rhs;
            assert_eq!(lhs_clone, expected);
            #[cfg(not(target_pointer_width = "64"))]
            {
                let rhs = die_sddigit.sample(&mut rng);
                let expected = lhs as SQDigit * rhs as SQDigit;
                assert_eq!(lhs_arbi.clone() * rhs, expected);
                let mut lhs_arbi = lhs_arbi.clone();
                lhs_arbi *= rhs;
                assert_eq!(lhs_arbi, expected);
            }

            #[cfg(not(target_pointer_width = "64"))]
            {
                let lhs = die_sddigit.sample(&mut rng);
                let mut lhs_arbi = Arbi::from(lhs);
                let rhs = die_sddigit.sample(&mut rng);
                let expected = rhs as SQDigit * lhs as SQDigit;
                assert_eq!(rhs * &lhs_arbi, expected);
                let mut lhs_clone = lhs_arbi.clone();
                lhs_clone *= rhs;
                assert_eq!(lhs_clone, expected);
                let rhs = die_sdigit.sample(&mut rng);
                let expected = rhs as SQDigit * lhs as SQDigit;
                assert_eq!(rhs * lhs_arbi.clone(), expected);
                lhs_arbi *= rhs;
                assert_eq!(lhs_arbi, expected);
            }

            let lhs = die_sdigit.sample(&mut rng);
            let lhs_arbi = Arbi::from(lhs);
            let rhs = die_sdigit.sample(&mut rng);
            let expected = rhs as SDDigit * lhs as SDDigit;
            assert_eq!(rhs * &lhs_arbi, expected);
            let mut lhs_clone = lhs_arbi.clone();
            lhs_clone *= rhs;
            assert_eq!(lhs_clone, expected);
            #[cfg(not(target_pointer_width = "64"))]
            {
                let rhs = die_sddigit.sample(&mut rng);
                let expected = rhs as SQDigit * lhs as SQDigit;
                assert_eq!(rhs * lhs_arbi.clone(), expected);
                let mut lhs_arbi = lhs_arbi.clone();
                lhs_arbi *= rhs;
                assert_eq!(lhs_arbi, expected);
            }
        }
    }

    #[cfg(not(target_pointer_width = "64"))]
    #[test]
    fn smoke_3_to_4_digits() {
        let (mut rng, _) = get_seedable_rng();
        let die_sqdigit = get_uniform_die(SQDigit::MIN, SQDigit::MAX);

        for _ in 0..i16::MAX {
            let lhs = die_sqdigit.sample(&mut rng);
            let mut lhs_arbi = Arbi::from(lhs);
            let rhs = die_sqdigit.sample(&mut rng);
            let expected = match (lhs as SQDigit).checked_mul(rhs as SQDigit) {
                None => continue,
                Some(v) => v,
            };
            assert_eq!(&lhs_arbi * rhs, expected);
            let rhs = die_sqdigit.sample(&mut rng);
            let expected = match (lhs as SQDigit).checked_mul(rhs as SQDigit) {
                None => continue,
                Some(v) => v,
            };
            assert_eq!(lhs_arbi.clone() * rhs, expected);
            lhs_arbi *= rhs;
            assert_eq!(lhs_arbi, expected);

            let lhs = die_sqdigit.sample(&mut rng);
            let mut lhs_arbi = Arbi::from(lhs);
            let rhs = die_sqdigit.sample(&mut rng);
            let expected = match (rhs as SQDigit).checked_mul(lhs as SQDigit) {
                None => continue,
                Some(v) => v,
            };
            assert_eq!(rhs * &lhs_arbi, expected);
            let rhs = die_sqdigit.sample(&mut rng);
            let expected = match (rhs as SQDigit).checked_mul(lhs as SQDigit) {
                None => continue,
                Some(v) => v,
            };
            assert_eq!(rhs * lhs_arbi.clone(), expected);
            lhs_arbi *= rhs;
            assert_eq!(lhs_arbi, expected);
        }
    }
}

#[cfg(test)]
mod algorithms {
    use crate::ops::mul::impls::{
        s_mul_general, s_mul_gradeschool, s_mul_karatsuba_aligned,
        s_mul_toomcook3_aligned,
    };
    use crate::ops::mul::square::{
        s_square, s_square_karatsuba, s_square_quadratic, s_square_toomcook3,
    };
    use crate::ops::mul::{
        aligned_scratch_size, karatsuba_aligned_scratch_size, scratch_size,
        square_karatsuba_scratch_size, square_scratch_size,
        square_toomcook3_scratch_size, toomcook3_aligned_scratch_size,
        MUL_KARATSUBA_CUTOFF, MUL_SQUARE_KARATSUBA_CUTOFF,
        MUL_SQUARE_TOOMCOOK3_CUTOFF, MUL_TOOMCOOK3_CUTOFF,
    };
    use crate::util::test::{get_seedable_rng, Rng};
    use crate::{Arbi, Digit};
    use alloc::vec;
    use alloc::vec::Vec;

    /// Helps reach parts uniformly distributed random numbers might not reach
    const NUM_PATTERNS: usize = 8;

    fn pattern(rng: &mut impl Rng, n: usize, which: usize) -> Vec<Digit> {
        let mut x: Vec<Digit> = (0..n).map(|_| rng.gen()).collect();
        let which = if n < 3 { which % 3 } else { which };
        match which % NUM_PATTERNS {
            0 => {}
            1 => x.fill(Digit::MAX),
            2 => {
                x.fill(0);
                x[n - 1] = 1;
            }
            3 => {
                let k = (n + 1) / 2;
                x[k / 2..k].fill(0);
                x[k + (n - k) / 2..].fill(0);
            }
            4 => {
                let k = (n + 2) / 3;
                x[k / 2..k].fill(0);
                x[k + k / 2..2 * k].fill(0);
                x[2 * k + (n - 2 * k) / 2..].fill(0);
            }
            5 => {
                let k = (n + 2) / 3;
                x[..k].fill(0);
                x[2 * k..].fill(0);
            }
            6 => {
                let i = rng.gen_range(0..n);
                let j = rng.gen_range(i..n);
                x[i..j].fill(0);
            }
            _ => {
                let i = rng.gen_range(0..n);
                let j = rng.gen_range(i..n);
                x[i..j].fill(Digit::MAX);
            }
        }
        x
    }

    fn gradeschool(a: &[Digit], b: &[Digit]) -> Vec<Digit> {
        let mut r = vec![0; a.len() + b.len()];
        if a.len() >= b.len() {
            s_mul_gradeschool(&mut r, a, b);
        } else {
            s_mul_gradeschool(&mut r, b, a);
        }
        r
    }

    fn arbitrary_digits(rng: &mut impl Rng, n: usize) -> Vec<Digit> {
        (0..n).map(|_| rng.gen()).collect()
    }

    fn assert_karatsuba(rng: &mut impl Rng, a: &[Digit], b: &[Digit]) {
        let n = a.len();
        let mut r = arbitrary_digits(rng, 2 * n);
        let mut scratch =
            arbitrary_digits(rng, karatsuba_aligned_scratch_size(n));
        s_mul_karatsuba_aligned(&mut r, a, b, &mut scratch);
        assert_eq!(r, gradeschool(a, b), "karatsuba: n = {}", n);
    }

    fn assert_toomcook3(rng: &mut impl Rng, a: &[Digit], b: &[Digit]) {
        let n = a.len();
        let mut r = arbitrary_digits(rng, 2 * n);
        let mut scratch =
            arbitrary_digits(rng, toomcook3_aligned_scratch_size(n));
        s_mul_toomcook3_aligned(&mut r, a, b, &mut scratch);
        assert_eq!(r, gradeschool(a, b), "toomcook3: n = {}", n);
    }

    fn assert_general(rng: &mut impl Rng, a: &[Digit], b: &[Digit]) {
        let (m, n) = (a.len(), b.len());
        let expected = gradeschool(a, b);

        let mut r = arbitrary_digits(rng, m + n);
        let mut scratch = arbitrary_digits(rng, scratch_size(m, n));
        s_mul_general(&mut r, a, b, &mut scratch);
        assert_eq!(r, expected, "general: m = {}, n = {}", m, n);

        let mut r = arbitrary_digits(rng, m + n);
        let mut scratch = arbitrary_digits(rng, scratch_size(n, m));
        s_mul_general(&mut r, b, a, &mut scratch);
        assert_eq!(r, expected, "general: m = {}, n = {}", n, m);
    }

    fn assert_square(rng: &mut impl Rng, a: &[Digit]) {
        let n = a.len();
        let mut r = arbitrary_digits(rng, 2 * n);
        let mut scratch = arbitrary_digits(rng, square_scratch_size(n));
        s_square(&mut r, a, &mut scratch);
        assert_eq!(r, gradeschool(a, a), "square: n = {}", n);
    }

    fn assert_square_karatsuba(rng: &mut impl Rng, a: &[Digit]) {
        let n = a.len();
        let mut r = arbitrary_digits(rng, 2 * n);
        let mut scratch =
            arbitrary_digits(rng, square_karatsuba_scratch_size(n));
        s_square_karatsuba(&mut r, a, &mut scratch);
        assert_eq!(r, gradeschool(a, a), "square karatsuba: n = {}", n);
    }

    fn assert_square_toomcook3(rng: &mut impl Rng, a: &[Digit]) {
        let n = a.len();
        let mut r = arbitrary_digits(rng, 2 * n);
        let mut scratch =
            arbitrary_digits(rng, square_toomcook3_scratch_size(n));
        s_square_toomcook3(&mut r, a, &mut scratch);
        assert_eq!(r, gradeschool(a, a), "square toomcook3: n = {}", n);
    }

    #[test]
    fn scratch_sizes_are_nondecreasing() {
        for n in 1..(20 * MUL_TOOMCOOK3_CUTOFF) {
            assert!(
                aligned_scratch_size(n) <= aligned_scratch_size(n + 1),
                "n = {}",
                n
            );
        }
        for n in 1..(20 * MUL_SQUARE_TOOMCOOK3_CUTOFF) {
            assert!(
                square_scratch_size(n) <= square_scratch_size(n + 1),
                "n = {}",
                n
            );
        }
    }

    fn assert_square_routines(rng: &mut impl Rng, n: usize) {
        for p in 0..NUM_PATTERNS {
            let a = pattern(rng, n, p);
            let expected = gradeschool(&a, &a);
            let mut r = arbitrary_digits(rng, 2 * n);
            s_square_quadratic(&mut r, &a);
            assert_eq!(r, expected, "square quadratic: n = {}", n);
            if n >= 2 {
                assert_square_karatsuba(rng, &a);
            }
            if n >= 32 {
                assert_square_toomcook3(rng, &a);
            }
        }
    }

    #[test]
    fn square_routines_agree() {
        let (mut rng, _) = get_seedable_rng();
        for n in 1..=(2 * MUL_SQUARE_KARATSUBA_CUTOFF + 2) {
            assert_square_routines(&mut rng, n);
        }
    }

    #[test]
    fn square_karatsuba_recursion_levels() {
        let (mut rng, _) = get_seedable_rng();
        let c = MUL_SQUARE_KARATSUBA_CUTOFF;
        for level in 1..=4 {
            let n = c << level;
            for n in [n - 1, n, n + 1] {
                for p in 0..NUM_PATTERNS {
                    let a = pattern(&mut rng, n, p);
                    assert_square_karatsuba(&mut rng, &a);
                }
            }
        }
    }

    #[test]
    fn square_toomcook3_recursion_levels() {
        let (mut rng, _) = get_seedable_rng();
        let c = MUL_SQUARE_TOOMCOOK3_CUTOFF;
        for level in 1..=2 {
            let n = c * 3usize.pow(level);
            for n in [n - 1, n, n + 1, n + 2] {
                for p in 0..NUM_PATTERNS {
                    let a = pattern(&mut rng, n, p);
                    assert_square_toomcook3(&mut rng, &a);
                }
            }
        }
    }

    #[test]
    fn muldigit_unrolled_loops() {
        use crate::ops::mul::impls::{
            s_add_muldigit_aligned, s_mul_digit, s_sub_muldigit_aligned,
        };
        use crate::DDigit;

        let (mut rng, _) = get_seedable_rng();
        for n in 1..=35 {
            for p in 0..NUM_PATTERNS {
                let a = pattern(&mut rng, n, p);
                let q = rng.gen_range(0..NUM_PATTERNS);
                let r0 = pattern(&mut rng, n, q);
                for b in [0, 1, Digit::MAX, rng.gen()] {
                    // r = a * b
                    let mut expected = vec![0; n];
                    let mut k: Digit = 0;
                    for i in 0..n {
                        let t =
                            (a[i] as DDigit) * (b as DDigit) + (k as DDigit);
                        expected[i] = t as Digit;
                        k = (t >> Digit::BITS) as Digit;
                    }
                    let mut r = arbitrary_digits(&mut rng, n);
                    assert_eq!(s_mul_digit(&mut r, &a, b), k, "n = {}", n);
                    assert_eq!(r, expected, "n = {}", n);

                    // r += a * b
                    let mut expected = r0.clone();
                    let mut k: Digit = 0;
                    for i in 0..n {
                        let t = (r0[i] as DDigit)
                            + (a[i] as DDigit) * (b as DDigit)
                            + (k as DDigit);
                        expected[i] = t as Digit;
                        k = (t >> Digit::BITS) as Digit;
                    }
                    let mut r = r0.clone();
                    assert_eq!(
                        s_add_muldigit_aligned(&mut r, &a, b),
                        k,
                        "n = {}",
                        n
                    );
                    assert_eq!(r, expected, "n = {}", n);

                    // r -= a * b
                    let mut expected = r0.clone();
                    let mut k: Digit = 0;
                    for i in 0..n {
                        let t =
                            (a[i] as DDigit) * (b as DDigit) + (k as DDigit);
                        let lo = t as Digit;
                        expected[i] = r0[i].wrapping_sub(lo);
                        k = ((t >> Digit::BITS) as Digit)
                            + Digit::from(r0[i] < lo);
                    }
                    let mut r = r0.clone();
                    assert_eq!(
                        s_sub_muldigit_aligned(&mut r, &a, b),
                        k,
                        "n = {}",
                        n
                    );
                    assert_eq!(r, expected, "n = {}", n);
                }
            }
        }
    }

    #[test]
    fn karatsuba_every_small_size() {
        let (mut rng, _) = get_seedable_rng();
        for n in 3..=(3 * MUL_KARATSUBA_CUTOFF + 4) {
            for p in 0..(NUM_PATTERNS * NUM_PATTERNS) {
                let a = pattern(&mut rng, n, p / NUM_PATTERNS);
                let b = pattern(&mut rng, n, p);
                assert_karatsuba(&mut rng, &a, &b);
            }
            let a = pattern(&mut rng, n, 0);
            assert_karatsuba(&mut rng, &a, &a);
        }
    }

    #[test]
    fn karatsuba_many_levels() {
        let (mut rng, _) = get_seedable_rng();
        for n in [
            MUL_TOOMCOOK3_CUTOFF - 1,
            MUL_TOOMCOOK3_CUTOFF,
            16 * MUL_KARATSUBA_CUTOFF - 1,
            16 * MUL_KARATSUBA_CUTOFF,
            16 * MUL_KARATSUBA_CUTOFF + 1,
            33 * MUL_KARATSUBA_CUTOFF + 7,
        ] {
            for p in 0..NUM_PATTERNS {
                let a = pattern(&mut rng, n, p);
                let b = pattern(&mut rng, n, p + 3);
                assert_karatsuba(&mut rng, &a, &b);
            }
        }
    }

    #[test]
    fn toomcook3_smallest_sizes() {
        let (mut rng, _) = get_seedable_rng();
        for n in 32..=80 {
            for p in 0..(NUM_PATTERNS * NUM_PATTERNS) {
                let a = pattern(&mut rng, n, p / NUM_PATTERNS);
                let b = pattern(&mut rng, n, p);
                assert_toomcook3(&mut rng, &a, &b);
            }
        }
    }

    #[test]
    fn toomcook3_around_cutoff_and_recursive() {
        let (mut rng, _) = get_seedable_rng();
        let c = MUL_TOOMCOOK3_CUTOFF;
        for n in [c - 1, c, c + 1, c + 2, c + 3, 3 * c - 10, 3 * c - 9]
            .into_iter()
            .chain(3 * c - 8..=3 * c + 3)
            .chain([9 * c + 1])
        {
            for p in 0..(2 * NUM_PATTERNS) {
                let a = pattern(&mut rng, n, p / 2);
                let b = pattern(&mut rng, n, p + 1);
                assert_toomcook3(&mut rng, &a, &b);
            }
        }
    }

    #[test]
    fn general_equal_sizes_around_cutoffs() {
        let (mut rng, _) = get_seedable_rng();
        for c in [MUL_KARATSUBA_CUTOFF, MUL_TOOMCOOK3_CUTOFF] {
            for n in (c - 1)..=(c + 2) {
                for p in 0..NUM_PATTERNS {
                    let a = pattern(&mut rng, n, p);
                    let b = pattern(&mut rng, n, p + 1);
                    assert_general(&mut rng, &a, &b);
                }
            }
        }
    }

    #[test]
    fn general_unequal_sizes() {
        let (mut rng, _) = get_seedable_rng();
        let (kc, tc) = (MUL_KARATSUBA_CUTOFF, MUL_TOOMCOOK3_CUTOFF);
        for n in [1, 2, kc - 1, kc, kc + 1, kc + 2, 2 * kc + 1, tc, tc + 1] {
            let ms = [
                n + 1,
                n + 2,
                n + kc,
                n + kc + 1,
                2 * n - 1,
                2 * n,
                2 * n + 1,
                3 * n + n / 2,
                5 * n,
                7 * n + kc + 1,
                23 * n + 5,
            ];
            for m in ms {
                if m <= n {
                    continue;
                }
                for p in 0..NUM_PATTERNS {
                    let a = pattern(&mut rng, m, p);
                    let b = pattern(&mut rng, n, p + 1);
                    assert_general(&mut rng, &a, &b);
                }
            }
        }
    }

    #[test]
    fn general_unequal_sizes_smoke() {
        let (mut rng, _) = get_seedable_rng();
        for _ in 0..300 {
            let m = rng.gen_range(1..(3 * MUL_TOOMCOOK3_CUTOFF));
            let n = rng.gen_range(1..=m);
            let a = pattern(&mut rng, m, 0);
            let b = pattern(&mut rng, n, 0);
            assert_general(&mut rng, &a, &b);
        }
    }

    #[test]
    fn square_around_cutoffs() {
        let (mut rng, _) = get_seedable_rng();
        for c in [MUL_SQUARE_KARATSUBA_CUTOFF, MUL_SQUARE_TOOMCOOK3_CUTOFF] {
            for n in [c - 1, c, c + 1, c + 2, 2 * c + 1, 3 * c, 4 * c + 3] {
                for p in 0..NUM_PATTERNS {
                    let a = pattern(&mut rng, n, p);
                    assert_square(&mut rng, &a);
                }
            }
        }
    }

    #[test]
    fn through_public_api() {
        let (mut rng, _) = get_seedable_rng();
        let tc = MUL_TOOMCOOK3_CUTOFF;
        for (m, n) in [(tc + 1, tc + 1), (3 * tc, tc + 7), (2 * tc + 1, 40)] {
            for p in 0..NUM_PATTERNS {
                let mut a = Arbi::zero();
                let mut b = Arbi::zero();
                a.vec.set_digits(pattern(&mut rng, m, p).into());
                b.vec.set_digits(pattern(&mut rng, n, p + 1).into());
                a.trim();
                b.trim();
                if a.is_zero() || b.is_zero() {
                    continue;
                }
                b.negate_mut();

                let mut expected = Arbi::zero();
                expected.vec.set_digits(gradeschool(&a.vec, &b.vec).into());
                expected.trim();
                expected.negate_mut();
                assert_eq!(&a * &b, expected);
                assert_eq!(&b * &a, expected);
                let mut c = a.clone();
                c *= &b;
                assert_eq!(c, expected);

                let mut expected = Arbi::zero();
                expected.vec.set_digits(gradeschool(&a.vec, &a.vec).into());
                expected.trim();
                assert_eq!(&a * &a, expected);
                assert_eq!(a.clone() * a.clone(), expected);
            }
        }
    }
}

#[cfg(test)]
mod fft {
    use crate::ops::mul::fft::{
        bitrev, fft_mul_mod_scratch_size, fft_ndash, fft_parameters,
        fft_product_parameters, fft_scratch_size, fft_square_mod_scratch_size,
        fft_square_scratch_size, s_backward_fft, s_canonical_mod,
        s_fft_mul_mod, s_fft_square_mod, s_forward_fft, s_iadd_mod, s_imul_mod,
        s_isquare_mod, s_mul_fft, s_mul_fft_given, s_negate_mod, s_set_shl_mod,
        s_shl_mod, s_shl_sqrt2_mod, s_square_fft, s_sub_mod,
    };
    use crate::ops::mul::impls::{
        s_mul_aligned, s_mul_general, s_mul_toomcook3_aligned,
    };
    use crate::ops::mul::square::s_square;
    use crate::ops::mul::{
        aligned_scratch_size, scratch_size, square_scratch_size,
        toomcook3_aligned_scratch_size, MUL_FFT_CUTOFF, MUL_SQUARE_FFT_CUTOFF,
    };
    use crate::util::test::{get_seedable_rng, Rng};
    use crate::{Arbi, Digit};
    use alloc::vec;
    use alloc::vec::Vec;

    const NUM_PATTERNS: usize = 6;

    fn pattern(rng: &mut impl Rng, n: usize, which: usize) -> Vec<Digit> {
        let mut x: Vec<Digit> = (0..n).map(|_| rng.gen()).collect();
        match which % NUM_PATTERNS {
            0 => {}
            1 => x.fill(Digit::MAX),
            2 => x.fill(0),
            3 => {
                x.fill(0);
                x[0] = 1;
            }
            4 => {
                for (i, d) in x.iter_mut().enumerate() {
                    *d = if (i / 3) % 2 == 0 { 0 } else { Digit::MAX };
                }
            }
            _ => {
                x.fill(0);
                x[n - 1] = Digit::MAX;
            }
        }
        x
    }

    fn to_arbi(v: &[Digit]) -> Arbi {
        let mut a = Arbi::zero();
        a.vec.set_digits(v.to_vec().into());
        a.trim();
        a
    }

    /// 2^n + 1, n = nd * Digit::BITS
    fn modulus(nd: usize) -> Arbi {
        let mut v = vec![0; nd + 1];
        v[0] = 1;
        v[nd] = 1;
        to_arbi(&v)
    }

    /* Arithmetic modulo 2^n' + 1, n' = ndash * Digit::BITS */

    /// x as residue in ndash + 1 digits
    fn residue(x: &Arbi, ndash: usize) -> Vec<Digit> {
        assert!(!x.is_negative() && *x <= (Arbi::one() << (ndash * BITS)));
        let mut v = x.vec.clone();
        v.resize(ndash + 1, 0);
        v.to_vec()
    }

    /// 0, 1, 2, 2^n' - 1, 2^n', and random residues
    fn residues(rng: &mut impl Rng, ndash: usize) -> Vec<Vec<Digit>> {
        let mut top = vec![0; ndash + 1];
        top[ndash] = 1;
        let mut below = vec![Digit::MAX; ndash + 1];
        below[ndash] = 0;
        let mut out = vec![vec![0; ndash + 1], top, below];
        for small in [1, 2] {
            let mut v = vec![0; ndash + 1];
            v[0] = small;
            out.push(v);
        }
        for which in [0, 0, 4, 5] {
            let mut v = pattern(rng, ndash, which);
            v.push(0);
            out.push(v);
        }
        out
    }

    const BITS: usize = Digit::BITS as usize;

    #[test]
    fn canonical_mod() {
        let (mut rng, _) = get_seedable_rng();
        for ndash in 1..=4 {
            for c in [0, 1, 2, 3, Digit::MAX - 1, Digit::MAX] {
                for which in 0..NUM_PATTERNS + 3 {
                    let mut a = pattern(&mut rng, ndash, which);
                    if which >= NUM_PATTERNS {
                        // L = c - 1, c, c + 1 (in the least significant digit)
                        a.fill(0);
                        a[0] = c
                            .wrapping_add((which - NUM_PATTERNS) as Digit)
                            .wrapping_sub(1);
                    }
                    a.push(c);
                    let expected = to_arbi(&a) % modulus(ndash);
                    s_canonical_mod(&mut a);
                    assert_eq!(a, residue(&expected, ndash));
                }
            }
        }
    }

    #[test]
    fn add_sub_negate_mod() {
        let (mut rng, _) = get_seedable_rng();
        for ndash in 1..=4 {
            let m = modulus(ndash);
            let rs = residues(&mut rng, ndash);
            for x in &rs {
                let ax = to_arbi(x);

                let mut r = x.clone();
                s_negate_mod(&mut r);
                let expected = (&m - &ax) % &m;
                assert_eq!(r, residue(&expected, ndash));

                for y in &rs {
                    let ay = to_arbi(y);

                    let mut r = x.clone();
                    s_iadd_mod(&mut r, y);
                    let expected = (&ax + &ay) % &m;
                    assert_eq!(r, residue(&expected, ndash));

                    let mut r: Vec<Digit> =
                        (0..ndash + 1).map(|_| rng.gen()).collect();
                    s_sub_mod(&mut r, x, y);
                    let expected = (&m + &ax - &ay) % &m;
                    assert_eq!(r, residue(&expected, ndash));
                }
            }
        }
    }

    #[test]
    fn shl_mod() {
        let (mut rng, _) = get_seedable_rng();
        for ndash in 1..=3 {
            let m = modulus(ndash);
            for x in residues(&mut rng, ndash) {
                let ax = to_arbi(&x);
                for exp in 0..2 * ndash * BITS {
                    let mut r: Vec<Digit> =
                        (0..ndash + 1).map(|_| rng.gen()).collect();
                    let mut tmp: Vec<Digit> =
                        (0..ndash).map(|_| rng.gen()).collect();
                    s_shl_mod(&mut r, &x, exp, &mut tmp);
                    let expected = (&ax << exp) % &m;
                    assert_eq!(r, residue(&expected, ndash), "exp = {exp}");
                }
            }
        }
    }

    #[test]
    fn set_shl_mod() {
        let (mut rng, _) = get_seedable_rng();
        for ndash in 1..=3 {
            let m = modulus(ndash);
            for alen in 0..=ndash {
                for which in [0, 1, 3, 5] {
                    if alen == 0 && which != 0 {
                        continue;
                    }
                    let a = pattern(&mut rng, alen, which);
                    let aa = to_arbi(&a);
                    for exp in 0..ndash * BITS {
                        let mut r: Vec<Digit> =
                            (0..ndash + 1).map(|_| rng.gen()).collect();
                        let mut tmp: Vec<Digit> =
                            (0..ndash + 1).map(|_| rng.gen()).collect();
                        s_set_shl_mod(&mut r, &a, exp, &mut tmp);
                        let expected = (&aa << exp) % &m;
                        assert_eq!(
                            r,
                            residue(&expected, ndash),
                            "alen = {alen}, exp = {exp}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn mul_square_mod() {
        let (mut rng, _) = get_seedable_rng();
        for ndash in 1..=4 {
            let m = modulus(ndash);
            let len = ndash + 1;
            let rs = residues(&mut rng, ndash);
            let mut product2 = vec![0; 2 * len];
            for x in &rs {
                let ax = to_arbi(x);

                let mut r = x.clone();
                let mut scratch = vec![0; square_scratch_size(len)];
                s_isquare_mod(&mut r, &mut product2, &mut scratch);
                let expected = (&ax * &ax) % &m;
                assert_eq!(r, residue(&expected, ndash));

                for y in &rs {
                    let mut r = x.clone();
                    let mut scratch = vec![0; aligned_scratch_size(len)];
                    s_imul_mod(&mut r, y, &mut product2, &mut scratch);
                    let expected = (&ax * to_arbi(y)) % &m;
                    assert_eq!(r, residue(&expected, ndash));
                }
            }
        }
    }

    /* The transforms */

    #[test]
    fn bitrev_example() {
        let got: Vec<usize> = (0..8).map(|j| bitrev(j, 8)).collect();
        assert_eq!(got, [0, 4, 2, 6, 1, 5, 3, 7]);
        assert_eq!(bitrev(0, 1), 0);
        assert_eq!((bitrev(0, 2), bitrev(1, 2)), (0, 1));
    }

    #[test]
    fn forward_and_backward_fft() {
        let (mut rng, _) = get_seedable_rng();
        for k in 1..=5u32 {
            for m in [1usize, 2] {
                let kk = 1usize << k;
                let ndash = fft_ndash(k, m);
                let len = ndash + 1;
                let log_omega = 2 * ndash * BITS / kk;
                let modulus = modulus(ndash);

                let rs = residues(&mut rng, ndash);
                let input: Vec<&Vec<Digit>> = (0..kk)
                    .map(|j| &rs[(j * 5 + k as usize) % rs.len()])
                    .collect();
                let mut a: Vec<Digit> =
                    input.iter().flat_map(|v| v.iter().copied()).collect();
                let mut tmp: Vec<Digit> =
                    (0..2 * ndash + 1).map(|_| rng.gen()).collect();

                s_forward_fft(&mut a, len, 0, 1, kk, log_omega, &mut tmp);
                for i in 0..kk {
                    let mut expected = Arbi::zero();
                    for (j, aj) in input.iter().enumerate() {
                        let exp = log_omega * ((i * j) % kk);
                        expected += (to_arbi(aj) << exp) % &modulus;
                    }
                    expected %= &modulus;
                    let at = bitrev(i, kk) * len;
                    assert_eq!(
                        a[at..at + len],
                        residue(&expected, ndash)[..],
                        "k = {k}, i = {i}"
                    );
                }

                s_backward_fft(&mut a, len, 0, 1, kk, log_omega, &mut tmp);
                for (i, ai) in input.iter().enumerate() {
                    let expected = (to_arbi(ai) << k) % &modulus;
                    assert_eq!(
                        a[i * len..(i + 1) * len],
                        residue(&expected, ndash)[..],
                        "k = {k}, i = {i}"
                    );
                }
            }
        }
    }

    fn assert_fft_mul_mod(a: &[Digit], b: &[Digit], k: u32, m: usize) {
        let nd = m << k;
        let mut c = vec![0; nd + 1];
        let mut scratch = vec![0; fft_mul_mod_scratch_size(k, m)];
        s_fft_mul_mod(&mut c, a, b, k, m, &mut scratch);
        let expected = (to_arbi(a) * to_arbi(b)) % modulus(nd);
        assert_eq!(to_arbi(&c), expected, "k = {k}, m = {m}");
        // Squaring
        let mut scratch = vec![0; fft_square_mod_scratch_size(k, m)];
        s_fft_square_mod(&mut c, a, k, m, &mut scratch);
        let expected = (to_arbi(a) * to_arbi(a)) % modulus(nd);
        assert_eq!(to_arbi(&c), expected, "square, k = {k}, m = {m}");
    }

    #[test]
    fn fft_ndash_satisfies_step_3() {
        for k in 1..=12u32 {
            for m in 1..=40usize {
                let ndash = fft_ndash(k, m) * Digit::BITS as usize;
                assert!(ndash >= 2 * m * Digit::BITS as usize + k as usize);
                assert_eq!(2 * ndash % (1usize << k), 0);
            }
        }
    }

    #[test]
    fn fft_mul_mod_definition() {
        let (mut rng, _) = get_seedable_rng();
        for k in 1..=8u32 {
            for m in [1usize, 2, 3, 5, 8] {
                let nd = m << k;
                let mut top = vec![0; nd + 1];
                top[nd] = 1;
                let below = vec![Digit::MAX; nd];
                let one = vec![1];
                for x in [&top, &below, &one] {
                    for y in [&top, &below, &one] {
                        assert_fft_mul_mod(x, y, k, m);
                    }
                }
                for which_a in 0..NUM_PATTERNS {
                    for which_b in 0..NUM_PATTERNS {
                        let a = pattern(&mut rng, nd, which_a);
                        let b = pattern(&mut rng, nd, which_b);
                        assert_fft_mul_mod(&a, &b, k, m);
                        assert_fft_mul_mod(&a, &top, k, m);
                    }
                }
                // Smaller
                let a = pattern(&mut rng, nd / 2 + 1, 0);
                let b = pattern(&mut rng, 1, 0);
                assert_fft_mul_mod(&a, &b, k, m);
            }
        }
    }

    #[test]
    fn shl_sqrt2_mod_definition() {
        let (mut rng, _) = get_seedable_rng();
        for ndash in [1usize, 2, 3, 6] {
            let n_bits = ndash * BITS;
            let modulus = modulus(ndash);
            let sqrt2 = (Arbi::one() << (3 * n_bits / 4))
                - (Arbi::one() << (n_bits / 4));
            assert_eq!((&sqrt2 * &sqrt2) % &modulus, 2);

            let mut r = vec![0; ndash + 1];
            let mut p: Vec<Digit> = (0..ndash + 1).map(|_| rng.gen()).collect();
            let mut tmp: Vec<Digit> = (0..ndash).map(|_| rng.gen()).collect();
            for a in residues(&mut rng, ndash) {
                for exp in 0..2 * n_bits {
                    s_shl_sqrt2_mod(&mut r, &a, exp, &mut p, &mut tmp);
                    let expected =
                        ((to_arbi(&a) << exp) % &modulus * &sqrt2) % &modulus;
                    assert_eq!(
                        r,
                        residue(&expected, ndash),
                        "ndash = {ndash}, exp = {exp}"
                    );
                }
            }
        }
    }

    #[test]
    fn fft_product_parameters_hold_the_product() {
        for len in (2..3000).chain([4391, 9001, 71993, 300011, 1700000]) {
            let (k, m, d) = fft_product_parameters(len);
            let n = m << k;
            if d == 0 {
                assert!(n >= len, "len = {len}");
            } else {
                assert_eq!(n + d, len, "len = {len}");
                assert!(d <= n && d <= len / 8, "len = {len}");
            }
        }
    }

    #[test]
    fn mul_fft_from_residues() {
        let (mut rng, _) = get_seedable_rng();
        for (k, m, d) in
            [(3u32, 5usize, 1usize), (3, 5, 9), (4, 7, 40), (5, 3, 96)]
        {
            let n = m << k;
            let len = n + d;
            for a_len in [len / 2, len - d, d] {
                let b_len = len - a_len;
                for which_a in 0..NUM_PATTERNS {
                    for which_b in 0..NUM_PATTERNS {
                        let a = pattern(&mut rng, a_len, which_a);
                        let b = pattern(&mut rng, b_len, which_b);
                        let expected = to_arbi(&a) * to_arbi(&b);

                        let mut r: Vec<Digit> =
                            (0..len).map(|_| rng.gen()).collect();
                        let scratch_size = n
                            + 1
                            + core::cmp::max(
                                fft_mul_mod_scratch_size(k, m),
                                2 * d + aligned_scratch_size(d),
                            );
                        let mut scratch: Vec<Digit> =
                            (0..scratch_size).map(|_| rng.gen()).collect();
                        s_mul_fft_given(&mut r, &a, &b, k, m, d, &mut scratch);
                        assert_eq!(
                            to_arbi(&r),
                            expected,
                            "k = {k}, m = {m}, d = {d}, a_len = {a_len}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn mul_fft_from_residues_product_is_power_of_beta() {
        for (k, m) in [(3u32, 5usize), (4, 7)] {
            let n = m << k;
            let d = 2;
            let mut a = vec![0; n / 2 + 1];
            a[n / 2] = 1;
            let b = a.clone();
            let mut r = vec![Digit::MAX; n + d];
            let mut scratch = vec![
                0;
                n + 1
                    + core::cmp::max(
                        fft_mul_mod_scratch_size(k, m),
                        2 * d + aligned_scratch_size(d),
                    )
            ];
            s_mul_fft_given(&mut r, &a, &b, k, m, d, &mut scratch);
            assert_eq!(to_arbi(&r), to_arbi(&a) * to_arbi(&b));
        }
    }

    fn assert_mul_fft(rng: &mut impl Rng, a: &[Digit], b: &[Digit]) {
        let n = a.len() + b.len();
        let mut expected = vec![0; n];
        let mut scratch = vec![0; scratch_size(a.len(), b.len())];
        s_mul_general(&mut expected, a, b, &mut scratch);

        let mut r: Vec<Digit> = (0..n).map(|_| rng.gen()).collect();
        let mut scratch: Vec<Digit> =
            (0..fft_scratch_size(n)).map(|_| rng.gen()).collect();
        s_mul_fft(&mut r, a, b, &mut scratch);
        assert_eq!(r, expected, "{} x {}", a.len(), b.len());

        if core::ptr::eq(a, b) {
            let mut r: Vec<Digit> = (0..n).map(|_| rng.gen()).collect();
            let mut scratch: Vec<Digit> =
                (0..fft_square_scratch_size(n)).map(|_| rng.gen()).collect();
            s_square_fft(&mut r, a, &mut scratch);
            assert_eq!(r, expected, "{} squared", a.len());
        }
    }

    #[test]
    fn mul_fft_small_sizes() {
        let (mut rng, _) = get_seedable_rng();
        for la in 1..=40 {
            for lb in 1..=la {
                let a = pattern(&mut rng, la, 0);
                let b = pattern(&mut rng, lb, 0);
                assert_mul_fft(&mut rng, &a, &b);
                assert_mul_fft(&mut rng, &a, &a);
            }
        }
    }

    #[test]
    fn mul_fft_patterns() {
        let (mut rng, _) = get_seedable_rng();
        for (la, lb) in [
            (64, 64),
            (100, 37),
            (255, 255),
            (256, 256),
            (257, 256),
            (500, 3),
            (777, 600),
            (1024, 1024),
        ] {
            for which_a in 0..NUM_PATTERNS {
                for which_b in 0..NUM_PATTERNS {
                    let a = pattern(&mut rng, la, which_a);
                    let b = pattern(&mut rng, lb, which_b);
                    assert_mul_fft(&mut rng, &a, &b);
                }
                let a = pattern(&mut rng, la, which_a);
                assert_mul_fft(&mut rng, &a, &a);
            }
        }
    }

    #[test]
    fn mul_fft_large() {
        let (mut rng, _) = get_seedable_rng();
        for n in [MUL_FFT_CUTOFF + 1, 3001, 4096, 6007] {
            let a = pattern(&mut rng, n, 0);
            let b = pattern(&mut rng, n, 0);
            let expected = mul_without_fft(&a, &b);
            let mut r = vec![0; 2 * n];
            let mut scratch = vec![0; fft_scratch_size(2 * n)];
            s_mul_fft(&mut r, &a, &b, &mut scratch);
            assert_eq!(to_arbi(&r), expected, "n = {n}");
        }
    }

    /// c_j = -1 at step (12), A B = 2^n = -1 mod (2^n + 1)
    /// A, B each a single nonzero block
    #[test]
    fn fft_mul_mod_negative_coefficient() {
        for k in 1..=6u32 {
            for m in [1usize, 2, 3] {
                let nd = m << k;
                let mut a = vec![0; nd];
                a[nd - m] = 1;
                let mut b = vec![0; m + 1];
                b[m] = 1;
                assert_fft_mul_mod(&a, &b, k, m);
                assert_fft_mul_mod(&b, &a, k, m);
            }
        }
    }

    #[test]
    fn fft_square_mod_scratch_for_step_8() {
        let (mut rng, _) = get_seedable_rng();
        for (k, m) in [(1u32, 40usize), (2, 150), (1, 300)] {
            let len = fft_ndash(k, m) + 1;
            assert!(square_scratch_size(len) > aligned_scratch_size(len));
            let nd = m << k;
            for which in [0, 1] {
                let a = pattern(&mut rng, nd, which);
                let b = pattern(&mut rng, nd, 0);
                assert_fft_mul_mod(&a, &b, k, m);
            }
        }
    }

    #[test]
    fn mul_and_square_dispatch_to_fft() {
        let (mut rng, _) = get_seedable_rng();
        let above = core::cmp::max(MUL_FFT_CUTOFF, MUL_SQUARE_FFT_CUTOFF) + 1;
        for n in [above, above + above / 3] {
            let a = pattern(&mut rng, n, 0);
            let b = pattern(&mut rng, n, 0);
            let expected = mul_without_fft(&a, &b);
            let expected_square = mul_without_fft(&a, &a);

            let mut r: Vec<Digit> = (0..2 * n).map(|_| rng.gen()).collect();
            let mut scratch: Vec<Digit> =
                (0..aligned_scratch_size(n)).map(|_| rng.gen()).collect();
            s_mul_aligned(&mut r, &a, &b, &mut scratch);
            assert_eq!(to_arbi(&r), expected, "n = {n}");

            let mut scratch: Vec<Digit> =
                (0..square_scratch_size(n)).map(|_| rng.gen()).collect();
            s_square(&mut r, &a, &mut scratch);
            assert_eq!(to_arbi(&r), expected_square, "n = {n}");

            assert_eq!(to_arbi(&a) * to_arbi(&b), expected, "n = {n}");
            let aa = to_arbi(&a);
            assert_eq!(&aa * &aa, expected_square, "n = {n}");
        }
    }

    #[test]
    fn mul_unbalanced_dispatches_to_fft() {
        use crate::ops::mul::MUL_FFT_UNBALANCED_RATIO;

        let (mut rng, _) = get_seedable_rng();
        let n = MUL_FFT_CUTOFF + 1;
        let p = MUL_FFT_UNBALANCED_RATIO * n;
        for m in [
            n + 1,
            n + n / 7,
            2 * n,
            p - 1,
            p,
            p + 1,
            p + n / 3,
            p + n,
            p + n + 3,
            2 * p,
        ] {
            let a = pattern(&mut rng, m, 0);
            let b = pattern(&mut rng, n, 0);
            let expected = mul_without_fft(&a, &b);

            for (x, y) in [(&a, &b), (&b, &a)] {
                let mut r: Vec<Digit> = (0..m + n).map(|_| rng.gen()).collect();
                let mut scratch: Vec<Digit> =
                    (0..scratch_size(x.len(), y.len()))
                        .map(|_| rng.gen())
                        .collect();
                s_mul_general(&mut r, x, y, &mut scratch);
                assert_eq!(to_arbi(&r), expected, "m = {m}");
            }
            assert_eq!(to_arbi(&a) * to_arbi(&b), expected, "m = {m}");
        }
    }

    #[test]
    fn mul_unbalanced_last_piece_longer_operand_is_cut_again() {
        use crate::ops::mul::MUL_FFT_UNBALANCED_RATIO;

        // The last piece has `last` > MUL_FFT_CUTOFF digits
        // Short argument has n > MUL_FFT_UNBALANCED_RATIO * last digits
        // Product of last piece calculated in pieces of
        // MUL_FFT_UNBALANCED_RATIO * last digits.
        let (mut rng, _) = get_seedable_rng();
        let last = MUL_FFT_CUTOFF + 1;
        let n = MUL_FFT_UNBALANCED_RATIO * last + last / 2;
        let m = MUL_FFT_UNBALANCED_RATIO * n + last;
        let a = pattern(&mut rng, m, 0);
        let b = pattern(&mut rng, n, 0);
        let expected = mul_without_fft(&a, &b);

        let mut r: Vec<Digit> = (0..m + n).map(|_| rng.gen()).collect();
        let mut scratch: Vec<Digit> =
            (0..scratch_size(m, n)).map(|_| rng.gen()).collect();
        s_mul_general(&mut r, &a, &b, &mut scratch);
        assert!(to_arbi(&r) == expected);
    }

    fn mul_without_fft(a: &[Digit], b: &[Digit]) -> Arbi {
        const PIECE: usize = MUL_FFT_CUTOFF / 2;
        const _: () =
            assert!(PIECE <= MUL_FFT_CUTOFF && PIECE <= MUL_SQUARE_FFT_CUTOFF);
        let mut sum = Arbi::zero();
        for (i, ai) in a.chunks(PIECE).enumerate() {
            for (j, bj) in b.chunks(PIECE).enumerate() {
                let mut piece = vec![0; ai.len() + bj.len()];
                let mut scratch = vec![0; scratch_size(ai.len(), bj.len())];
                s_mul_general(&mut piece, ai, bj, &mut scratch);
                // piece * 2^{(i + j) * PIECE * Digit::BITS}
                let mut shifted = vec![0; (i + j) * PIECE];
                shifted.extend_from_slice(&piece);
                sum += to_arbi(&shifted);
            }
        }
        sum
    }

    #[test]
    fn fft_mul_mod_step_8_by_algorithm_2_4() {
        use crate::ops::mul::fft::{fft_step_8_parameters, FFT_STEP_8_CUTOFF};

        let (mut rng, _) = get_seedable_rng();
        let k = 8u32;
        let m = 127;
        let ndash = fft_ndash(k, m);
        assert!(ndash >= FFT_STEP_8_CUTOFF && ndash % 16 == 0);
        let (k8, m8) = fft_step_8_parameters(ndash).unwrap();
        assert_eq!(m8 << k8, ndash);

        let nd = m << k;
        let mut top = vec![0; nd + 1];
        top[nd] = 1;
        let a = pattern(&mut rng, nd, 0);
        let b = pattern(&mut rng, nd, 1);
        for (x, y) in [(&a, &b), (&a, &a), (&b, &top), (&top, &top)] {
            let mut prod = mul_without_fft(x, y).vec;
            prod.resize(2 * nd + 2, 0);
            let mut expected = to_arbi(&prod[..nd])
                - to_arbi(&prod[nd..2 * nd])
                + to_arbi(&prod[2 * nd..]);
            if expected.is_negative() {
                expected += modulus(nd);
            }

            let mut c: Vec<Digit> = (0..nd + 1).map(|_| rng.gen()).collect();
            let mut scratch: Vec<Digit> = (0..fft_mul_mod_scratch_size(k, m))
                .map(|_| rng.gen())
                .collect();
            s_fft_mul_mod(&mut c, x, y, k, m, &mut scratch);
            assert!(to_arbi(&c) == expected);
            if core::ptr::eq(x, y) {
                let mut scratch: Vec<Digit> =
                    (0..fft_square_mod_scratch_size(k, m))
                        .map(|_| rng.gen())
                        .collect();
                s_fft_square_mod(&mut c, x, k, m, &mut scratch);
                assert!(to_arbi(&c) == expected);
            }
        }
    }

    #[test]
    fn fft_mul_mod_recursive_step_8() {
        let (mut rng, _) = get_seedable_rng();
        for (k, m) in [(1u32, 900usize), (2, 900), (3, 900)] {
            let len = fft_ndash(k, m) + 1;
            assert!(
                len > core::cmp::max(MUL_FFT_CUTOFF, MUL_SQUARE_FFT_CUTOFF)
            );
            assert!(fft_parameters(2 * len).0 > 1);

            let nd = m << k;
            let mut top = vec![0; nd + 1];
            top[nd] = 1;
            for which in [0, 1] {
                let a = pattern(&mut rng, nd, which);
                let b = pattern(&mut rng, nd, 0);
                for (x, y) in [(&a, &b), (&a, &a), (&a, &top), (&top, &top)] {
                    let mut prod = mul_without_fft(x, y).vec;
                    prod.resize(2 * nd + 2, 0);
                    let mut expected = to_arbi(&prod[..nd])
                        - to_arbi(&prod[nd..2 * nd])
                        + to_arbi(&prod[2 * nd..]);
                    if expected.is_negative() {
                        expected += modulus(nd);
                    }

                    let mut c: Vec<Digit> =
                        (0..nd + 1).map(|_| rng.gen()).collect();
                    let mut scratch: Vec<Digit> = (0
                        ..fft_mul_mod_scratch_size(k, m))
                        .map(|_| rng.gen())
                        .collect();
                    s_fft_mul_mod(&mut c, x, y, k, m, &mut scratch);
                    assert_eq!(to_arbi(&c), expected, "k = {k}, m = {m}");
                    if core::ptr::eq(x, y) {
                        let mut scratch: Vec<Digit> = (0
                            ..fft_square_mod_scratch_size(k, m))
                            .map(|_| rng.gen())
                            .collect();
                        s_fft_square_mod(&mut c, x, k, m, &mut scratch);
                        assert_eq!(to_arbi(&c), expected, "k = {k}, m = {m}");
                    }
                }
            }
        }
    }

    #[test]
    fn fft_parameters_hold_the_product() {
        for n in 2..5000 {
            let (k, m) = fft_parameters(n);
            assert!(k >= 1 && (m << k) >= n);
        }
    }

    #[test]
    fn fft_scratch_size_recursion_terminates() {
        let sizes = (2..9000).chain(
            (13..=24).flat_map(|e| [(1 << e) - 1, 1 << e, (1 << e) + 12345]),
        );
        for n in sizes {
            assert!(fft_scratch_size(n) > n);
            assert!(fft_square_scratch_size(n) > n);
            assert!(fft_square_scratch_size(n) <= fft_scratch_size(n));
        }
    }

    /// ```text
    /// cargo test --release -p arbi --features "std,rand" --lib -- \
    ///     --ignored --nocapture tune_fft
    /// ```
    #[test]
    #[ignore]
    fn tune_fft() {
        extern crate std;
        use crate::util::test::min_secs;
        use std::{print, println};

        let (mut rng, _) = get_seedable_rng();
        let ks: Vec<u32> = (4..=14).collect();
        print!("{:>8}{:>10}", "n", "toom3");
        for k in &ks {
            print!("{:>7}", k);
        }
        println!("  default");
        let mut n = 600;
        while n <= 300_000 {
            let a = pattern(&mut rng, n, 0);
            let b = pattern(&mut rng, n, 0);
            let reps = core::cmp::max(1, 50_000 / n);
            let mut r = vec![0; 2 * n];
            let mut scratch = vec![0; toomcook3_aligned_scratch_size(n)];
            let toom3 = min_secs(
                5,
                || s_mul_toomcook3_aligned(&mut r, &a, &b, &mut scratch),
                reps,
            );
            print!("{:>8}{:>9.2}ms", n, toom3 * 1e3 / reps as f64);
            for &k in &ks {
                let m = (2 * n + (1 << k) - 1) >> k;
                if m < 1 || (1usize << k) > 2 * n {
                    print!("{:>7}", "-");
                    continue;
                }
                let mut c = vec![0; (m << k) + 1];
                let mut scratch = vec![0; fft_mul_mod_scratch_size(k, m)];
                let t = min_secs(
                    5,
                    || s_fft_mul_mod(&mut c, &a, &b, k, m, &mut scratch),
                    reps,
                );
                print!("{:>7.2}", t / toom3);
            }
            println!("  {}", fft_parameters(2 * n).0);
            n = n * 3 / 2;
        }
    }
}
