/*
Copyright 2025-2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

use super::impls::s_toomcook3_interpolate;
use super::{MUL_SQUARE_KARATSUBA_CUTOFF, MUL_SQUARE_TOOMCOOK3_CUTOFF};
use crate::comparisons::s_cmp;
use crate::ops::add::impls::{
    s_iadd, s_isub, s_isub_aligned_from_other, s_sub,
};
use crate::ops::shl::impls::s_add_shl;
use crate::uints::UnsignedUtilities;
use crate::{DDigit, Digit};

pub(crate) fn s_square(w: &mut [Digit], a: &[Digit], scratch: &mut [Digit]) {
    debug_assert!(w.len() >= 2 * a.len());
    if a.len() <= MUL_SQUARE_KARATSUBA_CUTOFF {
        s_square_quadratic(w, a);
    } else if a.len() <= MUL_SQUARE_TOOMCOOK3_CUTOFF {
        s_square_karatsuba(w, a, scratch);
    } else {
        s_square_toomcook3(w, a, scratch);
    }
}

/*
Karatsuba
--------------------------------------------------------------------------------
Brent and Zimmermann, Modern Computer Arithmetic, Section 1.3.6 (Squaring)

"The classical approach for fast squaring is to take a fast multiplication
algorithm, say Toom-Cook r-way, and to replace the 2r - 1 recursive products
by 2r - 1 recursive squarings. For example, starting from Algorithm ToomCook3,
we obtain five recursive squarings a0^2, (a0 + a1 + a2)^2, (a0 - a1 + a2)^2,
(a0 + 2a1 + 4a2)^2, and a2^2."

Adapted KaratsubaMultiply (Algorithm 1.3) with a = b:
    (1) k <- ceil(n / 2)
    (2) a0 := a mod B^k, a1 := a div B^k

    [three recursive squarings]
    (3) c0 <- a0^2
    (4) c1 <- a1^2
    (5) c2 <- |a0 - a1|^2

    (6) return c := c0 + (c0 + c1 - c2) B^k + c1 B^{2k}
*/
/// r[0:2*n] = a[0:n]^2, n >= 2
pub(crate) fn s_square_karatsuba(
    r: &mut [Digit],
    a: &[Digit],
    scratch: &mut [Digit],
) {
    use core::cmp::Ordering::{Equal, Greater, Less};

    debug_assert!(r.len() >= 2 * a.len());
    debug_assert!(a.len() >= 2);

    let n = a.len();
    /* (1) k <- ceil(n / 2) */
    let k = (n + 1) / 2;
    let nr = n - k;

    /* (2) a0 := a mod B^k, a1 := a div B^k */
    let a0 = &a[0..k];
    let a1 = &a[k..];

    // tmp will store |a0 - a1|, followed by c0 + c1 - c2
    let (tmp, scratch) = scratch.split_at_mut(2 * k + 2);
    let (c2, scratch) = scratch.split_at_mut(2 * k);

    /* (3) c0 <- a0^2, put c0 in r[0..2*k] */
    s_square(&mut r[0..2 * k], a0, scratch);

    /* (4) c1 <- a1^2, put c1 in r[2*k..2*n] */
    s_square(&mut r[2 * k..2 * n], a1, scratch);

    /* (5) c2 <- |a0 - a1|^2; initially store |a0 - a1| in tmp then square and
     * put result in c2
     */
    match s_cmp(a0, a1) {
        Greater => {
            s_sub(&mut tmp[0..k], a0, a1);
        }
        Less => {
            // a0 < a1 case, since num_digits(a1) = nr, nr sufficient
            s_sub(&mut tmp[0..nr], a1, &a0[..nr]);
            tmp[nr..k].fill(0);
        }
        Equal => {
            tmp[0..k].fill(0);
        }
    }
    s_square(c2, &tmp[0..k], scratch);

    // tmp <- c0 + c1 - c2
    tmp[..2 * k].copy_from_slice(&r[0..2 * k]);
    tmp[2 * k..].fill(0);
    s_iadd(tmp, &r[2 * k..2 * n]);
    s_isub(tmp, c2);

    /* (6) return c := c0 + (c0 + c1 - c2) B^k + c1 B^{2k} */
    s_iadd(
        &mut r[k..2 * n],
        &tmp[..core::cmp::min(2 * k + 2, 2 * n - k)],
    );
}

/*
Toom-Cook 3-Way Squaring
--------------------------------------------------------------------------------
See notes above s_square_karatsuba().

Adapted ToomCook3, s_mul_toomcook3_aligned, using Bodrato 2007 notation (U = V):

    Evaluation steps:

        (1) W0 = U0^2
        (2) W1 = (U2 + U0 + U1)^2
        (3) W2 = (U0 + 2U1 + 4U2)^2
        (4) W3 = ((U2 + U0) - U1)^2
        (5) W4 = U2^2

    Interpolation and recomposition steps are the same as before.
*/
/// r[0:2*n] = a[0:n]^2
pub(crate) fn s_square_toomcook3(
    r: &mut [Digit],
    a: &[Digit],
    scratch: &mut [Digit],
) {
    use core::cmp::Ordering;

    debug_assert!(r.len() >= 2 * a.len());
    debug_assert!(a.len() >= 32);

    let n = a.len();
    let k = (n + 2) / 3;
    let nr = n - 2 * k;

    let a0 = &a[0..k];
    let a1 = &a[k..2 * k];
    let a2 = &a[2 * k..];

    // Zero only what we use directly
    scratch[..8 * k + 18].fill(0);

    let (eval_buf, scratch) = scratch.split_at_mut(2 * (k + 3));
    let eval_a = &mut eval_buf[..k + 3];
    let (w1_buf, scratch) = scratch.split_at_mut(2 * (k + 2));
    let (w2_buf, scratch) = scratch.split_at_mut(2 * (k + 3));
    let (w3_buf, scratch) = scratch.split_at_mut(2 * (k + 1));

    /*
     *  Evaluation
     */
    /* (1) w0 = a0^2 */
    s_square(&mut r[..2 * k], a0, scratch);

    /* (2) w1 = (a0 + a1 + a2)^2 */
    eval_a[..k].copy_from_slice(a0);
    s_iadd(eval_a, a1);
    s_iadd(eval_a, a2);
    s_square(w1_buf, &eval_a[..k + 2], scratch);

    /* (3) w2 = (a0 + 2 a1 + 4 a2)^2 */
    eval_a[k..].fill(0);
    eval_a[..k].copy_from_slice(a0);
    s_add_shl(eval_a, a1, 1);
    s_add_shl(eval_a, a2, 2);
    s_square(w2_buf, eval_a, scratch);

    /* (4) w3 = ((a0 + a2) - a1)^2 */
    eval_a[k..].fill(0);
    // a0 + a2
    eval_a[..k].copy_from_slice(a0);
    s_iadd(eval_a, a2);
    // |(a0 + a2) - a1|
    let eval_a_len = eval_a.iter().rposition(|&x| x != 0).map_or(1, |i| i + 1);
    match s_cmp(&eval_a[..eval_a_len], a1) {
        Ordering::Less => {
            // |a1| > |a0 + a2|
            s_isub_aligned_from_other(&mut eval_a[..k], a1);
        }
        Ordering::Equal => {
            eval_a.fill(0);
        }
        Ordering::Greater => {
            s_isub(eval_a, a1);
        }
    }
    // |(a0 + a2) - a1|^2
    s_square(w3_buf, &eval_a[..k + 1], scratch);

    /* (5) w4 = a2^2 */
    s_square(&mut r[4 * k..4 * k + 2 * nr], a2, scratch);

    /* Interpolation and recomposition steps */
    s_toomcook3_interpolate(
        r, n, k, eval_buf, w1_buf, w2_buf, w3_buf, false, scratch,
    );
}

// Algorithm 14.16 from Handbook of Applied Cryptography (1996)
pub(crate) fn s_square_quadratic(w: &mut [Digit], a: &[Digit]) {
    debug_assert!(w.len() >= 2 * a.len());
    let t = a.len();
    w.fill(0);
    let mut c: DDigit;
    for i in 0..t {
        if Digit::BITS == 32 {
            type QDigit = u128;
            let uv: QDigit =
                w[2 * i] as QDigit + a[i] as QDigit * a[i] as QDigit;
            w[2 * i] = uv as Digit; // set w[2 * i] <- v
            c = (uv >> Digit::BITS) as DDigit; // set c <- u
            for j in (i + 1)..t {
                let uv: QDigit = 2 * a[j] as QDigit * a[i] as QDigit
                    + w[i + j] as QDigit
                    + c as QDigit;
                w[i + j] = uv as Digit; // set w[i + j] <- v
                c = (uv >> Digit::BITS) as DDigit; // set c <- u
            }
        } else if Digit::BITS == 64 {
            // This works for the 32-bit case as well.
            let uv: DDigit =
                w[2 * i] as DDigit + a[i] as DDigit * a[i] as DDigit;
            w[2 * i] = uv as Digit; // set w[2 * i] <- v
            c = uv >> Digit::BITS; // set c <- u
            for j in (i + 1)..t {
                // (hi, lo) represents a quadruple digit
                let mut lo: DDigit = a[j] as DDigit * a[i] as DDigit;
                // Multiply product by two
                let mut hi = lo >> (DDigit::BITS - 1);
                lo <<= 1;
                // Now add w[i + j] and c to (hi, lo)
                let mut lo_clone = lo;
                let overflow = DDigit::uadd_overflow(
                    &mut lo,
                    lo_clone,
                    w[i + j] as DDigit,
                );
                hi += DDigit::from(overflow);
                lo_clone = lo;
                let overflow = DDigit::uadd_overflow(&mut lo, lo_clone, c);
                hi += DDigit::from(overflow);
                // Collect
                w[i + j] = lo as Digit; // set w[i + j] <- v
                c = (hi << Digit::BITS) | (lo >> Digit::BITS); // set c <- u
            }
        } else {
            unreachable!("Digit::BITS must be 32 or 64.");
        }
        let mut k = i + t;
        while c > 0 {
            c += w[k] as DDigit;
            w[k] = c as Digit;
            c >>= Digit::BITS;
            k += 1;
        }
    }
}
