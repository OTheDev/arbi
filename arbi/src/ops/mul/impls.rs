use super::square::s_square;
use crate::comparisons::s_cmp;
use crate::digits::{DigitBuf, Digits};
use crate::ops::add::impls::s_as_ddigit;
use crate::ops::add::impls::{
    s_iadd, s_iadd_digit, s_isub, s_isub_aligned_from_other, s_isub_digit,
    s_sub,
};
use crate::ops::div::impls::s_idivrem_digit;
use crate::ops::mul::fft::s_mul_fft;
use crate::ops::mul::{scratch_size, square_scratch_size};
use crate::ops::mul::{
    MUL_FFT_CUTOFF, MUL_FFT_UNBALANCED_RATIO, MUL_KARATSUBA_CUTOFF,
    MUL_TOOMCOOK3_CUTOFF,
};
use crate::ops::shl::impls::s_add_shl;
use crate::ops::shr::impls::s_ishr;
use crate::util::ArbiLikeView;
use crate::Arbi;
use crate::{DDigit, Digit};
use alloc::vec;
use core::cmp::Ordering;
use core::cmp::Ordering::{Equal, Greater, Less};

/* Low-Level Multiplication Routines */

/// r[0:n] += a[0:n] * b
#[inline]
pub(crate) fn s_add_muldigit_aligned(
    r: &mut [Digit],
    a: &[Digit],
    b: Digit,
) -> Digit {
    debug_assert_eq!(r.len(), a.len());

    /* Original base implementation */
    // let mut k: Digit = 0;
    // for (rd, &ad) in r.iter_mut().zip(a) {
    //     let t =
    //         (*rd as DDigit) + (ad as DDigit) * (b as DDigit) + (k as DDigit);
    //     k = (t >> Digit::BITS) as Digit; // floor(t / 2^{Digit::BITS})
    //     *rd = t as Digit; // t mod 2^{Digit::BITS}
    // }
    // k

    let b = b as DDigit;
    let mut k: Digit = 0;
    // Loop unrolled (8 digits per iteration)
    let mut r_chunks = r.chunks_exact_mut(8);
    let mut a_chunks = a.chunks_exact(8);
    for (rd, ad) in (&mut r_chunks).zip(&mut a_chunks) {
        let t = (rd[0] as DDigit) + (ad[0] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[0] = t as Digit;
        let t = (rd[1] as DDigit) + (ad[1] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[1] = t as Digit;
        let t = (rd[2] as DDigit) + (ad[2] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[2] = t as Digit;
        let t = (rd[3] as DDigit) + (ad[3] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[3] = t as Digit;
        let t = (rd[4] as DDigit) + (ad[4] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[4] = t as Digit;
        let t = (rd[5] as DDigit) + (ad[5] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[5] = t as Digit;
        let t = (rd[6] as DDigit) + (ad[6] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[6] = t as Digit;
        let t = (rd[7] as DDigit) + (ad[7] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[7] = t as Digit;
    }
    // Remaining n mod 8 digits
    for (rd, &ad) in r_chunks
        .into_remainder()
        .iter_mut()
        .zip(a_chunks.remainder())
    {
        let t = (*rd as DDigit) + (ad as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit; // floor(t / 2^{Digit::BITS})
        *rd = t as Digit; // t mod 2^{Digit::BITS}
    }
    k
}

/// r[0:m] += a[0:n] * b, assuming m >= n
#[inline]
pub(crate) fn s_add_muldigit(r: &mut [Digit], a: &[Digit], b: Digit) -> Digit {
    debug_assert!(r.len() >= a.len());
    let k = s_add_muldigit_aligned(&mut r[0..a.len()], a, b);
    if a.len() < r.len() {
        s_iadd_digit(&mut r[a.len()..], k) as Digit
    } else {
        k
    }
}

/// r[0:n] = r[0:n] * a + k
// TODO: replace imul1add1() usage with this.
#[inline]
#[allow(dead_code)]
pub(crate) fn s_imul_digit_add_digit(
    r: &mut [Digit],
    a: Digit,
    mut k: Digit,
) -> Digit {
    for d in r {
        let t = (*d as DDigit) * (a as DDigit) + (k as DDigit);
        k = (t >> Digit::BITS) as Digit; // floor(t / 2^{Digit::BITS})
        *d = t as Digit; // t mod 2^{Digit::BITS}
    }
    k
}

/// r[0:n] = a[0:n] * b
#[inline]
pub(crate) fn s_mul_digit(r: &mut [Digit], a: &[Digit], b: Digit) -> Digit {
    debug_assert_eq!(r.len(), a.len());

    /* Original base implementation */
    // let mut k: Digit = 0;
    // for (rd, &ad) in r.iter_mut().zip(a) {
    //     let t = (ad as DDigit) * (b as DDigit) + (k as DDigit);
    //     k = (t >> Digit::BITS) as Digit;
    //     *rd = t as Digit;
    // }
    // k

    let b = b as DDigit;
    let mut k: Digit = 0;
    // Loop unrolled (8 digits per iteration)
    let mut r_chunks = r.chunks_exact_mut(8);
    let mut a_chunks = a.chunks_exact(8);
    for (rd, ad) in (&mut r_chunks).zip(&mut a_chunks) {
        let t = (ad[0] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[0] = t as Digit;
        let t = (ad[1] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[1] = t as Digit;
        let t = (ad[2] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[2] = t as Digit;
        let t = (ad[3] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[3] = t as Digit;
        let t = (ad[4] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[4] = t as Digit;
        let t = (ad[5] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[5] = t as Digit;
        let t = (ad[6] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[6] = t as Digit;
        let t = (ad[7] as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        rd[7] = t as Digit;
    }
    // Remaining n mod 8 digits
    for (rd, &ad) in r_chunks
        .into_remainder()
        .iter_mut()
        .zip(a_chunks.remainder())
    {
        let t = (ad as DDigit) * b + (k as DDigit);
        k = (t >> Digit::BITS) as Digit;
        *rd = t as Digit;
    }
    k
}

/// r[0:n] -= a[0:n] * b
#[inline]
pub(crate) fn s_sub_muldigit_aligned(
    r: &mut [Digit],
    a: &[Digit],
    b: Digit,
) -> Digit {
    debug_assert_eq!(r.len(), a.len());

    /* Original base implementation */
    // let mut k: Digit = 0;
    // for (rd, &ad) in r.iter_mut().zip(a) {
    //     let tmp = (ad as DDigit) * (b as DDigit) + (k as DDigit);
    //     let hi = (tmp >> Digit::BITS) as Digit;
    //     let lo = tmp as Digit;
    //     let or = *rd;
    //     *rd = rd.wrapping_sub(lo);
    //     k = hi + (or < lo) as Digit;
    // }
    // k

    let b = b as DDigit;
    let mut k: Digit = 0;
    // Loop unrolled (8 digits per iteration)
    let mut r_chunks = r.chunks_exact_mut(8);
    let mut a_chunks = a.chunks_exact(8);
    for (rd, ad) in (&mut r_chunks).zip(&mut a_chunks) {
        let tmp = (ad[0] as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = rd[0];
        rd[0] = or.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
        let tmp = (ad[1] as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = rd[1];
        rd[1] = or.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
        let tmp = (ad[2] as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = rd[2];
        rd[2] = or.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
        let tmp = (ad[3] as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = rd[3];
        rd[3] = or.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
        let tmp = (ad[4] as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = rd[4];
        rd[4] = or.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
        let tmp = (ad[5] as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = rd[5];
        rd[5] = or.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
        let tmp = (ad[6] as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = rd[6];
        rd[6] = or.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
        let tmp = (ad[7] as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = rd[7];
        rd[7] = or.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
    }
    // Remaining n mod 8 digits
    for (rd, &ad) in r_chunks
        .into_remainder()
        .iter_mut()
        .zip(a_chunks.remainder())
    {
        let tmp = (ad as DDigit) * b + (k as DDigit);
        let hi = (tmp >> Digit::BITS) as Digit;
        let lo = tmp as Digit;
        let or = *rd;
        *rd = rd.wrapping_sub(lo);
        k = hi + (or < lo) as Digit;
    }
    k
}

/// r[0:m] -= a[0:n] * b, assuming m >= n
#[inline]
pub(crate) fn s_sub_muldigit(r: &mut [Digit], a: &[Digit], b: Digit) -> Digit {
    debug_assert!(r.len() >= a.len());
    let borrow = s_sub_muldigit_aligned(&mut r[0..a.len()], a, b);
    if a.len() < r.len() {
        s_isub_digit(&mut r[a.len()..], borrow) as Digit
    } else {
        borrow
    }
}

/* Grade School */

/// r[0:m+n] = a[0:m] * b[0:n], assuming m >= n >= 1
// Knuth Algorithm M essentially, but avoiding the zeroing step r[..m].fill(0).
pub(crate) fn s_mul_gradeschool(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
) -> Digit {
    debug_assert!(a.len() >= b.len());
    debug_assert!(!b.is_empty());
    debug_assert!(r.len() >= a.len() + b.len());
    r[a.len()] = s_mul_digit(&mut r[..a.len()], a, b[0]);
    for (j, &bd) in b.iter().enumerate().skip(1) {
        r[j + a.len()] = s_add_muldigit(&mut r[j..j + a.len()], a, bd);
    }
    r[a.len() + b.len() - 1]
}

/*
Karatsuba Multiplication O(n^1.585)
--------------------------------------------------------------------------------
Based on Brent and Zimmermann Algorithm 1.3 (KaratsubaMultiply)

    Input:
        a = a[0] + a[1]B^1 + a[2]B^2 + ... + a[n-1]B^(n-1)
        b = b[0] + b[1]B^1 + b[2]B^2 + ... + b[n-1]B^(n-1)

    Output:
        c = AB := c[0] + c[1]B^1 + ... + c[2n-1]B^(2n-1)

    Algorithm:
        k <- ceil(n/2)
        (a0, b0) := (a, b) mod B^k, (a1, b1) := (a, b) div B^k
        sa <- sign(a0 - a1), sb <- sign(b0 - b1)

        c0 <- a0 * b0
        c1 <- a1 * b1
        c2 <- |a0 - a1| * |b0 - b1|

        return c := c0 + (c0 + c1 - sa * sb * c2) * B^k + c1 * B^(2k).

Expressed in a Toom-Cook-type framework:

    (1) split a, b into a0, a1 and b0, b1

        a = a0 + a1 * t     (a0 has k "digits", a1 has (n-k) "digits")
        b = b0 + b1 * t

        k = ceil(n/2), t = B^k

    (2) Evaluation

        v0    = a0 * b0
        vinf  = a1 * b1
        vneg1 = |a0 - a1| * |b0 - b1|

        [sa := sign(a0 - a1), sb := sign(b0 - b1)]

    (3) Interpolation

        vmid = v0 + vinf - (sa * sb * vneg1)

        [note that sa * sb * vneg1 is effectively (a0 - a1) * (b0 - b1)]

    (4) Recomposition

        c = v0 + vmid * t + vinf * t^2
*/
/// r[0:2*n] = a[0:n] * b[0:n], assuming equal lengths
// TODO: This is already quite efficient, but it can be optimized.
pub(crate) fn s_mul_karatsuba_aligned(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
    scratch: &mut [Digit],
) {
    debug_assert_eq!(a.len(), b.len());
    debug_assert!(r.len() >= 2 * a.len());
    debug_assert!(a.len() >= 2);

    /* (1) Split a, b into two parts: a0, a1 and b0, b1 */
    let n = a.len();
    let k = (n + 1) / 2; // ceil(n/2)
    let nr = n - k;

    let a0 = &a[0..k];
    let a1 = &a[k..];
    let b0 = &b[0..k];
    let b1 = &b[k..];

    /* (2) Evaluation
     * Result buffer is initially used to store |a0-a1| in r[0..k] and |b0-b1|
     * in r[k..2*k] for the vneg1 computation. After vneg1 is computed, v0 and
     * vinf are directly stored in r[0..2*k] and r[2*k..2*k+2*nr], respectively.
     */
    let mut sa = false;
    let mut sb = false;
    match s_cmp(a0, a1) {
        Greater => {
            s_sub(&mut r[0..k], a0, a1);
        }
        Less => {
            // nr digits enough for a0 since a0 < a1 and num_digits(a1) = nr
            s_sub(&mut r[0..nr], a1, &a0[..nr]);
            r[nr..k].fill(0);
            sa = true;
        }
        Equal => {
            r[0..k].fill(0);
        }
    }
    match s_cmp(b0, b1) {
        Greater => {
            s_sub(&mut r[k..2 * k], b0, b1);
        }
        Less => {
            // nr digits enough for b0 since b0 < b1 and num_digits(b1) = nr
            s_sub(&mut r[k..k + nr], b1, &b0[..nr]);
            r[k + nr..2 * k].fill(0);
            sb = true;
        }
        Equal => {
            r[k..2 * k].fill(0);
        }
    }

    // Zero only what we use directly
    scratch[..2 * k + 2].fill(0);
    let (vneg1_buf, recursive_scratch) = scratch.split_at_mut(2 * k + 2);

    // vneg1 = |a0 - a1| * |b0 - b1|
    s_mul_aligned(
        &mut vneg1_buf[..2 * k],
        &r[0..k],
        &r[k..2 * k],
        recursive_scratch,
    );
    // v0 = a0 * b0
    s_mul_aligned(&mut r[0..2 * k], a0, b0, recursive_scratch);
    // vinf  = a1 * b1
    s_mul_aligned(&mut r[2 * k..2 * k + 2 * nr], a1, b1, recursive_scratch);

    /* (3) Interpolation: vmid = v0 + vinf - (sa * sb * vneg1) */
    let vmid_buf = vneg1_buf;
    if sa ^ sb {
        s_iadd(vmid_buf, &r[0..2 * k]);
        s_iadd(vmid_buf, &r[2 * k..2 * k + 2 * nr]);
    } else {
        recursive_scratch[..2 * k].copy_from_slice(&vmid_buf[..2 * k]);
        vmid_buf[..2 * k].copy_from_slice(&r[0..2 * k]);
        s_iadd(vmid_buf, &r[2 * k..2 * k + 2 * nr]);
        s_isub(vmid_buf, &recursive_scratch[..2 * k]);
    }

    /* (4) Recomposition (v0, vinf already in r[0..2*k] and r[2*k..2*k+2*nr]) */
    s_iadd(
        &mut r[k..2 * n],
        &vmid_buf[..core::cmp::min(2 * k + 2, 2 * n - k)],
    );
}

/*
Toom-Cook 3-Way Multiplication O(n^1.465)
--------------------------------------------------------------------------------
Based on "Towards Optimal Toom-Cook Multiplication..." (Bodrato 2007, Appendix).

    U = U2*x^2 + U1*x + U0
    V = V2*x^2 + V1*x + V0

    Evaluation
    ----------------------------------------------------------------------------
        W0 = U2 + U0 ; W4 = V2 + V0
        W2 = W0 - U1 ; W1 = W4 - V1
        W0 = W0 + U1 ; W4 = W4 + V1
        W3 = W2 * W1 ; W1 = W0 * W4
        W0 =(W0 + U2)<<1-U0; W4 =(W4 + V2)<<1-V0
        W2 = W0 * W4
        W0 = U0 * V0 ; W4 = U2 * V2

            same as

        (1) W0 = U0 * V0
        (2) W1 = (U2 + U0 + U1) * (V2 + V0 + V1)
        (3) W2 = (U0 + 2U1 + 4U2) * (V0 + 2V1 + 4V2)
        (4) W3 = ((U2 + U0) - U1) * ((V2 + V0) - V1)
        (5) W4 = U2 * V2

    Interpolation
    ----------------------------------------------------------------------------
        W2 = (W2 - W3)/3
        W3 = (W1 - W3)>>1
        W1 = W1 - W0
        W2 = (W2 - W1)>>1 - W4<<1
        W1 = W1 - W3 - W4
        W3 = W3 - W2

    Recomposition
    ----------------------------------------------------------------------------
        W = W4*x^4+ W2*x^3+ W1*x^2+ W3*x + W0
        W == U*V
*/
/// r[0:2*n] = a[0:n] * b[0:n], assuming equal lengths
pub(crate) fn s_mul_toomcook3_aligned(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
    scratch: &mut [Digit],
) {
    debug_assert_eq!(a.len(), b.len());
    debug_assert!(r.len() >= 2 * a.len());
    debug_assert!(a.len() >= 32);

    let n = a.len();
    let k = (n + 2) / 3;
    let nr = n - 2 * k;

    let a0 = &a[0..k];
    let a1 = &a[k..2 * k];
    let a2 = &a[2 * k..];
    let b0 = &b[0..k];
    let b1 = &b[k..2 * k];
    let b2 = &b[2 * k..];

    // Zero only what we use directly
    scratch[..8 * k + 18].fill(0);

    let (eval_buf, scratch) = scratch.split_at_mut(2 * (k + 3));
    let (eval_a, eval_b) = eval_buf.split_at_mut(k + 3);

    /*
     * Originally, we took 2*k and 2*nr digits from scratch for w0 and w4.
     * However, upon observing that results were not assembled into r until the
     * end, we can reduce scratch space by 2*n by using r[..2*k] and
     * r[4*k..4*k+2*nr] directly.
     */
    let (w1_buf, scratch) = scratch.split_at_mut(2 * (k + 2));
    let (w2_buf, scratch) = scratch.split_at_mut(2 * (k + 3));
    let (w3_buf, scratch) = scratch.split_at_mut(2 * (k + 1));

    /*
     *  Evaluation
     */
    /* (1) w0 = a0 * b0 */
    s_mul_aligned(&mut r[..2 * k], a0, b0, scratch);

    /* (2) w1 = (a0 + a1 + a2) * (b0 + b1 + b2) */

    // a0 + a1 + a2
    eval_a[..k].copy_from_slice(a0);
    s_iadd(eval_a, a1);
    s_iadd(eval_a, a2);

    // b0 + b1 + b2
    eval_b[..k].copy_from_slice(b0);
    s_iadd(eval_b, b1);
    s_iadd(eval_b, b2);

    s_mul_aligned(w1_buf, &eval_a[..k + 2], &eval_b[..k + 2], scratch);

    /* (3) w2 = (a0 + 2 * a1 + 4 * a2) * (b0 + 2 * b1 + 4 * b2) */
    eval_a[k..].fill(0);
    eval_b[k..].fill(0);

    // a0 + 2 * a1 + 4 * a2
    eval_a[..k].copy_from_slice(a0);
    s_add_shl(eval_a, a1, 1); // Add 2 * a1
    s_add_shl(eval_a, a2, 2); // Add 4 * a2

    // b0 + 2 * b1 + 4 * b2
    eval_b[..k].copy_from_slice(b0);
    s_add_shl(eval_b, b1, 1); // Add 2 * b1
    s_add_shl(eval_b, b2, 2); // Add 4 * b2

    s_mul_aligned(w2_buf, eval_a, eval_b, scratch);

    /* (4) w3 = ((a0 + a2) - a1) * ((b0 + b2) - b1) */
    eval_a[k..].fill(0);
    eval_b[k..].fill(0);
    let mut w3_is_neg = false;

    // a0 + a2
    eval_a[..k].copy_from_slice(a0);
    s_iadd(eval_a, a2);

    // (a0 + a2) - a1
    let eval_a_len = eval_a.iter().rposition(|&x| x != 0).map_or(1, |i| i + 1);
    match s_cmp(&eval_a[..eval_a_len], a1) {
        Ordering::Less => {
            // |a1| > |a0 + a2|
            s_isub_aligned_from_other(&mut eval_a[..k], a1);
            w3_is_neg = !w3_is_neg;
        }
        Ordering::Equal => {
            eval_a.fill(0);
        }
        Ordering::Greater => {
            s_isub(eval_a, a1);
        }
    }

    // b0 + b2
    eval_b[..k].copy_from_slice(b0);
    s_iadd(eval_b, b2);

    // (b0 + b2) - b1
    let eval_b_len = eval_b.iter().rposition(|&x| x != 0).map_or(1, |i| i + 1);
    match s_cmp(&eval_b[..eval_b_len], b1) {
        Ordering::Less => {
            // |b1| > |b0 + b2|
            s_isub_aligned_from_other(&mut eval_b[..k], b1);
            w3_is_neg = !w3_is_neg;
        }
        Ordering::Equal => {
            eval_b.fill(0);
        }
        Ordering::Greater => {
            s_isub(eval_b, b1);
        }
    }

    s_mul_aligned(w3_buf, &eval_a[..k + 1], &eval_b[..k + 1], scratch);

    /* (5) w4 = a2 * b2 */
    s_mul_aligned(&mut r[4 * k..4 * k + 2 * nr], a2, b2, scratch);

    s_toomcook3_interpolate(
        r, n, k, eval_buf, w1_buf, w2_buf, w3_buf, w3_is_neg, scratch,
    );
}

/// Interpolation + recomposition steps in ToomCook3, used by both
/// s_mul_toomcook3_aligned(), s_square_toomcook3().
///
/// In: w0 = r[..2*k], w4 = r[4*k..4*k+2*nr], w1 = w1_buf, w2 = w2_buf,
/// |w3| = w3_buf, w3 < 0 <==> w3_is_neg. num_digits(eval_buf) = 2 * (k + 3)
/// num_digits(scratch) >= 2 * (k + 3).
/// Out: r[0:2*n].
#[allow(clippy::too_many_arguments)]
pub(crate) fn s_toomcook3_interpolate(
    r: &mut [Digit],
    n: usize,
    k: usize,
    eval_buf: &mut [Digit],
    w1_buf: &mut [Digit],
    w2_buf: &mut [Digit],
    w3_buf: &mut [Digit],
    w3_is_neg: bool,
    scratch: &mut [Digit],
) {
    let nr = n - 2 * k;

    // Zeroed for recomposition
    r[2 * k..4 * k].fill(0);

    /*
     *  Interpolation
     */
    let w0_buf = &r[..2 * k];
    let w4_buf = &r[4 * k..4 * k + 2 * nr];
    let w3p_buf = eval_buf; // 2 * (k + 3)
    let (w1p_buf, _scratch) = scratch.split_at_mut(2 * (k + 3));
    w3p_buf.fill(0);
    w1p_buf.fill(0);

    /* w2 = (w2 - w3)/3 */
    if w3_is_neg {
        // w3 < 0 ==> w2 - (-w3) = w2 + w3
        s_iadd(w2_buf, w3_buf);
    } else {
        // w3 >= 0 ==> w2 - w3
        s_isub(w2_buf, w3_buf);
    }
    s_idivrem_digit(w2_buf, 3);

    /* w3 = (w1 - w3)/2 */
    let w1_len = w1_buf.iter().rposition(|&x| x != 0).map_or(1, |i| i + 1);
    w3p_buf[..w1_len].copy_from_slice(&w1_buf[..w1_len]);
    if w3_is_neg {
        // w3 < 0 ==> w1 - (-w3) = w1 + w3
        s_iadd(w3p_buf, w3_buf);
    } else {
        // w3 >= 0 ==> w1 - w3
        s_isub(w3p_buf, w3_buf);
    }
    s_ishr(w3p_buf, 1);

    /* w1 = (w1 - w0) */
    s_sub(&mut w1p_buf[..2 * (k + 2)], w1_buf, w0_buf);

    /* w2 = (w2 - w1) >> 1 - w4 << 1 */
    s_isub(w2_buf, w1p_buf);
    s_ishr(w2_buf, 1);
    s_sub_muldigit(w2_buf, w4_buf, 2);

    /* w1 = (w1 - w3 - w4) */
    s_isub(w1p_buf, w3p_buf);
    s_isub(w1p_buf, w4_buf);

    /* w3 = (w3 - w2) */
    s_isub(w3p_buf, w2_buf);

    /*
     * Recomposition. w0_buf and w4_buf are already in r[..2*k] and
     * r[4*k..4*k+2*nr], respectively.
     */
    s_iadd(&mut r[k..2 * n], w3p_buf);
    s_iadd(&mut r[2 * k..2 * n], w1p_buf);
    s_iadd(&mut r[3 * k..2 * n], w2_buf);
}

/* Higher-Level Multiplication Routines */

pub(crate) fn s_mul_aligned(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
    scratch: &mut [Digit],
) {
    debug_assert_eq!(a.len(), b.len());
    debug_assert!(r.len() >= 2 * a.len());
    if a.len() <= MUL_KARATSUBA_CUTOFF {
        s_mul_gradeschool(r, a, b);
    } else if a.len() <= MUL_TOOMCOOK3_CUTOFF {
        s_mul_karatsuba_aligned(r, a, b, scratch);
    } else if a.len() <= MUL_FFT_CUTOFF {
        s_mul_toomcook3_aligned(r, a, b, scratch);
    } else {
        s_mul_fft(r, a, b, scratch);
    }
}

/// r[0:m+n] = a[0:m] * b[0:n]
/*
Based on section 1.3.5 (Unbalanced Multiplication) of Brent and Zimmermann,
Modern Computer Arithmetic.

"Assume the larger operand has size m, and the smaller has size n <= m...
When m is an exact multiple of n, say m = kn, a trivial strategy is to cut
the larger operand into k pieces..."

When m is not an exact multiple of n, this library cuts the larger operand
into pieces of n digits, except the last which will have m mod n < n digits.
The product of smaller operand (n digits) with the last piece (m mod n < n)
digits is also an unbalanced multiplication, which can be computed by applying
this function recursively.

When the smaller operand has more than MUL_FFT_CUTOFF digits, see
s_mul_fft_unbalanced() instead.
*/
pub(crate) fn s_mul_general(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
    scratch: &mut [Digit],
) {
    debug_assert!(!a.is_empty() && !b.is_empty());
    debug_assert!(r.len() >= a.len() + b.len());
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let (m, n) = (a.len(), b.len());
    if n <= MUL_KARATSUBA_CUTOFF {
        s_mul_gradeschool(r, a, b);
        return;
    }
    if m == n {
        s_mul_aligned(r, a, b, scratch);
        return;
    }
    if n > MUL_FFT_CUTOFF {
        s_mul_fft_unbalanced(r, a, b, scratch);
        return;
    }

    // Cut larger operand a into "piece"s, terminology borrowed from Brent
    // and Zimmermann.
    // a = a0 * B^(0n) + a1 * B^(1n) + a2 * B^(2n) + ...
    // Each "piece" has n digits, except maybe the last (if m is not an exact
    // multiple of n), in which case the last "piece" has m mod n < n digits.
    // Then sum the ai * B^(in) * b
    let (buffer, scratch) = scratch.split_at_mut(2 * n);
    s_mul_aligned(&mut r[..2 * n], &a[..n], b, scratch);
    r[2 * n..m + n].fill(0);
    for (i, a_i) in a.chunks(n).enumerate().skip(1) {
        let piece = &mut buffer[..a_i.len() + n];
        if a_i.len() == n {
            s_mul_aligned(piece, a_i, b, scratch);
        } else {
            s_mul_general(piece, b, a_i, scratch);
        }
        s_iadd(&mut r[i * n..m + n], piece);
    }
}

/// r[0:m+n] = a[0:m] * b[0:n], m > n > MUL_FFT_CUTOFF
/*
MCA Section 1.3.5: "If evaluation-interpolation algorithms are used, the cost
depends mainly on the size of the result, that is m + n, so we have M(m, n) <=
M((m + n)/2), at least approximately. We can do better than M((m + n)/2) if n
is much smaller than m..." Exercise 1.16: "For an integer k >= 2 and
multiplication of two numbers of size k n and n, show that the trivial strategy
which performs k multiplications, each n x n, is not the best possible in the
FFT range."

FFTMulMod (Algo 2.4) outputs C = A B mod (2^n + 1), same as
A B if A B < 2^n + 1. So compute m x n prod directly if m <=
MUL_FFT_UNBALANCED_RATIO n. If not, cut big operand into subsets/pieces of
MUL_FFT_UNBALANCED_RATIO n digits (except for maybe the last), similar to
the "trival strategy" in section 1.3.5 but with longer pieces...
*/
fn s_mul_fft_unbalanced(
    r: &mut [Digit],
    a: &[Digit],
    b: &[Digit],
    scratch: &mut [Digit],
) {
    let (m, n) = (a.len(), b.len());
    debug_assert!(m > n && n > MUL_FFT_CUTOFF);
    let p = MUL_FFT_UNBALANCED_RATIO * n;
    if m <= p {
        s_mul_fft(r, a, b, scratch);
        return;
    }

    let (buffer, scratch) = scratch.split_at_mut(p + n);
    s_mul_fft(&mut r[..p + n], &a[..p], b, scratch);
    r[p + n..m + n].fill(0);
    for (i, a_i) in a.chunks(p).enumerate().skip(1) {
        let piece = &mut buffer[..a_i.len() + n];
        s_mul_general(piece, a_i, b, scratch);
        s_iadd(&mut r[i * p..m + n], piece);
    }
}

/// Return the three digits (least significant first) of the product of two
/// double digits, if one of them is a single digit.
#[inline(always)]
fn s_mul_ddigits(a: DDigit, b: DDigit) -> Option<[Digit; 3]> {
    let (u, v) = if (b >> Digit::BITS) == 0 {
        (a, b)
    } else if (a >> Digit::BITS) == 0 {
        (b, a)
    } else {
        return None;
    };
    // (u_1 β + u_0) v, v a digit
    let low: DDigit = (u as Digit as DDigit) * v;
    // At most (β - 1)^2 + (β - 1) < β^2
    let high: DDigit = (u >> Digit::BITS) * v + (low >> Digit::BITS);
    Some([low as Digit, high as Digit, (high >> Digit::BITS) as Digit])
}

/// Return the four digits (least significant first) of the product of two
/// double digits.
#[inline]
fn s_mul_ddigits_full(a: DDigit, b: DDigit) -> [Digit; 4] {
    let lo = |x: DDigit| x as Digit as DDigit;
    let hi = |x: DDigit| x >> Digit::BITS;
    let (a0b0, a0b1) = (lo(a) * lo(b), lo(a) * hi(b));
    let (a1b0, a1b1) = (hi(a) * lo(b), hi(a) * hi(b));
    let sum_1 = hi(a0b0) + lo(a0b1) + lo(a1b0);
    let sum_2 = hi(sum_1) + hi(a0b1) + hi(a1b0) + lo(a1b1);
    let sum_3 = hi(sum_2) + hi(a1b1);
    [
        a0b0 as Digit,
        sum_1 as Digit,
        sum_2 as Digit,
        sum_3 as Digit,
    ]
}

impl Arbi {
    /// self = (-1)^{neg} a b, for double digits a and b. No memory allocation
    /// occurs if the product has at most two digits, or if `self` has room.
    #[inline(always)]
    fn assign_ddigit_product(&mut self, a: DDigit, b: DDigit, neg: bool) {
        match s_mul_ddigits(a, b) {
            Some(product) => {
                self.vec.assign_three(product);
                self.set_negative(neg && a != 0 && b != 0);
            }
            None => self.assign_ddigit_product_full(a, b, neg),
        }
    }

    /// `Arbi::assign_ddigit_product()`, for a and b of two digits each.
    fn assign_ddigit_product_full(&mut self, a: DDigit, b: DDigit, neg: bool) {
        let product = s_mul_ddigits_full(a, b);
        self.vec.clear();
        // At least three digits... a and b are at least β
        self.vec
            .extend_from_slice(&product[..3 + usize::from(product[3] != 0)]);
        self.set_negative(neg);
    }

    /// (-1)^{neg} a b, for double digits a and b. No memory allocation occurs
    /// if the product has at most two digits.
    #[inline(always)]
    fn ddigit_product(a: DDigit, b: DDigit, neg: bool) -> Arbi {
        match s_mul_ddigits(a, b) {
            Some(product) => Arbi::from_parts(
                Digits::from_three(product),
                // Zero if and only if a factor is
                neg && a != 0 && b != 0,
            ),
            None => Self::ddigit_product_full(a, b, neg),
        }
    }

    /// `Arbi::ddigit_product()`, for a and b of two digits each.
    fn ddigit_product_full(a: DDigit, b: DDigit, neg: bool) -> Arbi {
        let product = s_mul_ddigits_full(a, b);
        // At least three digits... a and b are at least β
        Arbi::from_parts(
            Digits::from_slice_with_spare(
                &product[..3 + usize::from(product[3] != 0)],
                0,
            ),
            neg,
        )
    }

    /// a b, allocated once (if at all) at its final size.
    #[inline(always)]
    pub(crate) fn mul_ref(a: &Arbi, b: &Arbi) -> Arbi {
        match (a.vec.as_inline(), b.vec.as_inline()) {
            (Some(x), Some(y)) => {
                Self::ddigit_product(x, y, a.is_negative() ^ b.is_negative())
            }
            _ => Self::mul_ref_general(a, b),
        }
    }

    fn mul_ref_general(a: &Arbi, b: &Arbi) -> Arbi {
        let neg = a.is_negative() ^ b.is_negative();
        let square = core::ptr::eq(a, b);
        let (a, b): (&[Digit], &[Digit]) = (&a.vec, &b.vec);
        if a.is_empty() || b.is_empty() {
            return Arbi::zero();
        }
        let mut vec = vec![0; a.len() + b.len()];
        if square {
            let mut scratch = vec![0; square_scratch_size(a.len())];
            s_square(&mut vec, a, &mut scratch);
        } else {
            let mut scratch = vec![0; scratch_size(a.len(), b.len())];
            s_mul_general(&mut vec, a, b, &mut scratch);
        }
        DigitBuf::trim(&mut vec);
        Arbi {
            vec: Digits::on_heap(vec, neg),
        }
    }

    /// r = a b
    #[cfg(test)]
    pub(crate) fn mul_(r: &mut Arbi, a: &Arbi, b: &Arbi) {
        if let (Some(x), Some(y)) = (a.vec.as_inline(), b.vec.as_inline()) {
            return r.assign_ddigit_product(
                x,
                y,
                a.is_negative() ^ b.is_negative(),
            );
        }
        if a.is_zero() || b.is_zero() {
            r.make_zero();
            return;
        }
        Self::mul_general(r, a, b);
    }

    /// r = a b, a, b != 0
    fn mul_general(r: &mut Arbi, a: &Arbi, b: &Arbi) {
        r.vec.clear();
        r.vec.resize(a.size() + b.size(), 0);
        if core::ptr::eq(a, b) {
            let mut scratch = vec![0; square_scratch_size(a.size())];
            s_square(&mut r.vec, &a.vec, &mut scratch);
        } else {
            let mut scratch = vec![0; scratch_size(a.size(), b.size())];
            s_mul_general(&mut r.vec, &a.vec, &b.vec, &mut scratch);
        }
        r.set_negative(a.is_negative() ^ b.is_negative());
        r.trim();
    }

    /// self *= rhs
    #[inline(always)]
    pub(crate) fn mul_assign_(&mut self, rhs: &Arbi) {
        match (self.vec.as_inline(), rhs.vec.as_inline()) {
            (Some(x), Some(y)) => self.assign_ddigit_product(
                x,
                y,
                self.is_negative() ^ rhs.is_negative(),
            ),
            _ => self.mul_assign_general(rhs),
        }
    }

    fn mul_assign_general(&mut self, rhs: &Arbi) {
        if self.is_zero() || rhs.is_zero() {
            self.make_zero();
        } else if let [digit] = *rhs.vec {
            Self::imul1add1(self, digit, None);
            self.set_negative(self.is_negative() ^ (rhs.is_negative()));
        } else {
            let tmp = self.clone();
            Self::mul_general(self, &tmp, rhs);
        }
    }

    /// self *= rhs
    #[inline(always)]
    pub(crate) fn mul_assign_arbi_like_view(&mut self, rhs: ArbiLikeView) {
        match (self.vec.as_inline(), s_as_ddigit(rhs.vec)) {
            (Some(x), Some(y)) => self.assign_ddigit_product(
                x,
                y,
                self.is_negative() ^ rhs.is_negative(),
            ),
            _ => self.mul_assign_arbi_like_view_general(rhs),
        }
    }

    fn mul_assign_arbi_like_view_general(&mut self, rhs: ArbiLikeView) {
        if self.is_zero() || rhs.is_zero() {
            self.make_zero();
        } else if let [digit] = *rhs.vec {
            Self::imul1add1(self, digit, None);
            self.set_negative(self.is_negative() ^ (rhs.is_negative()));
        } else {
            let mut ret = Arbi::zero();
            Self::mul_with_arbi_like_view(&mut ret, (&*self).into(), rhs);
            *self = ret;
        }
    }

    pub(crate) fn mul_with_arbi_like_view(
        r: &mut Arbi,
        a: ArbiLikeView,
        b: ArbiLikeView,
    ) {
        if let (Some(x), Some(y)) = (s_as_ddigit(a.vec), s_as_ddigit(b.vec)) {
            return r.assign_ddigit_product(
                x,
                y,
                a.is_negative() ^ b.is_negative(),
            );
        }
        if a.is_zero() || b.is_zero() {
            r.make_zero();
            return;
        }
        r.vec.clear();
        r.vec.resize(a.size() + b.size(), 0);
        let mut scratch = vec![0; scratch_size(a.size(), b.size())];
        s_mul_general(&mut r.vec, a.vec, b.vec, &mut scratch);
        r.set_negative(a.is_negative() ^ b.is_negative());
        r.trim();
    }

    /// Multiply this integer in place by a digit and optionally, add a digit
    /// to this integer.
    ///
    /// This function does not trim trailing zeros in the digit vector.
    ///
    /// Knuth Algorithm M, but recognizing
    /// 1. \\( j \\) is always 0
    /// 2. \\( w\_{i + j} = w\_{i} \\) is always zero when forming \\( t \\).
    /// 3. We can safely make the initial carry nonzero to implement adding a
    ///    digit.
    ///
    /// ## Complexity
    /// \\( O(n) \\)
    #[inline(always)]
    pub(crate) fn imul1add1(x: &mut Self, v: Digit, k: Option<Digit>) {
        let mut k: Digit = k.unwrap_or(0);
        for d in x.vec.iter_mut() {
            let t: DDigit = (*d as DDigit) * (v as DDigit) + (k as DDigit);
            k = (t >> Digit::BITS) as Digit; // floor(t / 2^{Digit::BITS})
            *d = t as Digit; // t mod 2^{Digit::BITS}
        }
        if k != 0 {
            x.vec.push(k);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAX: Digit = Digit::MAX;

    /// Integer with little-endian `digits` followed by the digit `top`
    fn value(digits: &[Digit], top: Digit) -> Arbi {
        let mut digits = digits.to_vec();
        digits.push(top);
        Arbi::from_slice(&digits, false)
    }

    #[test]
    fn muldigit_into_longer_and_aligned_slices() {
        let cases: [(&[Digit], &[Digit], Digit); 11] = [
            (&[0, 0], &[MAX], MAX),
            (&[MAX, 0], &[MAX], MAX),
            (&[MAX, MAX], &[MAX], MAX),
            (&[MAX, MAX], &[1], 1),
            (&[5, 9], &[7], 3),
            (&[0, MAX], &[MAX], 0),
            (&[0, 0, 0, 1], &[1, 2], MAX),
            (&[MAX], &[MAX], MAX),
            (&[3], &[2], 1),
            (&[MAX, MAX], &[MAX, MAX], MAX),
            (&[9, 8, 7], &[MAX, 0, 5], 4),
        ];
        for (r, a, b) in cases {
            let product = value(a, 0) * b;

            let mut sum = r.to_vec();
            let carry = s_add_muldigit(&mut sum, a, b);
            assert!(carry <= 1 || a.len() == r.len());
            assert_eq!(value(&sum, carry), value(r, 0) + &product);

            // r - a b = diff - borrow * B^{r.len()}
            let mut diff = r.to_vec();
            let borrow = s_sub_muldigit(&mut diff, a, b);
            assert!(borrow <= 1 || a.len() == r.len());
            assert_eq!(value(&diff, 0) + product, value(r, borrow));
        }
    }

    #[test]
    fn imul_digit_add_digit() {
        let cases: [(&[Digit], Digit, Digit); 8] = [
            (&[], 5, 9),
            (&[0], MAX, MAX),
            (&[MAX], MAX, MAX),
            (&[MAX], 0, 7),
            (&[3, 4], 5, 6),
            (&[MAX, MAX], MAX, MAX),
            (&[MAX, 1], 2, 0),
            (&[MAX, 0, MAX, 7], MAX - 1, MAX),
        ];
        for (r, a, k) in cases {
            let mut product = r.to_vec();
            let carry = s_imul_digit_add_digit(&mut product, a, k);
            assert_eq!(value(&product, carry), value(r, 0) * a + k);
        }
    }
}
