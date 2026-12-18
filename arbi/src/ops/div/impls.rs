use crate::comparisons::s_cmp_aligned;
use crate::ops::add::impls::{
    s_dec, s_iadd, s_iadd_aligned, s_iadd_digit, s_isub, s_isub_aligned,
};
use crate::ops::div::{DIV_RECURSIVE_CUTOFF, DIV_RECURSIVE_CUTOFF_MIN};
use crate::ops::mul::impls::{s_mul_general, s_sub_muldigit_aligned};
use crate::{Arbi, DDigit, Digit};
use core::cmp::Ordering;

#[allow(dead_code)]
pub(crate) fn s_idivrem_digit(q: &mut [Digit], v: Digit) -> Digit {
    let mut rem: DDigit = 0;
    for i in (0..q.len()).rev() {
        let temp = (rem << Digit::BITS) | q[i] as DDigit;
        q[i] = (temp / v as DDigit) as Digit;
        rem = temp % v as DDigit;
    }
    rem as Digit
}

/*
We borrow notation from Brent and Zimmermann, Modern Computer Arithmetic,
Section 1.4. Dividend A (n + m digits), Divisor B (n digits), B normalized,
m >= 0.

Q (m + 1 digits) and R denote the quotient and remainder of A divided by B.

    A = a_0 + a_1 β + ... + a_{n + m - 1} β^{n + m - 1}
    B = b_0 + b_1 β + ... + b_{n - 1} β^{n - 1}
    Q = q_0 + q_1 β + ... + q_m β^m

β = 2^Digit::BITS. B normalized <==> most significant digit b_{n - 1} >= β/2.

The algorithms below write over A such that A[0..n] becomes R and A[n..n + m] is
zeroed.
*/

/// Assuming two's complement representation, is A < 0?
#[inline(always)]
fn s_is_negative(a: &[Digit]) -> bool {
    a[a.len() - 1] >> (Digit::BITS - 1) != 0
}

/// BasecaseDivRem(A, B), Algorithm 1.6
///
/// Quotient selection step from Knuth Algorithm D.
///
/// TODO: see if we can make it more like knuth algo D as implemented before and
/// if it changes efficiency.
pub(crate) fn s_divrem_basecase(q: &mut [Digit], a: &mut [Digit], b: &[Digit]) {
    const BASE: DDigit = Digit::MAX as DDigit + 1;

    let n = b.len();
    let m = a.len() - n;

    debug_assert!(n >= 2);
    debug_assert_eq!(q.len(), m + 1);
    debug_assert!(b[n - 1] >> (Digit::BITS - 1) == 1);

    // (1) if A >= β^m B then q_m <- 1, A <- A - β^m B else q_m <- 0
    if s_cmp_aligned(&a[m..], b) != Ordering::Less {
        q[m] = 1;
        s_isub_aligned(&mut a[m..], b);
    } else {
        q[m] = 0;
    }

    let vp = b[n - 1] as DDigit;
    let vpp = b[n - 2] as DDigit;
    // v <- RECIPROCAL_WORD(b_{n-1}) from Moller and Granlund, "Improved
    // division by invariant integers".
    // v = (B^2 - 1) / d - B where d here is b[n - 1]
    let v = if m > 1 {
        // This path using v is not at all necessary for correctness of the
        // algorithm, but is an optimization to minimize costly hardware
        // divisions in the loop in step (2) as div_2_by_1() uses no hardware
        // division. (We could remove v from this function.) m > 1 is an
        // empirical choice, not mandated by this optimization path, made
        // when reciprocal_word() itself cost a division on every target (it
        // still does with 32-bit digits), so that it could only pay off with
        // more than one quotient digit.
        Some(Arbi::reciprocal_word(b[n - 1]))
    } else {
        None
    };

    // (2) for j from m - 1 downto 0 do
    // Invariant: A < β^(j+1) B.
    for j in (0..m).rev() {
        // (3) q_j^* <- floor((a_{n+j} β + a_{n+j-1}) / b_{n-1})
        // Both branches in the match below compute this (and its remainder).
        // The first branch is cheaper and computes this if the conditions of
        // DIV2BY1 are satisfied.
        let mut q_hat: DDigit;
        let mut r_hat: DDigit;
        match v {
            // (q, r) <- DIV2BY1(<u_1, u_0>, d, v) from Moller and Granlund
            // In: B/2 <= d < B, u_1 < d, v = (B^2 - 1) / d - B
            // Here, d is b[n-1], u_1 is a[n+j], u_0 is a[n+j-1]
            Some(v) if a[j + n] < b[n - 1] => {
                let (q, r) =
                    Arbi::div_2_by_1(a[j + n], a[j + n - 1], b[n - 1], v);
                q_hat = q as DDigit;
                r_hat = r as DDigit;
            }
            _ => {
                let tmp = ((a[j + n] as DDigit) << Digit::BITS)
                    | a[j + n - 1] as DDigit;
                q_hat = tmp / vp;
                r_hat = tmp % vp;
            }
        }

        // (4) q_j <- min(q_j^*, β - 1), as from step D3 of Knuth Algorithm D.
        while q_hat >= BASE
            || q_hat * vpp > ((r_hat << Digit::BITS) | a[j + n - 2] as DDigit)
        {
            q_hat -= 1;
            r_hat += vp;
            if r_hat >= BASE {
                break;
            }
        }
        let mut qj = q_hat as Digit;

        // (5) A <- A - q_j β^j B
        let borrow = s_sub_muldigit_aligned(&mut a[j..j + n], b, qj);
        let (top, negative) = a[j + n].overflowing_sub(borrow);
        a[j + n] = top;

        // Because of the quotient selection step from Knuth Algo D, this runs
        // at most once.
        // (6) while A < 0 do
        if negative {
            // (7) q_j <- q_j - 1
            qj -= 1;
            // (8) A <- A + β^j B
            let carry = s_iadd_aligned(&mut a[j..j + n], b);
            a[j + n] = a[j + n].wrapping_add(carry as Digit);
        }
        debug_assert_eq!(a[j + n], 0);

        q[j] = qj;
    }
    // (9) return Q, R = A
}

/// RecursiveDivRem from Brent and Zimmermann, Algorithm 1.8.
///
/// In: A (n + m digits), B (n digits), B normalized, n >= m, n >= 2
/// Out: quotient Q[0..=m], remainder A
pub(crate) fn s_divrem_recursive(
    q: &mut [Digit],
    a: &mut [Digit],
    b: &[Digit],
    cutoff: usize,
    scratch: &mut [Digit],
) {
    let n = b.len();
    let m = a.len() - n;

    debug_assert!(n >= m);
    debug_assert_eq!(q.len(), m + 1);
    debug_assert!(cutoff >= DIV_RECURSIVE_CUTOFF_MIN);

    // (1) if m < T then return BasecaseDivRem(A, B)
    if m < cutoff {
        s_divrem_basecase(q, a, b);
        return;
    }

    // (2) k <- floor(m/2), B1 <- B div β^k, B0 <- B mod β^k
    let k = m / 2;
    let (b0, b1) = b.split_at(k);

    // (3) (Q1, R1) <- RecursiveDivRem(A div β^{2k}, B1)
    // Q1 = q[k..=m], R1 = a[2k..n+k].
    s_divrem_recursive(&mut q[k..], &mut a[2 * k..], b1, cutoff, scratch);

    // (4) A' <- R1 β^{2k} + (A mod β^{2k}) - Q1 B0 β^k
    // A' = a[0..=n+k]. num_digits(Q1 B0) = m + 1
    // From Theorem 1.4.2: -2 β^{m+k} < A' < β^k B.
    debug_assert_eq!(a[n + k], 0);
    {
        let (product, scratch) = scratch.split_at_mut(m + 1);
        s_mul_general(product, &q[k..], b0, scratch);
        s_isub(&mut a[k..=n + k], product);
    }

    // (5) while A' < 0 do Q1 <- Q1 - 1, A' <- A' + β^k B
    while s_is_negative(&a[..=n + k]) {
        s_dec(&mut q[k..]);
        s_iadd(&mut a[k..=n + k], b);
    }

    // (6) (Q0, R0) <- RecursiveDivRem(A' div β^k, B1)
    // Q0 = q[0..=k], R0 = a[k..n], q[k] the least significant digit of Q1
    let q1_lsd = q[k];
    s_divrem_recursive(&mut q[..=k], &mut a[k..n + k], b1, cutoff, scratch);

    // (7) A'' <- R0 β^k + (A' mod β^k) - Q0 B0
    // A'' = a[0..=n], num_digits(Q0 B0) = 2k + 1.
    // From Theorem 1.4.2: -2 β^{2k} < A'' < B.
    debug_assert_eq!(a[n], 0);
    {
        let (product, scratch) = scratch.split_at_mut(2 * k + 1);
        s_mul_general(product, &q[..=k], b0, scratch);
        s_isub(&mut a[..=n], product);
    }

    // (8) while A'' < 0 do Q0 <- Q0 - 1, A'' <- A'' + B
    while s_is_negative(&a[..=n]) {
        s_dec(&mut q[..=k]);
        s_iadd(&mut a[..=n], b);
    }

    // (9) return Q := Q1 β^k + Q0, R := A''
    // From Theorem 1.4.2: 0 <= A' < β^k B after (5) ==> Q0 < β^k
    debug_assert_eq!(q[k], 0);
    let carry = s_iadd_digit(&mut q[k..], q1_lsd);
    debug_assert!(!carry);
}

/// Based on Burnikel and Ziegler, Algorithm 2, with l and k from Lemma 2 in
/// place of n. Algorithm 2 is based on Lemma 2, which allows us to adapt
/// Algorithm 2 to the more general case.
///
/// ```text
/// Let 0 <= A < β^l B and β^(l+k) / 2 <= B < β^(l+k). Computes the quotient
/// Q = floor(A/B) with remainder R = A - Q B.
///
/// 1. Split A into three parts A = [A1, A2, A3] with A1, A2 < β^l, A3 < β^k.
/// 2. Split B into two parts B = [B1, B2] with B1 < β^l, B2 < β^k.
/// 3. Distinguish the cases A1 < B1 or A1 >= B1.
///     (a) If A1 < B1, compute Qhat = floor([A1, A2] / B1) with remainder R1
///         using algorithm D_{2l/1l}.
///     (b) If A1 >= B1, set Qhat = β^l - 1 and set
///         R1 = [A1, A2] - [B1, 0] + [0, B1] (= [A1, A2] - Qhat B1).
/// 4. Compute D = Qhat B2 using Karatsuba multiplication.
/// 5. Compute Rhat = R1 β^k + A3 - D.
/// 6. As long as Rhat < 0, repeat
///    (a) Rhat = Rhat + B
///    (b) Qhat = Qhat - 1.
/// 7. Return R = Rhat, Q = Qhat.
/// ```
pub(crate) fn s_divrem_recursive_short(
    q: &mut [Digit],
    a: &mut [Digit],
    b: &[Digit],
    cutoff: usize,
    scratch: &mut [Digit],
) {
    let n = b.len();
    let m = a.len() - n;

    debug_assert!(cutoff <= m && m < n);
    debug_assert_eq!(q.len(), m + 1);
    debug_assert!(cutoff >= DIV_RECURSIVE_CUTOFF_MIN);
    debug_assert!(s_cmp_aligned(&a[m..], b) == Ordering::Less);

    // l = m, k = n - m
    let k = n - m;

    // (1) Split A into three parts A = [A1, A2, A3] with A1, A2 < β^l, A3 < β^k
    // A1 = a[n..n+m], A2 = a[k..n], A3 = a[0..k].
    // (2) Split B into two parts B = [B1, B2] with B1 < β^l, B2 < β^k
    // B1 = b[k..n], B2 = b[0..k].
    let (b2, b1) = b.split_at(k);

    // (3) Distinguish the cases A1 < B1 or A1 >= B1
    // Qhat = q[0..m], R1 = a[k..=n]
    if s_cmp_aligned(&a[n..], b1) == Ordering::Less {
        // (a) If A1 < B1, compute Qhat = floor([A1, A2] / B1) with remainder R1
        // using algorithm D_{2l/1l}, s_divrem_recursive()
        s_divrem_recursive(q, &mut a[k..], b1, cutoff, scratch);
        debug_assert_eq!(q[m], 0);
    } else {
        // (b) If A1 >= B1, set Qhat = β^l - 1 and set
        // R1 = [A1, A2] - [B1, 0] + [0, B1]
        q[..m].fill(Digit::MAX);
        q[m] = 0;
        let borrow = s_isub_aligned(&mut a[n..], b1);
        debug_assert!(!borrow);
        let carry = s_iadd(&mut a[k..], b1);
        debug_assert!(!carry);
    }

    // (4) Compute D = Qhat B2 using [..] multiplication
    // (5) Compute Rhat = R1 β^k + A3 - D.
    // num_digits(D) = n, Rhat = a[0..=n].
    debug_assert!(a[n] <= 1);
    {
        let (d, scratch) = scratch.split_at_mut(n);
        s_mul_general(d, &q[..m], b2, scratch);
        s_isub(&mut a[..=n], d);
    }

    // (6) As long as Rhat < 0, repeat (a) Rhat = Rhat + B (b) Qhat = Qhat - 1.
    while s_is_negative(&a[..=n]) {
        s_iadd(&mut a[..=n], b);
        s_dec(&mut q[..m]);
    }
    // (7) Return R = Rhat, Q = Qhat.
}

/// UnbalancedDivision, Algorithm 1.9, Brent and Zimmermann
///
/// In: A (n + m digits), B (n digits) normalized, m > n >= 2
/// Out: quotient Q[0..=m], remainder A
pub(crate) fn s_divrem_unbalanced(
    q: &mut [Digit],
    a: &mut [Digit],
    b: &[Digit],
    cutoff: usize,
    scratch: &mut [Digit],
) {
    let n = b.len();
    let mut m = a.len() - n;

    debug_assert!(m > n);
    debug_assert_eq!(q.len(), m + 1);

    // Q <- 0
    // Q = q[m..], m will decrease
    q[m] = 0;
    // while m > n do
    while m > n {
        // (q, r) <- RecursiveDivRem(A div β^{m-n}, B), 2n by n division
        // r = a[m-n..m]
        // q = q[m-n..=m], with most significant digit the least significant
        // digit of Q
        let q_lsd = q[m];
        s_divrem_recursive(
            &mut q[m - n..=m],
            &mut a[m - n..m + n],
            b,
            cutoff,
            scratch,
        );
        // Q <- Q β^n + q
        let carry = s_iadd_digit(&mut q[m..], q_lsd);
        debug_assert!(!carry);
        // A <- r β^(m-n) + A mod β^(m-n)
        // m <- m - n
        m -= n;
    }
    // (q, r) <- RecursiveDivRem(A, B)
    // Not Algorithm 1.9: if cutoff <= m < n, use Algorithm 2 of Burnikel and
    // Ziegler instead. r < B ==> A < β^m B.
    let q_lsd = q[m];
    if cutoff <= m && m < n {
        s_divrem_recursive_short(
            &mut q[..=m],
            &mut a[..m + n],
            b,
            cutoff,
            scratch,
        );
    } else {
        s_divrem_recursive(&mut q[..=m], &mut a[..m + n], b, cutoff, scratch);
    }
    // return Q := Q β^m + q, R := r
    let carry = s_iadd_digit(&mut q[m..], q_lsd);
    debug_assert!(!carry);
}

/// a needs n + m digits, b needs n >= 2 digits, q needs m + 1 digits, b
/// assumed normalized, scratch needs >= divrem_scratch_size(n, m) digits
///
/// Returns quotient in q[0..=m] and a is mutated to the remainder.
pub(crate) fn s_divrem(
    q: &mut [Digit],
    a: &mut [Digit],
    b: &[Digit],
    scratch: &mut [Digit],
) {
    let n = b.len();
    let m = a.len() - n;
    let cutoff = DIV_RECURSIVE_CUTOFF;
    if m < cutoff {
        // Algorithm 1.8 step 1, Brent and Zimmermann
        s_divrem_basecase(q, a, b)
    } else if m < n {
        // Algorithm 1.6 step 1, Brent and Zimmermann ==> A < β^m B
        let q_m = if s_cmp_aligned(&a[m..], b) != Ordering::Less {
            s_isub_aligned(&mut a[m..], b);
            1
        } else {
            0
        };
        // Algorithm 2, Burnikel and Ziegler
        s_divrem_recursive_short(q, a, b, cutoff, scratch);
        q[m] = q_m;
    } else if m == n {
        s_divrem_recursive(q, a, b, cutoff, scratch)
    } else {
        s_divrem_unbalanced(q, a, b, cutoff, scratch)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn divrem_digit() {
        const MAX: Digit = Digit::MAX;
        let dividends: [&[Digit]; 7] = [
            &[],
            &[0],
            &[7],
            &[MAX],
            &[0, 1],
            &[MAX, MAX - 1],
            &[MAX, MAX],
        ];
        for u in dividends {
            let value = u
                .iter()
                .rev()
                .fold(0, |acc: DDigit, &d| (acc << Digit::BITS) | d as DDigit);
            for v in [1, 2, 3, 10, MAX / 2 + 1, MAX - 1, MAX] {
                let quotient = value / v as DDigit;
                let expected_q =
                    [quotient as Digit, (quotient >> Digit::BITS) as Digit];
                let expected_rem = (value % v as DDigit) as Digit;

                let mut q = [0; 2];
                q[..u.len()].copy_from_slice(u);
                let rem = s_idivrem_digit(&mut q[..u.len()], v);
                assert_eq!(q[..u.len()], expected_q[..u.len()]);
                assert_eq!(rem, expected_rem);
            }
        }
    }
}
