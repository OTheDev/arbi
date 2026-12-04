/*
Copyright 2025-2026 Owain Davies
SPDX-License-Identifier: Apache-2.0 OR MIT
*/

pub(crate) mod impls;
#[cfg(test)]
mod test;

use crate::ops::mul;

/*
Cutoff unit = `Digit`
*/
/// T from Brent and Zimmermann, Algorithm 1.8 RecursiveDivRem: "we may replace
/// the condition m < 2 at step 1 by m < T for any integer T >= 2".
pub(crate) const DIV_RECURSIVE_CUTOFF: usize = 16;
/// s_divrem_basecase() requires >= 2 digits for the divisor.
/// s_divrem_recursive() has recursive calls that divide by B1 where
/// num_digits(B1) = n - k >= m - floor(m / 2).
/// num_digits(B1) >= 2 when m >= 3.
pub(crate) const DIV_RECURSIVE_CUTOFF_MIN: usize = 3;

/// Scratch for s_divrem_recursive()
/// n-digit divisor, (n + m)-digit dividend
/// n >= m
pub(crate) fn recursive_scratch_size(
    n: usize,
    m: usize,
    cutoff: usize,
) -> usize {
    debug_assert!(n >= m);
    if m < cutoff {
        // s_divrem_basecase()
        0
    } else {
        let k = m / 2;
        // (3) then Q1 B0 from (4)
        let hi = core::cmp::max(
            recursive_scratch_size(n - k, m - k, cutoff),
            m + 1 + mul::scratch_size(m - k + 1, k),
        );
        // (6) then Q0 B0 from (7)
        let lo = core::cmp::max(
            recursive_scratch_size(n - k, k, cutoff),
            2 * k + 1 + mul::scratch_size(k + 1, k),
        );
        core::cmp::max(hi, lo)
    }
}

/// Scratch for s_divrem_recursive_short()
/// n-digit divisor, (n + m)-digit dividend
/// cutoff <= m < n
pub(crate) fn recursive_short_scratch_size(
    n: usize,
    m: usize,
    cutoff: usize,
) -> usize {
    debug_assert!(cutoff <= m && m < n);
    // (3)(a) then D = Qhat B2 from (4) of Algo 2, Burnikel and Ziegler
    core::cmp::max(
        recursive_scratch_size(m, m, cutoff),
        n + mul::scratch_size(m, n - m),
    )
}

/// Scratch for s_divrem_unbalanced()
/// n-digit divisor, (n + m)-digit dividend
/// m > n.
pub(crate) fn unbalanced_scratch_size(
    n: usize,
    m: usize,
    cutoff: usize,
) -> usize {
    debug_assert!(m > n);
    debug_assert!(n >= 1);
    // 2n by n divisions or last might be
    // (n + (m - 1) mod n + 1) by n
    let last = (m - 1) % n + 1;
    core::cmp::max(
        recursive_scratch_size(n, n, cutoff),
        if cutoff <= last && last < n {
            recursive_short_scratch_size(n, last, cutoff)
        } else {
            recursive_scratch_size(n, last, cutoff)
        },
    )
}

/// Scratch for s_divrem()
/// n-digit divisor, (n + m)-digit dividend
pub(crate) fn divrem_scratch_size(n: usize, m: usize) -> usize {
    let cutoff = DIV_RECURSIVE_CUTOFF;
    if m < cutoff {
        // s_divrem_basecase()
        0
    } else if m < n {
        recursive_short_scratch_size(n, m, cutoff)
    } else if m == n {
        recursive_scratch_size(n, m, cutoff)
    } else {
        unbalanced_scratch_size(n, m, cutoff)
    }
}
