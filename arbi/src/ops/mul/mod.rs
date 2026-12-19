mod arbi_x_arbi;
mod arbi_x_int;
pub(crate) mod fft;
pub(crate) mod impls;
pub(crate) mod square;
#[cfg(test)]
mod test;

/*
Cutoff unit = `Digit`
*/
pub(crate) const MUL_KARATSUBA_CUTOFF: usize = 26;
pub(crate) const MUL_TOOMCOOK3_CUTOFF: usize = 270;
pub(crate) const MUL_SQUARE_KARATSUBA_CUTOFF: usize = 31;
pub(crate) const MUL_SQUARE_TOOMCOOK3_CUTOFF: usize = 440;
pub(crate) const MUL_FFT_CUTOFF: usize = 1790;
pub(crate) const MUL_SQUARE_FFT_CUTOFF: usize = 1790;
pub(crate) const MUL_FFT_UNBALANCED_RATIO: usize = 6;

pub(crate) fn karatsuba_aligned_scratch_size(n: usize) -> usize {
    let k = (n + 1) / 2;
    (2 * k + 2) + core::cmp::max(aligned_scratch_size(k), 2 * k)
}

pub(crate) fn toomcook3_aligned_scratch_size(n: usize) -> usize {
    let k = (n + 2) / 3;
    (8 * k + 18) + core::cmp::max(aligned_scratch_size(k + 3), 2 * (k + 3))
}

pub(crate) fn aligned_scratch_size(n: usize) -> usize {
    if n <= MUL_KARATSUBA_CUTOFF {
        // Gradeschool
        0
    } else if n <= MUL_TOOMCOOK3_CUTOFF {
        karatsuba_aligned_scratch_size(n)
    } else if n <= MUL_FFT_CUTOFF {
        toomcook3_aligned_scratch_size(n)
    } else {
        fft::fft_scratch_size(2 * n)
    }
}

pub(crate) fn scratch_size(m: usize, n: usize) -> usize {
    let (m, n) = if m >= n { (m, n) } else { (n, m) };
    if n <= MUL_KARATSUBA_CUTOFF {
        // Gradeschool
        0
    } else if m == n {
        aligned_scratch_size(n)
    } else if n > MUL_FFT_CUTOFF {
        // s_mul_fft_unbalanced()
        let p = MUL_FFT_UNBALANCED_RATIO * n;
        if m <= p {
            fft::fft_scratch_size(m + n)
        } else {
            let last = m % p;
            p + n
                + core::cmp::max(
                    fft::fft_scratch_size(p + n),
                    if last == 0 { 0 } else { scratch_size(last, n) },
                )
        }
    } else {
        2 * n + core::cmp::max(aligned_scratch_size(n), scratch_size(n, m % n))
    }
}

pub(crate) fn square_karatsuba_scratch_size(n: usize) -> usize {
    let k = (n + 1) / 2;
    (2 * k + 2) + 2 * k + square_scratch_size(k)
}

pub(crate) fn square_toomcook3_scratch_size(n: usize) -> usize {
    let k = (n + 2) / 3;
    (8 * k + 18) + core::cmp::max(square_scratch_size(k + 3), 2 * (k + 3))
}

pub(crate) fn square_scratch_size(n: usize) -> usize {
    if n <= MUL_SQUARE_KARATSUBA_CUTOFF {
        // Algorithm 14.16 from Handbook of Applied Cryptography (1996)
        0
    } else if n <= MUL_SQUARE_TOOMCOOK3_CUTOFF {
        square_karatsuba_scratch_size(n)
    } else if n <= MUL_SQUARE_FFT_CUTOFF {
        square_toomcook3_scratch_size(n)
    } else {
        fft::fft_square_scratch_size(2 * n)
    }
}
