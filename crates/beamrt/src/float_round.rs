//! Rounding to IEEE 754 binary16, binary32 and binary64 for the runtime's bignum-to-float
//! conversion (`bignum::Int::to_f64`) and the `float` segments of binary construction.
//! Integers of up to 64 or 128 bits elsewhere (`bignum::to_f64`'s small path, `ets/ms.rs`,
//! `term.rs`, `ets/pterm.rs`) use Rust's `as`, which rounds once by the same rule, so the
//! results agree.
//!
//! A value `±mag × 2^exp` (any number of 64-bit words) is rounded once, to nearest, ties to
//! even, as OTP's `big_to_double` (`erts/emulator/beam/big.c:2412-2529`) and its binary16
//! fallback `f64_to_f16` (`erts/emulator/beam/erl_bits.c:426-506`) do. Rounding each word
//! on its own, or narrowing through an intermediate width, rounds twice and can land on the
//! wrong side of the value.

/// A float width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Width {
    F16,
    F32,
    F64,
}

impl Width {
    /// Significand bits (with the implicit one), and the smallest and largest normal
    /// exponents.
    const fn params(self) -> (u32, i64, i64) {
        match self {
            Width::F16 => (11, -14, 15),
            Width::F32 => (24, -126, 127),
            Width::F64 => (53, -1022, 1023),
        }
    }

    pub(crate) const fn bits(self) -> u32 {
        match self {
            Width::F16 => 16,
            Width::F32 => 32,
            Width::F64 => 64,
        }
    }
}

/// The bits of the `width` float nearest to `±mag × 2^exp` (`mag` in little-endian 64-bit
/// words), ties to even. Infinity when that is past the largest finite value: callers that
/// must fail on overflow check for it.
pub(crate) fn round(neg: bool, mag: &[u64], exp: i64, width: Width) -> u64 {
    let (p, emin, emax) = width.params();
    let sign = u64::from(neg) << (width.bits() - 1);
    let infinity = sign | (((1u64 << (width.bits() - p)) - 1) << (p - 1));
    let Some(top) = mag.iter().rposition(|&w| w != 0) else {
        return sign;
    };
    let bitlen = (top * 64 + 64 - mag[top].leading_zeros() as usize) as i64;
    // `2^e <= |value| < 2^(e + 1)`.
    let e = bitlen - 1 + exp;
    if e > emax {
        return infinity;
    }
    if e < emin - i64::from(p) {
        // Below half the smallest subnormal.
        return sign;
    }
    // The exponent of the result's last significand bit, and how many bits of `mag` lie
    // below it.
    let mut q = e.max(emin) - i64::from(p - 1);
    let shift = q - exp;
    let mut mant = if shift <= 0 {
        // Every bit fits (`bitlen <= p`, so one word).
        mag[0] << (-shift) as u32
    } else {
        let s = shift as u64;
        let mut m = window(mag, s);
        let half = bit(mag, s - 1);
        if half && (m & 1 != 0 || any_below(mag, s - 1)) {
            m += 1;
        }
        m
    };
    if mant == 1u64 << p {
        mant >>= 1;
        q += 1;
    }
    if mant < 1u64 << (p - 1) {
        // Subnormal (`q` is the smallest exponent): a biased exponent of 0.
        return sign | mant;
    }
    let e = q + i64::from(p - 1);
    if e > emax {
        return infinity;
    }
    let bias = (1i64 << (width.bits() - p - 1)) - 1;
    sign | (((e + bias) as u64) << (p - 1)) | (mant & ((1u64 << (p - 1)) - 1))
}

/// `f` rounded to `width` (exact for [`Width::F64`]). `f` is finite, as every Erlang float.
pub(crate) fn round_f64(f: f64, width: Width) -> u64 {
    debug_assert!(f.is_finite());
    let b = f.to_bits();
    let field = ((b >> 52) & 0x7FF) as i64;
    let frac = b & ((1u64 << 52) - 1);
    let (mant, exp) = if field == 0 {
        (frac, -1074)
    } else {
        (frac | (1u64 << 52), field - 1075)
    };
    round(f.is_sign_negative(), &[mant], exp, width)
}

/// Bit `i` of `mag`.
fn bit(mag: &[u64], i: u64) -> bool {
    mag.get((i / 64) as usize).is_some_and(|w| (w >> (i % 64)) & 1 != 0)
}

/// Whether any bit of `mag` below bit `i` is set.
fn any_below(mag: &[u64], i: u64) -> bool {
    let word = ((i / 64) as usize).min(mag.len());
    mag[..word].iter().any(|&w| w != 0)
        || (word < mag.len() && !i.is_multiple_of(64) && mag[word] & ((1u64 << (i % 64)) - 1) != 0)
}

/// The 64 bits of `mag` from bit `s` up (enough for any significand).
fn window(mag: &[u64], s: u64) -> u64 {
    let (word, off) = ((s / 64) as usize, (s % 64) as u32);
    let lo = mag.get(word).map_or(0, |w| w >> off);
    let hi = if off == 0 {
        0
    } else {
        mag.get(word + 1).map_or(0, |w| w << (64 - off))
    };
    lo | hi
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A small deterministic generator (xorshift).
    fn next(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    /// Rust's `as` conversions round once, to nearest, ties to even: the same rule, so they
    /// must agree everywhere they apply.
    #[test]
    fn agrees_with_single_rounding_conversions() {
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..200_000 {
            let r = next(&mut s);
            // Integers of every length up to 64 bits.
            let n = r >> (next(&mut s) % 64);
            assert_eq!(round(false, &[n], 0, Width::F64), (n as f64).to_bits(), "{n}");
            assert_eq!(round(n != 0, &[n], 0, Width::F32) as u32, (-(n as i128) as f32).to_bits(), "{n}");
            // Finite doubles of every exponent, narrowed to binary32.
            let f = f64::from_bits(next(&mut s) & !(0x7FFu64 << 52) | ((r % 0x7FF) << 52));
            assert_eq!(round_f64(f, Width::F32) as u32, (f as f32).to_bits(), "{f:e}");
            assert_eq!(round_f64(f, Width::F64), f.to_bits(), "{f:e}");
        }
    }

    /// Expected bits from OTP 29 (`<<B:16>> = <<X:16/float>>` in `erl`).
    #[test]
    fn binary16_matches_otp() {
        for (x, bits) in [
            (1.000732421875, 0x3C01),
            (65520.0, 0x7C00),
            (65519.99, 0x7BFF),
            (65504.0, 0x7BFF),
            (-65520.0, 0xFC00),
            (5.960464477539063e-8, 0x0001),
            (2.9802322387695312e-8, 0x0000),
            (4.470348358154297e-8, 0x0001),
            (6.1005353927612305e-5, 0x0400),
            (1.0e-300, 0x0000),
            (-0.0, 0x8000),
            (2049.0, 0x6800),
            (2051.0, 0x6802),
        ] {
            assert_eq!(round_f64(x, Width::F16), bits, "{x:e}");
        }
    }
}
