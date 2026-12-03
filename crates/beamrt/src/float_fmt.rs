//! OTP 29 float formatting for `float_to_list/1,2` and `float_to_binary/1,2`.
//!
//! Short uses Ryū's shortest round-trip decimal followed by ERTS's layout rules.
//! Fixed uses the ERTS fast rounding rule when the magnitude is at most 2^53
//! and precision is below 19. Other fixed and scientific outputs use exact
//! ties-to-even formatting. All modes share the caller's bounded buffer.

use core::fmt::{self, Write};

/// ERTS's output buffer reserves one byte for the trailing NUL.
pub const FBUF: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatFormat {
    /// Default: "%.20e".
    Legacy,
    Short,
    Fixed {
        decimals: i32,
        compact: bool,
    },
    Scientific(i32),
}

/// Formats `f` as ERTS does. `None` means `badarg`.
pub fn format(f: f64, fmt: FloatFormat, buffer: &mut [u8; FBUF]) -> Option<&[u8]> {
    let mut out = Buffer {
        bytes: buffer,
        len: 0,
    };
    match fmt {
        FloatFormat::Short => short(f, &mut out),
        FloatFormat::Legacy => scientific(f, 20, &mut out),
        FloatFormat::Scientific(n) => scientific(f, n, &mut out),
        FloatFormat::Fixed { decimals, compact } => fixed(f, decimals, compact, &mut out),
    }
    .ok()?;
    let len = out.len;
    Some(&buffer[..len])
}

struct Buffer<'a> {
    bytes: &'a mut [u8; FBUF],
    len: usize,
}

impl Buffer<'_> {
    fn reserve(&mut self, count: usize) -> Result<&mut [u8], fmt::Error> {
        let start = self.len;
        let end = start + count;
        if end >= FBUF {
            return Err(fmt::Error);
        }
        self.len = end;
        Ok(&mut self.bytes[start..end])
    }

    fn append(&mut self, bytes: &[u8]) -> fmt::Result {
        self.reserve(bytes.len())?.copy_from_slice(bytes);
        Ok(())
    }
}

impl Write for Buffer<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.append(s.as_bytes())
    }
}

/// C "%.*e". A negative precision selects the C default of six digits.
fn scientific(f: f64, decimals: i32, out: &mut Buffer<'_>) -> fmt::Result {
    let precision = if decimals < 0 { 6 } else { decimals as usize };
    if precision + 5 >= FBUF {
        return Err(fmt::Error);
    }
    write!(out, "{f:.precision$e}")?;

    // Rust emits e4 or e-4. ERTS uses a sign and at least two exponent digits.
    let exp = out.bytes[..out.len]
        .iter()
        .rposition(|&b| b == b'e')
        .ok_or(fmt::Error)?
        + 1;
    let negative = out.bytes[exp] == b'-';
    let from = exp + usize::from(negative);
    let digits = out.len - from;
    let padding = usize::from(digits == 1);
    let old_end = out.len;
    out.reserve(usize::from(!negative) + padding)?;
    let to = exp + 1 + padding;
    out.bytes.copy_within(from..old_end, to);
    out.bytes[exp] = if negative { b'-' } else { b'+' };
    if padding != 0 {
        out.bytes[exp + 1] = b'0';
    }
    Ok(())
}

/// ERTS `sys_double_to_chars_fast`.
fn fixed(f: f64, decimals: i32, compact: bool, out: &mut Buffer<'_>) -> fmt::Result {
    const POW10: [f64; 19] = [
        1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
        1e17, 1e18,
    ];
    const MAX_FLOAT: f64 = (1u64 << 53) as f64;
    let decimals = usize::try_from(decimals).map_err(|_| fmt::Error)?;
    let af = f.abs();
    if af > MAX_FLOAT || decimals >= POW10.len() {
        if decimals + 2 >= FBUF {
            return Err(fmt::Error);
        }
        write!(out, "{f:.decimals$}")?;
        if compact {
            strip_trailing_zeros(out);
        }
        return Ok(());
    }

    if f.is_sign_negative() {
        out.append(b"-")?;
    }
    if decimals == 0 {
        // C lround rounds halves away from zero.
        return write!(out, "{}", af.round() as u64);
    }
    let int_f = af.floor();
    let factor = POW10[decimals];
    let frac_f = ((af - int_f) * factor).round();
    let (int, frac) = if frac_f >= factor {
        (int_f as u64 + 1, 0)
    } else {
        (int_f as u64, frac_f as u64)
    };
    write!(out, "{int}.{frac:0decimals$}")?;
    if compact {
        strip_trailing_zeros(out);
    }
    Ok(())
}

/// ERTS keeps one digit after the point. The fallback also strips zeros
/// from an integer without a point.
fn strip_trailing_zeros(out: &mut Buffer<'_>) {
    while out.len != 0 && out.bytes[out.len - 1] == b'0' {
        out.len -= 1;
    }
    if out.len != 0 && out.bytes[out.len - 1] == b'.' {
        out.len += 1;
    }
}

fn decimal_digits(mut n: u64, buffer: &mut [u8]) -> &[u8] {
    let mut start = buffer.len();
    while n >= 10 {
        start -= 1;
        buffer[start] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    buffer[start - 1] = b'0' + n as u8;
    &buffer[start - 1..]
}

/// ERTS `ryu/to_chars.h` chooses fixed vs scientific using both the decimal
/// length and exponent, with an additional limit at the 2^53 boundary.
fn short(f: f64, out: &mut Buffer<'_>) -> fmt::Result {
    if f.is_sign_negative() {
        out.append(b"-")?;
    }
    if f == 0.0 {
        return out.append(b"0.0");
    }
    let (significand, exponent) = ryu::shortest(f);
    let mut decimal = [0; 17];
    let digits = decimal_digits(significand, &mut decimal);
    let len = digits.len() as i32;
    let whole = len + exponent;
    let scientific_exponent = whole - 1;
    let (lower, upper) = if len == 1 {
        (-4, 2)
    } else if scientific_exponent >= 10 {
        (-(len + 2), 2)
    } else {
        (-(len + 2), 1)
    };
    let fixed = (lower..=upper).contains(&exponent)
        && !((significand >= 1 << 53 && exponent == 0)
            || (significand > (1u64 << 52) / 5 && exponent == 1)
            || (significand > (1u64 << 51) / 25 && exponent == 2));

    if !fixed {
        out.append(&digits[..1])?;
        out.append(b".")?;
        out.append(if len == 1 { b"0" } else { &digits[1..] })?;
        out.append(b"e")?;
        if scientific_exponent < 0 {
            out.append(b"-")?;
        }
        let mut exponent_digits = [0; 3];
        return out.append(decimal_digits(
            scientific_exponent.unsigned_abs() as u64,
            &mut exponent_digits,
        ));
    }

    if exponent >= 0 {
        out.append(digits)?;
        out.reserve(exponent as usize)?.fill(b'0');
        out.append(b".0")
    } else if whole > 0 {
        let (integer, fraction) = digits.split_at(whole as usize);
        out.append(integer)?;
        out.append(b".")?;
        out.append(fraction)
    } else {
        out.append(b"0.")?;
        out.reserve((-whole) as usize)?.fill(b'0');
        out.append(digits)
    }
}

mod ryu {
    // The binary64 interval arithmetic and compressed powers follow Ryū.
    // Adapted from Ulf Adams's reference implementation and its Rust port.
    // https://github.com/ulfjack/ryu
    // https://github.com/dtolnay/ryu/tree/02237f8751db162e9ed0f5bd3e7135d1b256822e
    //
    // Copyright 2018 Ulf Adams
    // Boost Software License - Version 1.0 - August 17th, 2003
    //
    // Permission is hereby granted, free of charge, to any person or organization
    // obtaining a copy of the software and accompanying documentation covered by
    // this license (the "Software") to use, reproduce, display, distribute,
    // execute, and transmit the Software, and to prepare derivative works of the
    // Software, and to permit third-parties to whom the Software is furnished to
    // do so, all subject to the following:
    //
    // The copyright notices in the Software and this entire statement, including
    // the above license grant, this restriction and the following disclaimer,
    // must be included in all copies of the Software, in whole or in part, and
    // all derivative works of the Software, unless such copies or derivative
    // works are solely in the form of machine-executable object code generated by
    // a source language processor.
    //
    // THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    // IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    // FITNESS FOR A PARTICULAR PURPOSE, TITLE AND NON-INFRINGEMENT. IN NO EVENT
    // SHALL THE COPYRIGHT HOLDERS OR ANYONE DISTRIBUTING THE SOFTWARE BE LIABLE
    // FOR ANY DAMAGES OR OTHER LIABILITY, WHETHER IN CONTRACT, TORT OR OTHERWISE,
    // ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
    // DEALINGS IN THE SOFTWARE.

    const FRACTION_BITS: u32 = 52;
    const HIDDEN_BIT: u64 = 1 << FRACTION_BITS;
    const EXPONENT_BIAS: i32 = 1023;
    const SCALE_BITS: i32 = 125;

    /// The shortest decimal significand and its base-10 exponent.
    pub(super) fn shortest(f: f64) -> (u64, i32) {
        let bits = f.to_bits();
        let fraction = bits & (HIDDEN_BIT - 1);
        let exponent = ((bits >> FRACTION_BITS) & 0x7ff) as i32;
        let (significand, binary_exponent) = if exponent == 0 {
            (fraction, 1 - EXPONENT_BIAS - FRACTION_BITS as i32)
        } else {
            (
                fraction | HIDDEN_BIT,
                exponent - EXPONENT_BIAS - FRACTION_BITS as i32,
            )
        };

        // Exactly representable integers below 2^53 need no interval scaling.
        if (-52..=0).contains(&binary_exponent)
            && significand.trailing_zeros() >= (-binary_exponent) as u32
        {
            let mut digits = significand >> -binary_exponent;
            let mut decimal_exponent = 0;
            while digits.is_multiple_of(10) {
                digits /= 10;
                decimal_exponent += 1;
            }
            return (digits, decimal_exponent);
        }

        // Two extra bits express the rounding interval, including the shorter
        // distance to the previous value at a normal power of two.
        let closed = significand.is_multiple_of(2);
        let e2 = binary_exponent - 2;
        let center = significand * 4;
        let lower = center - 1 - u64::from(fraction != 0 || exponent <= 1);
        let upper = center + 2;

        let (multiplier, shift, exponent, exact_lower, exact_center, exclude_upper) = if e2 >= 0 {
            let q = ((e2 as u32 * 78_913) >> 18) - u32::from(e2 > 3);
            let shift = SCALE_BITS + pow5_bits(q) - 1 + q as i32 - e2;
            let (mut exact_lower, mut exact_center, mut exclude_upper) = (false, false, false);
            if q <= 21 {
                let divisor = POW5[q as usize];
                if center.is_multiple_of(5) {
                    exact_center = center.is_multiple_of(divisor);
                } else if closed {
                    exact_lower = lower.is_multiple_of(divisor);
                } else {
                    exclude_upper = upper.is_multiple_of(divisor);
                }
            }
            (
                inverse_pow5(q),
                shift,
                q as i32,
                exact_lower,
                exact_center,
                exclude_upper,
            )
        } else {
            let neg_e2 = (-e2) as u32;
            let q = ((neg_e2 * 732_923) >> 20) - u32::from(neg_e2 > 1);
            let i = neg_e2 - q;
            let shift = q as i32 - pow5_bits(i) + SCALE_BITS;
            (
                scaled_pow5(i),
                shift,
                e2 + q as i32,
                q <= 1 && closed && lower.is_multiple_of(2),
                q <= 1 || center.trailing_zeros() >= q,
                q <= 1 && !closed,
            )
        };

        let lower = mul_shift(lower, multiplier, shift);
        let center = mul_shift(center, multiplier, shift);
        let upper = mul_shift(upper, multiplier, shift) - u64::from(exclude_upper);
        trim(lower, center, upper, exponent, exact_lower, exact_center)
    }

    fn mul_shift(value: u64, multiplier: u128, shift: i32) -> u64 {
        let low = (value as u128) * ((multiplier as u64) as u128);
        let high = (value as u128) * (multiplier >> 64);
        (((low >> 64) + high) >> (shift - 64)) as u64
    }

    // Discard decimal places while a shorter value still lies in the interval.
    // Keep track of whether the lower bound is admissible and whether the
    // discarded suffix denotes an exact tie.
    fn trim(
        mut lower: u64,
        mut center: u64,
        mut upper: u64,
        mut exponent: i32,
        mut exact_lower: bool,
        mut exact_center: bool,
    ) -> (u64, i32) {
        let mut last = 0;
        if !exact_lower && !exact_center {
            if upper / 100 > lower / 100 {
                last = (center % 100) / 10;
                (lower, center, upper) = (lower / 100, center / 100, upper / 100);
                exponent += 2;
            }
            while upper / 10 > lower / 10 {
                last = center % 10;
                (lower, center, upper) = (lower / 10, center / 10, upper / 10);
                exponent += 1;
            }
            return (center + u64::from(center == lower || last >= 5), exponent);
        }

        while upper / 10 > lower / 10 {
            exact_lower &= lower.is_multiple_of(10);
            exact_center &= last == 0;
            last = center % 10;
            (lower, center, upper) = (lower / 10, center / 10, upper / 10);
            exponent += 1;
        }
        while exact_lower && lower.is_multiple_of(10) {
            exact_center &= last == 0;
            last = center % 10;
            (lower, center) = (lower / 10, center / 10);
            exponent += 1;
        }
        let round_up = last > 5 || (last == 5 && (!exact_center || !center.is_multiple_of(2)));
        (
            center + u64::from((center == lower && !exact_lower) || round_up),
            exponent,
        )
    }

    fn pow5_bits(i: u32) -> i32 {
        // Equal to the bit length of 5^i throughout the binary64 range.
        ((i * 1_217_359) >> 19) as i32 + 1
    }

    fn scaled_pow5(i: u32) -> u128 {
        let anchor = i / STRIDE;
        let anchor_i = anchor * STRIDE;
        let seed = POSITIVE[anchor as usize];
        if i == anchor_i {
            return seed;
        }
        let factor = POW5[(i - anchor_i) as usize] as u128;
        let shift = pow5_bits(i) - pow5_bits(anchor_i);
        normalized_product(seed, factor, shift) + correction(&POSITIVE_CORRECTIONS, i)
    }

    fn inverse_pow5(i: u32) -> u128 {
        let anchor = i.div_ceil(STRIDE);
        let anchor_i = anchor * STRIDE;
        let seed = INVERSE[anchor as usize];
        if i == anchor_i {
            return seed;
        }
        let factor = POW5[(anchor_i - i) as usize] as u128;
        let shift = pow5_bits(anchor_i) - pow5_bits(i);
        normalized_product(seed - 1, factor, shift) + 1 + correction(&INVERSE_CORRECTIONS, i)
    }

    fn normalized_product(seed: u128, factor: u128, shift: i32) -> u128 {
        let low = ((seed as u64) as u128) * factor;
        let high = (seed >> 64) * factor;
        (low >> shift) + (high << (64 - shift))
    }

    fn correction(table: &[u32], i: u32) -> u128 {
        ((table[(i / 16) as usize] >> (2 * (i % 16))) & 3) as u128
    }

    // Every 26th normalized power of five is stored as a 128-bit anchor.
    // Multiplying by one of 26 small integer powers and applying the packed
    // two-bit correction reconstructs each exact Ryū multiplier. Positive
    // multipliers are floor(5^i * 2^(125 - bit_length(5^i))). Inverse
    // multipliers are floor(2^(124 + bit_length(5^i)) / 5^i) + 1.
    const STRIDE: u32 = 26;
    const POW5: [u64; 26] = [
        1,
        5,
        25,
        125,
        625,
        3125,
        15625,
        78125,
        390625,
        1953125,
        9765625,
        48828125,
        244140625,
        1220703125,
        6103515625,
        30517578125,
        152587890625,
        762939453125,
        3814697265625,
        19073486328125,
        95367431640625,
        476837158203125,
        2384185791015625,
        11920928955078125,
        59604644775390625,
        298023223876953125,
    ];
    const POSITIVE: [u128; 13] = [
        0x10000000000000000000000000000000,
        0x14adf4b7320334b90000000000000000,
        0x1aba4714957d300d0e549208b31adb10,
        0x1145b7e285bf98f56dc6ad264d8f0866,
        0x1652efdc6018a1fceb1dbd923d8596ca,
        0x1cda62055b2d9d83b4c1b80b22ae923c,
        0x12a5568b9f52f4165bb28b4e8f7e4c30,
        0x1819651531f9e78ff08aed437682d4fb,
        0x1f25c186a6f04c28b4ee134ad99bf150,
        0x1420eb449c8842e616499ecb70c25f03,
        0x1a03fde214caf08585a56ead360865b0,
        0x10cfeb353a97dad8093db1d57999890b,
        0x15baaf44fa52673ecf38bb735e3f36ac,
    ];
    const INVERSE: [u128; 13] = [
        0x20000000000000000000000000000001,
        0x18c240c4aecb13bb52a6c95fc0655034,
        0x1327fc58da0f6ff57ca8d50071dfc806,
        0x1da48ce468e7c7026520247d3556476e,
        0x16ef5b40c2fc77796139cdd76802e6e9,
        0x11bebdf578b2f391f951a7ff43de8c79,
        0x1b758d848fac54b07be8bee8d6e957e8,
        0x153eda614071a3b78bd3f9e999a423ea,
        0x10701bd527b4978c0848f973cb3ee3ce,
        0x196fbb9bb44db44d153285ebb9efbfa2,
        0x13ae3591f5b4d936adeee7f86c07b696,
        0x1e74404f3daada914d686a4eaf182222,
        0x17900ea4fda7c25798c0a106e09ebd9f,
    ];
    const POSITIVE_CORRECTIONS: [u32; 21] = [
        0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x40000000, 0x59695995, 0x55545555,
        0x56555515, 0x41150504, 0x40555410, 0x44555145, 0x44504540, 0x45555550, 0x40004000,
        0x96440440, 0x55565565, 0x54454045, 0x40154151, 0x55559155, 0x51405555, 0x00000105,
    ];
    const INVERSE_CORRECTIONS: [u32; 19] = [
        0x54544554, 0x04055545, 0x10041000, 0x00400414, 0x40010000, 0x41155555, 0x00000454,
        0x00010044, 0x40000000, 0x44000041, 0x50454450, 0x55550054, 0x51655554, 0x40004000,
        0x01000001, 0x00010500, 0x51515411, 0x05555554, 0x00000000,
    ];
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(f: f64, fmt: FloatFormat) -> Option<String> {
        let mut buffer = [0; FBUF];
        let bytes = format(f, fmt, &mut buffer)?;
        Some(core::str::from_utf8(bytes).unwrap().to_owned())
    }

    fn fx(f: f64, d: i32, compact: bool) -> Option<String> {
        text(
            f,
            FloatFormat::Fixed {
                decimals: d,
                compact,
            },
        )
    }

    /// Expected values from `erlang:float_to_list(F, [short])` on OTP 27/29.
    #[test]
    fn short_matches_otp() {
        let cases: &[(f64, &str)] = &[
            (0.1, "0.1"),
            (1.5, "1.5"),
            (-0.0, "-0.0"),
            (0.0, "0.0"),
            (1.0, "1.0"),
            (1.0e20, "1.0e20"),
            (1.0e21, "1.0e21"),
            (1.0e15, "1.0e15"),
            (123456789.0, "123456789.0"),
            (1.0e-5, "1.0e-5"),
            (1.0e-4, "0.0001"),
            (0.001, "0.001"),
            (5.0e-324, "5.0e-324"),
            (1.7976931348623157e308, "1.7976931348623157e308"),
            (2.0e-7, "2.0e-7"),
            (100.0, "100.0"),
            (1.0e3, "1.0e3"),
            (1.5e9, "1.5e9"),
            (12345678901234567.0, "1.2345678901234568e16"),
            (123456789012345.0, "123456789012345.0"),
            (1234567890123456.0, "1234567890123456.0"),
            (9007199254740992.0, "9.007199254740992e15"),
            (4503599627370497.0, "4503599627370497.0"),
            (999999999999999.9, "999999999999999.9"),
            (12345.678, "12345.678"),
            (1.2345e-4, "1.2345e-4"),
            (0.0012345678, "0.0012345678"),
            (0.3, "0.3"),
            (2.0 / 3.0, "0.6666666666666666"),
            (-1.5e-5, "-1.5e-5"),
            (-123.25, "-123.25"),
            // Exact halfway ties on powers of two (ties-to-even, matching OTP ERTS Ryu):
            (2f64.powi(-25), "2.9802322387695312e-8"),
            (2f64.powi(-24), "5.960464477539063e-8"),
            (2f64.powi(-26), "1.4901161193847656e-8"),
            (2f64.powi(-23), "1.1920928955078125e-7"),
            (2f64.powi(-52), "2.220446049250313e-16"),
            (2f64.powi(-53), "1.1102230246251565e-16"),
            (f64::from_bits(1), "5.0e-324"),
            (
                f64::from_bits(0x0010_0000_0000_0000),
                "2.2250738585072014e-308",
            ),
            (2f64.powi(53), "9.007199254740992e15"),
            (2f64.powi(54), "1.8014398509481984e16"),
            (2f64.powi(55), "3.602879701896397e16"),
            (2f64.powi(60), "1.152921504606847e18"),
            (2f64.powi(100), "1.2676506002282294e30"),
            (2f64.powi(-100), "7.888609052210118e-31"),
            (1.0e23, "1.0e23"),
        ];
        for &(f, want) in cases {
            assert_eq!(
                text(f, FloatFormat::Short).as_deref(),
                Some(want),
                "short({f:e})"
            );
        }
    }

    #[test]
    fn checks_the_complete_size_before_compacting() {
        let mut buffer = [0; FBUF];
        let signed_fixed = FloatFormat::Fixed {
            decimals: 252,
            compact: false,
        };
        assert_eq!(format(-1.0, signed_fixed, &mut buffer).unwrap().len(), 255);
        let compact = FloatFormat::Fixed {
            decimals: 253,
            compact: true,
        };
        assert_eq!(format(-1.0, compact, &mut buffer), None);

        let max_scientific = FloatFormat::Scientific(247);
        let bytes = format(-1.0e100, max_scientific, &mut buffer).unwrap();
        assert_eq!(bytes.len(), 255);
        assert!(bytes.ends_with(b"e+100"));
        assert_eq!(
            format(-1.0e100, FloatFormat::Scientific(248), &mut buffer),
            None
        );
    }

    /// Expected values from `erlang:float_to_list(F, Opts)` on OTP 27/29.
    #[test]
    fn decimals_scientific_and_legacy_match_otp() {
        assert_eq!(fx(1.5, 2, false).unwrap(), "1.50");
        assert_eq!(fx(1.5, 0, false).unwrap(), "2");
        assert_eq!(fx(2.5, 0, false).unwrap(), "3");
        assert_eq!(fx(0.5, 0, false).unwrap(), "1");
        assert_eq!(fx(0.125, 2, false).unwrap(), "0.13");
        assert_eq!(fx(2.675, 2, false).unwrap(), "2.67");
        assert_eq!(fx(1.05, 1, false).unwrap(), "1.1");
        assert_eq!(fx(0.05, 1, false).unwrap(), "0.1");
        assert_eq!(fx(1.5, 4, true).unwrap(), "1.5");
        assert_eq!(fx(1.0, 4, true).unwrap(), "1.0");
        assert_eq!(fx(10.0, 3, true).unwrap(), "10.0");
        assert_eq!(fx(123.456, 1, true).unwrap(), "123.5");
        assert_eq!(fx(100.0, 0, true).unwrap(), "100");
        assert_eq!(fx(0.0, 0, true).unwrap(), "0");
        assert_eq!(fx(-0.0, 2, false).unwrap(), "-0.00");
        assert_eq!(fx(1.0e-10, 3, false).unwrap(), "0.000");
        assert_eq!(fx(-1.0e-10, 3, false).unwrap(), "-0.000");
        assert_eq!(fx(1.0e-10, 3, true).unwrap(), "0.0");
        assert_eq!(fx(1.0e20, 2, false).unwrap(), "100000000000000000000.00");
        assert_eq!(fx(1.0e20, 3, true).unwrap(), "100000000000000000000.0");
        assert_eq!(fx(9.2e18, 0, false).unwrap(), "9200000000000000000");
        assert_eq!(fx(-9.3e18, 0, false).unwrap(), "-9300000000000000000");
        // ERTS quirk: `compact` also eats the zeros of a point-less `%.0f` result.
        assert_eq!(fx(9.3e18, 0, true).unwrap(), "93");
        assert_eq!(fx(1.0e19, 1, false).unwrap(), "10000000000000000000.0");
        assert_eq!(
            fx(2f64.powi(-20), 19, false).unwrap(),
            "0.0000009536743164062"
        );
        assert_eq!(fx(1.5, 253, false).unwrap().len(), 255);
        assert_eq!(fx(1.5, 254, false), None);
        assert_eq!(fx(1.0e300, 3, false), None);
        assert_eq!(fx(1.5, -1, false), None);
        let sci = |f: f64, n: i32| text(f, FloatFormat::Scientific(n));
        assert_eq!(sci(1.5, 3).unwrap(), "1.500e+00");
        assert_eq!(sci(1.5, 0).unwrap(), "2e+00");
        assert_eq!(sci(0.000123, 2).unwrap(), "1.23e-04");
        assert_eq!(sci(2.5e-5, 20).unwrap(), "2.50000000000000011980e-05");
        assert_eq!(sci(1.0e100, 2).unwrap(), "1.00e+100");
        assert_eq!(sci(-1.5, 2).unwrap(), "-1.50e+00");
        assert_eq!(sci(0.0, 2).unwrap(), "0.00e+00");
        assert_eq!(sci(9.99, 1).unwrap(), "1.0e+01");
        assert_eq!(sci(1.5, -1).unwrap(), "1.500000e+00");
        assert_eq!(sci(1.5, 249).unwrap().len(), 255);
        assert_eq!(sci(1.5, 250), None);
        let legacy = |f: f64| text(f, FloatFormat::Legacy).unwrap();
        assert_eq!(legacy(1.5), "1.50000000000000000000e+00");
        assert_eq!(legacy(0.1), "1.00000000000000005551e-01");
        assert_eq!(legacy(-1.0e-300), "-1.00000000000000002506e-300");
    }
}
