//! OTP 29 float formatting for `float_to_list/1,2` and `float_to_binary/1,2` (Track 11A).
//!
//! Byte-for-byte ERTS behaviour (`erts/emulator/beam/bif.c` `do_float_to_charbuf`):
//!
//! * `short`: the shortest round-trip digits (Ryu, here Rust's shortest formatter, which
//!   yields the same digits), laid out by OTP's modified Ryu `to_chars`
//!   (`erts/emulator/ryu/to_chars.h`): `"0.1"`, `"1.0e20"`, `"1.0e-5"`, `"123456789.0"`.
//! * `{decimals, N}` (+ `compact`): `sys_double_to_chars_fast`: for `|F| <= 2^53` and
//!   `N < 19` the fraction is `round((F - floor(F)) * 10^N)` in double precision (so
//!   `0.125` gives `"0.13"`, `2.675` gives `"2.67"`), otherwise C `"%.*f"` (exact,
//!   ties-to-even). `compact` strips trailing zeros (keeping one digit after the point).
//! * `{scientific, N}` and no option (`N = 20`): C `"%.*e"` (`"1.500e+00"`).
//!
//! Every result must fit ERTS's 256-byte buffer (255 characters), else `badarg`.

/// ERTS `fbuf` size: results of 256 bytes or more (with the NUL) are `badarg`.
const FBUF: usize = 256;

/// A parsed `float_to_list/2` option list.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatFormat {
    /// No `short` / `decimals` / `scientific` option: `"%.20e"`.
    Legacy,
    Short,
    /// `{decimals, N}` (the raw `int` ERTS sees) and the `compact` flag.
    Fixed {
        decimals: i32,
        compact: bool,
    },
    /// `{scientific, N}`.
    Scientific(i32),
}

/// Formats `f` as ERTS does; `None` means `badarg`.
pub fn format(f: f64, fmt: FloatFormat) -> Option<String> {
    let s = match fmt {
        FloatFormat::Short => return Some(short(f)),
        FloatFormat::Legacy => scientific(f, 20),
        FloatFormat::Scientific(n) => scientific(f, n),
        FloatFormat::Fixed { decimals, compact } => fixed(f, decimals, compact)?,
    };
    (s.len() < FBUF).then_some(s)
}

/// C `"%.*e"` with ERTS's precision quirk: the precision goes through `size_t` and back to
/// `int`, so a negative one means the C default (6).
fn scientific(f: f64, decimals: i32) -> String {
    let prec = if decimals < 0 { 6 } else { decimals as usize };
    if prec + 2 >= FBUF {
        // Cannot fit: any result this long is `badarg` anyway.
        return "0".repeat(FBUF);
    }
    let s = format!("{f:.prec$e}");
    let (m, e) = s.split_once('e').unwrap_or((&s, "0"));
    let (sign, digits) = match e.strip_prefix('-') {
        Some(d) => ('-', d),
        None => ('+', e),
    };
    format!("{m}e{sign}{digits:0>2}")
}

/// `sys_double_to_chars_fast`.
fn fixed(f: f64, decimals: i32, compact: bool) -> Option<String> {
    const POW10: [f64; 19] = [
        1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
        1e17, 1e18,
    ];
    const MAX_FLOAT: f64 = (1u64 << 53) as f64;
    if decimals < 0 {
        return None;
    }
    let neg = f.is_sign_negative();
    let af = f.abs();
    let decimals = decimals as usize;
    if af > MAX_FLOAT || decimals >= POW10.len() {
        // `snprintf("%.*f")`; at least `decimals + 2` characters.
        if decimals + 2 >= FBUF {
            return None;
        }
        let mut s = format!("{f:.decimals$}");
        if s.len() >= FBUF {
            return None;
        }
        if compact {
            strip_trailing_zeros(&mut s);
        }
        return Some(s);
    }
    let mut s = String::with_capacity(24 + decimals);
    if neg {
        s.push('-');
    }
    if decimals > 0 {
        let int_f = af.floor();
        let frac_f = ((af - int_f) * POW10[decimals]).round();
        let (mut int_part, mut frac_part) = (int_f as u64, frac_f as u64);
        if frac_f >= POW10[decimals] {
            int_part += 1;
            frac_part = 0;
        }
        s.push_str(&format!("{int_part}.{frac_part:0decimals$}"));
        if compact {
            strip_trailing_zeros(&mut s);
        }
    } else {
        // C `lround`: halves away from zero.
        s.push_str(&format!("{}", af.round() as u64));
    }
    Some(s)
}

/// ERTS `find_first_trailing_zero`: drops trailing `'0'`s, keeping one after a `'.'`
/// (and, as in ERTS, also eating zeros of a point-less integer such as `"%.0f"` output).
fn strip_trailing_zeros(s: &mut String) {
    let b = s.as_bytes();
    let mut end = b.len();
    while end > 0 && b[end - 1] == b'0' {
        end -= 1;
    }
    if end > 0 && b[end - 1] == b'.' {
        end += 1;
    }
    s.truncate(end);
}

/// Exact unsigned big integer (little-endian `u64` limbs) for IEEE-754 shortest-roundtrip
/// decimal conversion (Burger-Dybvig / Dragon4 with IEEE-754 ties-to-even, matching OTP ERTS Ryu).
#[derive(Clone)]
struct BigU {
    limbs: Vec<u64>,
}

impl BigU {
    fn from_u64(v: u64) -> Self {
        let limbs = if v == 0 { Vec::new() } else { vec![v] };
        BigU { limbs }
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn shl(&mut self, bits: u32) {
        if self.limbs.is_empty() || bits == 0 {
            return;
        }
        let words = (bits / 64) as usize;
        let rem = bits % 64;
        if rem != 0 {
            let mut carry = 0u64;
            for l in &mut self.limbs {
                let next = *l >> (64 - rem);
                *l = (*l << rem) | carry;
                carry = next;
            }
            if carry != 0 {
                self.limbs.push(carry);
            }
        }
        if words > 0 {
            self.limbs.splice(0..0, core::iter::repeat_n(0u64, words));
        }
    }

    fn mul_u64(&mut self, rhs: u64) {
        if self.limbs.is_empty() || rhs == 1 {
            return;
        }
        if rhs == 0 {
            self.limbs.clear();
            return;
        }
        let mut carry = 0u128;
        let r = rhs as u128;
        for l in &mut self.limbs {
            let prod = (*l as u128) * r + carry;
            *l = prod as u64;
            carry = prod >> 64;
        }
        if carry != 0 {
            self.limbs.push(carry as u64);
        }
    }

    fn mul_pow10(&mut self, mut exp: u32) {
        // 10^19 fits in a u64.
        const POW10: [u64; 20] = [
            1,
            10,
            100,
            1_000,
            10_000,
            100_000,
            1_000_000,
            10_000_000,
            100_000_000,
            1_000_000_000,
            10_000_000_000,
            100_000_000_000,
            1_000_000_000_000,
            10_000_000_000_000,
            100_000_000_000_000,
            1_000_000_000_000_000,
            10_000_000_000_000_000,
            100_000_000_000_000_000,
            1_000_000_000_000_000_000,
            10_000_000_000_000_000_000,
        ];
        while exp >= 19 {
            self.mul_u64(POW10[19]);
            exp -= 19;
        }
        if exp > 0 {
            self.mul_u64(POW10[exp as usize]);
        }
    }

    fn add_ref(&self, rhs: &BigU) -> BigU {
        let n = self.limbs.len().max(rhs.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let a = self.limbs.get(i).copied().unwrap_or(0) as u128;
            let b = rhs.limbs.get(i).copied().unwrap_or(0) as u128;
            let sum = a + b + carry;
            out.push(sum as u64);
            carry = sum >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        BigU { limbs: out }
    }

    fn sub_assign(&mut self, rhs: &BigU) {
        let mut borrow = 0u128;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as u128;
            let b = rhs.limbs.get(i).copied().unwrap_or(0) as u128 + borrow;
            if a >= b {
                self.limbs[i] = (a - b) as u64;
                borrow = 0;
            } else {
                self.limbs[i] = ((1u128 << 64) + a - b) as u64;
                borrow = 1;
            }
        }
        self.trim();
    }

    fn cmp_ref(&self, rhs: &BigU) -> core::cmp::Ordering {
        self.limbs.len().cmp(&rhs.limbs.len()).then_with(|| {
            for i in (0..self.limbs.len()).rev() {
                let o = self.limbs[i].cmp(&rhs.limbs[i]);
                if o != core::cmp::Ordering::Equal {
                    return o;
                }
            }
            core::cmp::Ordering::Equal
        })
    }

    /// Computes `(q, self % rhs)` where `0 <= q <= 9`, mutating `self` to the remainder.
    fn div_rem_digit(&mut self, rhs: &BigU) -> u8 {
        let mut q = 0u8;
        while self.cmp_ref(rhs) != core::cmp::Ordering::Less {
            self.sub_assign(rhs);
            q += 1;
        }
        q
    }
}

/// Computes the exact IEEE-754 shortest round-trip decimal digits and scientific exponent
/// `(digits, sci_exp)` for a positive finite `f64`, breaking exact halfway ties to even
/// (matching OTP ERTS `erts/emulator/ryu/d2s.c` bit-for-bit).
fn shortest_decimal_ties_to_even(f: f64) -> (String, i32) {
    use core::cmp::Ordering;
    let bits = f.to_bits();
    let exp_bits = ((bits >> 52) & 0x7FF) as i32;
    let frac_bits = bits & ((1u64 << 52) - 1);
    let (m, e, lower_half) = if exp_bits == 0 {
        (frac_bits, -1074, false)
    } else {
        (
            (1u64 << 52) | frac_bits,
            exp_bits - 1075,
            frac_bits == 0 && exp_bits > 1,
        )
    };
    let even = (m & 1) == 0;

    let (mut r, mut s, mut m_plus, mut m_minus) = if e >= 0 {
        let eu = e as u32;
        if !lower_half {
            let mut r = BigU::from_u64(m);
            r.shl(eu + 1);
            let s = BigU::from_u64(2);
            let mut mp = BigU::from_u64(1);
            mp.shl(eu);
            let mm = mp.clone();
            (r, s, mp, mm)
        } else {
            let mut r = BigU::from_u64(m);
            r.shl(eu + 2);
            let s = BigU::from_u64(4);
            let mut mp = BigU::from_u64(1);
            mp.shl(eu + 1);
            let mut mm = BigU::from_u64(1);
            mm.shl(eu);
            (r, s, mp, mm)
        }
    } else {
        let neg_e = (-e) as u32;
        if !lower_half {
            let r = BigU::from_u64(m * 2);
            let mut s = BigU::from_u64(1);
            s.shl(neg_e + 1);
            (r, s, BigU::from_u64(1), BigU::from_u64(1))
        } else {
            let r = BigU::from_u64(m * 4);
            let mut s = BigU::from_u64(1);
            s.shl(neg_e + 2);
            (r, s, BigU::from_u64(2), BigU::from_u64(1))
        }
    };

    // Estimate k = floor(log10(f)) + 1, then adjust with exact integer comparisons.
    let mut k = (f.log10().ceil() as i32) - 1;
    if k > 0 {
        s.mul_pow10(k as u32);
    } else if k < 0 {
        let p = (-k) as u32;
        r.mul_pow10(p);
        m_plus.mul_pow10(p);
        m_minus.mul_pow10(p);
    }

    loop {
        let rp = r.add_ref(&m_plus);
        let cmp = rp.cmp_ref(&s);
        let too_big = if even {
            cmp != Ordering::Less
        } else {
            cmp == Ordering::Greater
        };
        if !too_big {
            break;
        }
        s.mul_u64(10);
        k += 1;
    }
    loop {
        let mut rp10 = r.add_ref(&m_plus);
        rp10.mul_u64(10);
        let cmp = rp10.cmp_ref(&s);
        let too_small = if even {
            cmp == Ordering::Less
        } else {
            cmp != Ordering::Greater
        };
        if !too_small {
            break;
        }
        r.mul_u64(10);
        m_plus.mul_u64(10);
        m_minus.mul_u64(10);
        k -= 1;
    }

    let mut digits = String::with_capacity(20);
    loop {
        r.mul_u64(10);
        m_plus.mul_u64(10);
        m_minus.mul_u64(10);
        let q = r.div_rem_digit(&s);
        let low = {
            let cmp = r.cmp_ref(&m_minus);
            if even {
                cmp != Ordering::Greater
            } else {
                cmp == Ordering::Less
            }
        };
        let high = {
            let rp = r.add_ref(&m_plus);
            let cmp = rp.cmp_ref(&s);
            if even {
                cmp != Ordering::Less
            } else {
                cmp == Ordering::Greater
            }
        };
        match (low, high) {
            (false, false) => digits.push((b'0' + q) as char),
            (true, false) => {
                digits.push((b'0' + q) as char);
                break;
            }
            (false, true) => {
                digits.push((b'0' + q + 1) as char);
                break;
            }
            (true, true) => {
                let mut r2 = r.clone();
                r2.shl(1);
                let chosen = match r2.cmp_ref(&s) {
                    Ordering::Less => q,
                    Ordering::Greater => q + 1,
                    // Exact halfway tie: round to even digit (IEEE-754 / OTP ERTS Ryu).
                    Ordering::Equal => {
                        if (q & 1) == 0 {
                            q
                        } else {
                            q + 1
                        }
                    }
                };
                digits.push((b'0' + chosen) as char);
                break;
            }
        }
    }

    (digits, k - 1)
}

/// `float_to_list(F, [short])`.
pub fn short(f: f64) -> String {
    if f == 0.0 {
        return if f.is_sign_negative() { "-0.0" } else { "0.0" }.to_owned();
    }
    let (digits, sci_exp) = shortest_decimal_ties_to_even(f.abs());
    let olength = digits.len() as i32;
    let ryu_exp = sci_exp - (olength - 1);
    let output: u64 = digits.parse().unwrap_or(0);
    let (lower, upper) = if olength == 1 {
        (-4, 2)
    } else if sci_exp >= 10 {
        (-(olength + 2), 2)
    } else {
        (-(olength + 2), 1)
    };
    let fixed = lower <= ryu_exp
        && ryu_exp <= upper
        && !((output >= 1 << 53 && ryu_exp == 0)
            || (output > (1u64 << 52) / 5 && ryu_exp == 1)
            || (output > (1u64 << 51) / 25 && ryu_exp == 2));
    let mut s = String::with_capacity(26);
    if f.is_sign_negative() {
        s.push('-');
    }
    if fixed {
        let whole = olength + ryu_exp;
        if ryu_exp >= 0 {
            s.push_str(&digits);
            s.extend(core::iter::repeat_n('0', ryu_exp as usize));
            s.push_str(".0");
        } else if whole > 0 {
            s.push_str(&digits[..whole as usize]);
            s.push('.');
            s.push_str(&digits[whole as usize..]);
        } else {
            s.push_str("0.");
            s.extend(core::iter::repeat_n('0', (-whole) as usize));
            s.push_str(&digits);
        }
    } else {
        s.push_str(&digits[..1]);
        s.push('.');
        if olength == 1 {
            s.push('0');
        } else {
            s.push_str(&digits[1..]);
        }
        s.push('e');
        s.push_str(&sci_exp.to_string());
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fx(f: f64, d: i32, compact: bool) -> Option<String> {
        format(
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
            (f64::from_bits(0x0010_0000_0000_0000), "2.2250738585072014e-308"),
            (2f64.powi(53), "9.007199254740992e15"),
            (2f64.powi(54), "1.8014398509481984e16"),
            (2f64.powi(55), "3.602879701896397e16"),
            (2f64.powi(60), "1.152921504606847e18"),
            (2f64.powi(100), "1.2676506002282294e30"),
            (2f64.powi(-100), "7.888609052210118e-31"),
            (1.0e23, "1.0e23"),
        ];
        for &(f, want) in cases {
            assert_eq!(short(f), want, "short({f:e})");
        }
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
        let sci = |f: f64, n: i32| format(f, FloatFormat::Scientific(n));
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
        let legacy = |f: f64| format(f, FloatFormat::Legacy).unwrap();
        assert_eq!(legacy(1.5), "1.50000000000000000000e+00");
        assert_eq!(legacy(0.1), "1.00000000000000005551e-01");
        assert_eq!(legacy(-1.0e-300), "-1.00000000000000002506e-300");
    }
}
