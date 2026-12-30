use super::Arg;
use core::ffi::CStr;

#[derive(Default)]
struct Spec {
    left: bool,
    plus: bool,
    space: bool,
    alternate: bool,
    zero: bool,
    width: usize,
    precision: Option<usize>,
    conv: u8,
}

impl Spec {
    fn parse(mut format: &[u8]) -> Self {
        let mut spec = Self::default();
        format = &format[1..]; // "%"
        while let Some((&flag, rest)) = format.split_first() {
            match flag {
                b'-' => spec.left = true,
                b'+' => spec.plus = true,
                b' ' => spec.space = true,
                b'#' => spec.alternate = true,
                b'0' => spec.zero = true,
                b'\'' => {} // C locale, with no digit grouping.
                _ => break,
            }
            format = rest;
        }
        spec.width = take_number(&mut format);
        if let Some(tail) = format.strip_prefix(b".") {
            format = tail;
            spec.precision = Some(take_number(&mut format));
        }
        // The shared parser has already read the proper type from the VaList.
        spec.conv = *format.last().expect("printf conversion");
        spec
    }

    fn write(
        &self,
        out: &mut Vec<u8>,
        prefix: &[u8],
        digits: &[u8],
        leading_zeros: usize,
        zero_pad: bool,
    ) {
        let pad = self
            .width
            .saturating_sub(prefix.len() + digits.len() + leading_zeros);
        if !self.left && !zero_pad {
            repeat(out, b' ', pad);
        }
        out.extend_from_slice(prefix);
        repeat(out, b'0', leading_zeros + if zero_pad { pad } else { 0 });
        out.extend_from_slice(digits);
        if self.left {
            repeat(out, b' ', pad);
        }
    }

    fn sign(&self, negative: bool) -> &[u8] {
        if negative {
            b"-"
        } else if self.plus {
            b"+"
        } else if self.space {
            b" "
        } else {
            b""
        }
    }

    fn integer(&self, out: &mut Vec<u8>, value: u64, negative: bool) {
        let mut digits = match self.conv {
            b'x' => format!("{value:x}"),
            b'X' => format!("{value:X}"),
            b'o' => format!("{value:o}"),
            _ => value.to_string(),
        };
        if value == 0 && self.precision == Some(0) {
            digits.clear();
        }
        let mut zeros = self.precision.unwrap_or(0).saturating_sub(digits.len());
        let prefix = match self.conv {
            b'd' | b'i' => self.sign(negative),
            b'x' if self.alternate && value != 0 => b"0x",
            b'X' if self.alternate && value != 0 => b"0X",
            b'o' if self.alternate && !digits.starts_with('0') => {
                zeros = zeros.max(1);
                b""
            }
            _ => b"",
        };
        self.write(
            out,
            prefix,
            digits.as_bytes(),
            zeros,
            self.zero && !self.left && self.precision.is_none(),
        );
    }

    fn float(&self, out: &mut Vec<u8>, value: f64) {
        let sign = self.sign(value.is_sign_negative());
        let value = value.abs();
        let mut prefix = sign.to_vec();
        let mut digits = if value.is_nan() {
            "nan".to_owned()
        } else if value.is_infinite() {
            "inf".to_owned()
        } else {
            let precision = self.precision.unwrap_or(6);
            match self.conv.to_ascii_lowercase() {
                b'f' => with_dot(format!("{value:.precision$}"), self.alternate),
                b'e' => scientific(value, precision, self.alternate, false),
                b'g' => {
                    let significant = precision.max(1);
                    let scientific =
                        scientific(value, significant - 1, self.alternate, !self.alternate);
                    let exponent = scientific
                        .rsplit_once('e')
                        .and_then(|(_, exp)| exp.parse::<i32>().ok())
                        .expect("float exponent");
                    if exponent < -4
                        || usize::try_from(exponent).is_ok_and(|exp| exp >= significant)
                    {
                        scientific
                    } else {
                        let decimals = significant.saturating_add_signed(-(exponent as isize + 1));
                        let mut fixed = with_dot(format!("{value:.decimals$}"), self.alternate);
                        if !self.alternate {
                            trim_fraction(&mut fixed);
                        }
                        fixed
                    }
                }
                b'a' => {
                    prefix.extend_from_slice(if self.conv == b'A' { b"0X" } else { b"0x" });
                    hex_float(value, self.precision, self.alternate)
                }
                _ => unreachable!("float printf conversion"),
            }
        };
        if self.conv.is_ascii_uppercase() {
            digits.make_ascii_uppercase();
        }
        self.write(
            out,
            &prefix,
            digits.as_bytes(),
            0,
            self.zero && !self.left && value.is_finite(),
        );
    }
}

fn take_number(format: &mut &[u8]) -> usize {
    let mut number = 0usize;
    while let Some((&digit, rest)) = format.split_first() {
        if !digit.is_ascii_digit() {
            break;
        }
        number = number
            .saturating_mul(10)
            .saturating_add(usize::from(digit - b'0'));
        *format = rest;
    }
    number
}

fn repeat(out: &mut Vec<u8>, byte: u8, count: usize) {
    out.extend(core::iter::repeat_n(byte, count));
}

fn with_dot(mut mantissa: String, alternate: bool) -> String {
    if alternate && !mantissa.contains('.') {
        mantissa.push('.');
    }
    mantissa
}

fn trim_fraction(mantissa: &mut String) {
    if mantissa.contains('.') {
        let len = mantissa.trim_end_matches('0').trim_end_matches('.').len();
        mantissa.truncate(len);
    }
}

fn scientific(value: f64, precision: usize, alternate: bool, trim: bool) -> String {
    let rendered = format!("{value:.precision$e}");
    let (mantissa, exponent) = rendered.rsplit_once('e').expect("float exponent");
    let exponent: i32 = exponent.parse().expect("float exponent");
    let mut mantissa = with_dot(mantissa.to_owned(), alternate);
    if trim {
        trim_fraction(&mut mantissa);
    }
    format!("{mantissa}e{exponent:+03}")
}

fn hex_float(value: f64, precision: Option<usize>, alternate: bool) -> String {
    let bits = value.to_bits();
    let exponent = (bits >> 52) as i32;
    let fraction = bits & ((1 << 52) - 1);
    let significand = fraction | if exponent == 0 { 0 } else { 1 << 52 };
    let exponent = if value == 0.0 {
        0
    } else {
        exponent.max(1) - 1023
    };
    let digits = precision.unwrap_or(13).min(13);
    let shift = 52 - 4 * digits;
    let whole = if shift == 0 {
        significand
    } else {
        let keep = significand >> shift;
        let remainder = significand & ((1 << shift) - 1);
        let half = 1 << (shift - 1);
        keep + u64::from(remainder > half || (remainder == half && keep & 1 != 0))
    };
    let mut hex = format!("{whole:0width$x}", width = digits + 1);
    hex.insert(1, '.');
    if let Some(precision) = precision {
        hex.extend(core::iter::repeat_n('0', precision.saturating_sub(digits)));
        if precision == 0 && !alternate {
            hex.pop();
        }
    } else {
        trim_fraction(&mut hex);
        if alternate && !hex.contains('.') {
            hex.push('.');
        }
    }
    format!("{hex}p{exponent:+}")
}

pub(super) unsafe fn emit(out: &mut Vec<u8>, format: &[u8], arg: Arg) {
    let spec = Spec::parse(format);
    match arg {
        Arg::I32(v) if spec.conv == b'c' => spec.write(out, b"", &[v as u8], 0, false),
        Arg::I32(v) => spec.integer(out, u64::from(v.unsigned_abs()), v < 0),
        Arg::U32(v) => spec.integer(out, u64::from(v), false),
        Arg::I64(v) => spec.integer(out, v.unsigned_abs(), v < 0),
        Arg::U64(v) => spec.integer(out, v, false),
        Arg::F64(v) => spec.float(out, v),
        Arg::Ptr(v) if spec.conv == b's' => {
            // The caller supplied a matching C vararg.
            let bytes = if let Some(limit) = spec.precision {
                // C permits nonterminated strings when precision bounds the read.
                let ptr = v.cast::<u8>();
                let mut len = 0;
                while len < limit && ptr.add(len).read() != 0 {
                    len += 1;
                }
                core::slice::from_raw_parts(ptr, len)
            } else {
                CStr::from_ptr(v.cast()).to_bytes()
            };
            spec.write(out, b"", bytes, 0, false);
        }
        Arg::Ptr(v) if v.is_null() => spec.write(out, b"", b"(nil)", 0, false),
        Arg::Ptr(v) => {
            let digits = format!("{:x}", v.addr());
            spec.write(out, b"0x", digits.as_bytes(), 0, spec.zero && !spec.left);
        }
    }
}
