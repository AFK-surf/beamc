//! Arbitrary-precision integers (`HDR_BIGNUM_POS` / `HDR_BIGNUM_NEG`, little-endian `u64`
//! limbs) — arithmetic, division (Knuth D), two's-complement bitwise ops, shifts,
//! conversions and mixed int/float comparison.

use crate::heap::{self, TermAlloc};
use crate::term::Eterm;
use beamc_core::abi;
use core::cmp::Ordering;

/// Signed magnitude integer used for computation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Int {
    pub neg: bool,
    pub mag: Vec<u64>,
}

fn trim(v: &mut Vec<u64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

impl Int {
    pub fn zero() -> Self {
        Int {
            neg: false,
            mag: Vec::new(),
        }
    }
    pub fn from_i64(v: i64) -> Self {
        let mut mag = vec![v.unsigned_abs()];
        trim(&mut mag);
        Int { neg: v < 0, mag }
    }
    pub fn from_u128(v: u128, neg: bool) -> Self {
        let mut mag = vec![v as u64, (v >> 64) as u64];
        trim(&mut mag);
        let neg = neg && !mag.is_empty();
        Int { neg, mag }
    }
    pub fn from_term(t: Eterm) -> Option<Self> {
        if let Some(v) = t.as_small() {
            return Some(Self::from_i64(v));
        }
        if t.is_bignum() {
            return Some(Int {
                neg: t.subtag() == abi::HDR_BIGNUM_NEG,
                mag: t.payload().to_vec(),
            });
        }
        None
    }
    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    fn norm(mut self) -> Self {
        trim(&mut self.mag);
        if self.mag.is_empty() {
            self.neg = false;
        }
        self
    }
    pub fn to_term<A: TermAlloc + ?Sized>(&self, a: &mut A) -> Eterm {
        heap::make_bignum(a, self.neg, &self.mag)
    }
    /// Number of words `to_term` may allocate (0 when it fits in a small).
    pub fn heap_words(&self) -> usize {
        if self.mag.len() <= 1 {
            1 + 1
        } else {
            1 + self.mag.len()
        }
    }
    pub fn to_i64(&self) -> Option<i64> {
        match self.mag.len() {
            0 => Some(0),
            1 => {
                let m = self.mag[0];
                if self.neg {
                    if m <= 1u64 << 63 {
                        Some((m as i64).wrapping_neg())
                    } else {
                        None
                    }
                } else if m <= i64::MAX as u64 {
                    Some(m as i64)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    pub fn cmp_int(&self, o: &Int) -> Ordering {
        match (self.neg, o.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmp_mag(&self.mag, &o.mag),
            (true, true) => cmp_mag(&o.mag, &self.mag),
        }
    }
    pub fn negated(mut self) -> Self {
        if !self.mag.is_empty() {
            self.neg = !self.neg;
        }
        self
    }
    pub fn add(&self, o: &Int) -> Int {
        if self.neg == o.neg {
            return Int {
                neg: self.neg,
                mag: add_mag(&self.mag, &o.mag),
            }
            .norm();
        }
        match cmp_mag(&self.mag, &o.mag) {
            Ordering::Equal => Int::zero(),
            Ordering::Greater => Int {
                neg: self.neg,
                mag: sub_mag(&self.mag, &o.mag),
            }
            .norm(),
            Ordering::Less => Int {
                neg: o.neg,
                mag: sub_mag(&o.mag, &self.mag),
            }
            .norm(),
        }
    }
    pub fn sub(&self, o: &Int) -> Int {
        self.add(&o.clone().negated())
    }
    pub fn mul(&self, o: &Int) -> Int {
        Int {
            neg: self.neg != o.neg,
            mag: mul_mag(&self.mag, &o.mag),
        }
        .norm()
    }
    /// Truncating division (`div`) and remainder (`rem`, sign of dividend).
    pub fn divrem(&self, o: &Int) -> Option<(Int, Int)> {
        if o.is_zero() {
            return None;
        }
        let (q, r) = divrem_mag(&self.mag, &o.mag);
        Some((
            Int {
                neg: self.neg != o.neg,
                mag: q,
            }
            .norm(),
            Int {
                neg: self.neg,
                mag: r,
            }
            .norm(),
        ))
    }
    /// Two's complement limbs, sign-extended to `n` limbs.
    fn to_twos(&self, n: usize) -> Vec<u64> {
        let mut v = self.mag.clone();
        v.resize(n, 0);
        if self.neg {
            let mut carry = 1u64;
            for x in v.iter_mut() {
                let (s, c) = (!*x).overflowing_add(carry);
                *x = s;
                carry = c as u64;
            }
        }
        v
    }
    fn from_twos(mut v: Vec<u64>) -> Int {
        let neg = v.last().is_some_and(|&x| x >> 63 == 1);
        if neg {
            let mut carry = 1u64;
            for x in v.iter_mut() {
                let (s, c) = (!*x).overflowing_add(carry);
                *x = s;
                carry = c as u64;
            }
        }
        Int { neg, mag: v }.norm()
    }
    pub fn bitop(&self, o: &Int, op: u8) -> Int {
        let n = self.mag.len().max(o.mag.len()) + 1;
        let a = self.to_twos(n);
        let b = o.to_twos(n);
        let r = a
            .iter()
            .zip(b.iter())
            .map(|(x, y)| match op {
                b'&' => x & y,
                b'|' => x | y,
                _ => x ^ y,
            })
            .collect();
        Int::from_twos(r)
    }
    pub fn bnot(&self) -> Int {
        // bnot X = -X - 1
        self.clone().negated().sub(&Int::from_i64(1))
    }
    pub fn shl(&self, n: u64) -> Int {
        if self.is_zero() {
            return Int::zero();
        }
        let words = (n / 64) as usize;
        let bits = (n % 64) as u32;
        let mut v = vec![0u64; words];
        let mut carry = 0u64;
        for &x in &self.mag {
            v.push((x << bits) | carry);
            carry = if bits == 0 { 0 } else { x >> (64 - bits) };
        }
        v.push(carry);
        Int {
            neg: self.neg,
            mag: v,
        }
        .norm()
    }
    /// Arithmetic shift right (floor division by 2^n).
    pub fn shr(&self, n: u64) -> Int {
        let words = (n / 64) as usize;
        let bits = (n % 64) as u32;
        if words >= self.mag.len() {
            return if self.neg {
                Int::from_i64(-1)
            } else {
                Int::zero()
            };
        }
        let mut v: Vec<u64> = Vec::with_capacity(self.mag.len() - words);
        let src = &self.mag[words..];
        let mut lost = self.mag[..words].iter().any(|&x| x != 0);
        if bits != 0 && src[0] & ((1u64 << bits) - 1) != 0 {
            lost = true;
        }
        for i in 0..src.len() {
            let lo = if bits == 0 { src[i] } else { src[i] >> bits };
            let hi = if bits == 0 || i + 1 >= src.len() {
                0
            } else {
                src[i + 1] << (64 - bits)
            };
            v.push(lo | hi);
        }
        let r = Int {
            neg: self.neg,
            mag: v,
        }
        .norm();
        if self.neg && lost {
            r.sub(&Int::from_i64(1))
        } else {
            r
        }
    }
    pub fn to_f64(&self) -> Option<f64> {
        let mut f = 0f64;
        for &l in self.mag.iter().rev() {
            f = f * 18446744073709551616.0 + l as f64;
        }
        if !f.is_finite() {
            return None;
        }
        Some(if self.neg { -f } else { f })
    }
    /// Truncates a finite float toward zero.
    pub fn from_f64_trunc(f: f64) -> Int {
        let t = f.trunc();
        if t.abs() < 9.2e18 {
            return Int::from_i64(t as i64);
        }
        let bits = t.abs().to_bits();
        let exp = ((bits >> 52) & 0x7FF) as i64 - 1075;
        let mant = (bits & ((1u64 << 52) - 1)) | (1u64 << 52);
        let m = Int::from_i64(mant as i64);
        let r = if exp >= 0 {
            m.shl(exp as u64)
        } else {
            m.shr((-exp) as u64)
        };
        if t < 0.0 {
            r.negated()
        } else {
            r
        }
    }
    pub fn to_string_radix(&self, radix: u32) -> String {
        if self.is_zero() {
            return "0".into();
        }
        let digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
        // Largest power of radix fitting in u64.
        let mut chunk = radix as u64;
        let mut per = 1;
        while let Some(n) = chunk.checked_mul(radix as u64) {
            chunk = n;
            per += 1;
        }
        let mut mag = self.mag.clone();
        let mut parts = Vec::new();
        while !mag.is_empty() {
            let mut rem = 0u128;
            for x in mag.iter_mut().rev() {
                let cur = (rem << 64) | *x as u128;
                *x = (cur / chunk as u128) as u64;
                rem = cur % chunk as u128;
            }
            trim(&mut mag);
            parts.push(rem as u64);
        }
        let mut s = String::new();
        if self.neg {
            s.push('-');
        }
        for (i, p) in parts.iter().rev().enumerate() {
            let mut buf = Vec::new();
            let mut v = *p;
            while v > 0 {
                buf.push(digits[(v % radix as u64) as usize]);
                v /= radix as u64;
            }
            if i > 0 {
                while buf.len() < per {
                    buf.push(b'0');
                }
            }
            s.extend(buf.iter().rev().map(|&c| c as char));
        }
        s
    }
    pub fn parse(s: &str, radix: u32) -> Option<Int> {
        let (neg, body) = match s.as_bytes().first() {
            Some(b'-') => (true, &s[1..]),
            Some(b'+') => (false, &s[1..]),
            _ => (false, s),
        };
        if body.is_empty() {
            return None;
        }
        let mut acc = Int::zero();
        let r = Int::from_i64(radix as i64);
        for c in body.chars() {
            let d = c.to_digit(radix)?;
            acc = acc.mul(&r).add(&Int::from_i64(d as i64));
        }
        Some(if neg { acc.negated() } else { acc })
    }
}

fn cmp_mag(a: &[u64], b: &[u64]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ordering::Equal
}

fn add_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut r = Vec::with_capacity(a.len() + 1);
    let mut carry = 0u64;
    for i in 0..a.len() {
        let (s1, c1) = a[i].overflowing_add(if i < b.len() { b[i] } else { 0 });
        let (s2, c2) = s1.overflowing_add(carry);
        r.push(s2);
        carry = (c1 as u64) + (c2 as u64);
    }
    if carry > 0 {
        r.push(carry);
    }
    r
}

/// `a - b` with `a >= b`.
fn sub_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut r = Vec::with_capacity(a.len());
    let mut borrow = 0u64;
    for i in 0..a.len() {
        let (d1, b1) = a[i].overflowing_sub(if i < b.len() { b[i] } else { 0 });
        let (d2, b2) = d1.overflowing_sub(borrow);
        r.push(d2);
        borrow = (b1 as u64) + (b2 as u64);
    }
    trim(&mut r);
    r
}

fn mul_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut r = vec![0u64; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let t = x as u128 * y as u128 + r[i + j] as u128 + carry;
            r[i + j] = t as u64;
            carry = t >> 64;
        }
        let mut k = i + b.len();
        while carry > 0 {
            let t = r[k] as u128 + carry;
            r[k] = t as u64;
            carry = t >> 64;
            k += 1;
        }
    }
    trim(&mut r);
    r
}

/// Knuth algorithm D. Returns (quotient, remainder) magnitudes.
fn divrem_mag(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if cmp_mag(a, b) == Ordering::Less {
        return (Vec::new(), a.to_vec());
    }
    if b.len() == 1 {
        let d = b[0] as u128;
        let mut q = vec![0u64; a.len()];
        let mut rem = 0u128;
        for i in (0..a.len()).rev() {
            let cur = (rem << 64) | a[i] as u128;
            q[i] = (cur / d) as u64;
            rem = cur % d;
        }
        trim(&mut q);
        let mut r = vec![rem as u64];
        trim(&mut r);
        return (q, r);
    }
    let s = b[b.len() - 1].leading_zeros();
    let shl = |v: &[u64], extra: bool| -> Vec<u64> {
        let mut out = Vec::with_capacity(v.len() + 1);
        let mut carry = 0u64;
        for &x in v {
            out.push(if s == 0 { x } else { (x << s) | carry });
            carry = if s == 0 { 0 } else { x >> (64 - s) };
        }
        if extra {
            out.push(carry);
        }
        out
    };
    let v = shl(b, false);
    let mut u = shl(a, true);
    let n = v.len();
    let m = a.len() - n;
    let mut q = vec![0u64; m + 1];
    let base: u128 = 1 << 64;
    for j in (0..=m).rev() {
        let num = ((u[j + n] as u128) << 64) | u[j + n - 1] as u128;
        let mut qhat = num / v[n - 1] as u128;
        let mut rhat = num % v[n - 1] as u128;
        while qhat >= base || qhat * v[n - 2] as u128 > ((rhat << 64) | u[j + n - 2] as u128) {
            qhat -= 1;
            rhat += v[n - 1] as u128;
            if rhat >= base {
                break;
            }
        }
        // Multiply and subtract.
        let mut borrow: i128 = 0;
        let mut carry: u128 = 0;
        for i in 0..n {
            let p = qhat * v[i] as u128 + carry;
            carry = p >> 64;
            let t = u[i + j] as i128 - borrow - (p as u64) as i128;
            u[i + j] = t as u64;
            borrow = if t < 0 { 1 } else { 0 };
        }
        let t = u[j + n] as i128 - borrow - carry as i128;
        u[j + n] = t as u64;
        if t < 0 {
            qhat -= 1;
            let mut c = 0u128;
            for i in 0..n {
                let s2 = u[i + j] as u128 + v[i] as u128 + c;
                u[i + j] = s2 as u64;
                c = s2 >> 64;
            }
            u[j + n] = u[j + n].wrapping_add(c as u64);
        }
        q[j] = qhat as u64;
    }
    trim(&mut q);
    // Unnormalize remainder.
    let mut r = vec![0u64; n];
    for i in 0..n {
        r[i] = if s == 0 {
            u[i]
        } else {
            (u[i] >> s) | (u[i + 1] << (64 - s))
        };
    }
    trim(&mut r);
    (q, r)
}

// ------------------------------------------------------------------------------------------
// Term-level helpers
// ------------------------------------------------------------------------------------------

pub fn cmp_int_terms(a: Eterm, b: Eterm) -> Ordering {
    match (Int::from_term(a), Int::from_term(b)) {
        (Some(x), Some(y)) => x.cmp_int(&y),
        _ => Ordering::Equal,
    }
}

/// Exact comparison of an integer term with a float.
pub fn cmp_int_float(i: Eterm, f: f64) -> Ordering {
    if let Some(v) = i.as_small() {
        if v.unsigned_abs() <= 1 << 53 {
            return (v as f64).partial_cmp(&f).unwrap_or(Ordering::Equal);
        }
    }
    let Some(x) = Int::from_term(i) else {
        return Ordering::Equal;
    };
    let t = Int::from_f64_trunc(f);
    match x.cmp_int(&t) {
        Ordering::Equal => {
            let frac = f - f.trunc();
            if frac > 0.0 {
                Ordering::Less
            } else if frac < 0.0 {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        }
        o => o,
    }
}

pub fn to_f64(t: Eterm) -> Option<f64> {
    if let Some(v) = t.as_small() {
        return Some(v as f64);
    }
    Int::from_term(t)?.to_f64()
}

pub fn to_string_radix(t: Eterm, radix: u32) -> String {
    Int::from_term(t)
        .map(|i| i.to_string_radix(radix))
        .unwrap_or_default()
}

/// Little-endian two's-complement bytes of integer `t`, `n` bytes long.
pub fn to_twos_complement_le(t: Eterm, n: usize) -> Vec<u8> {
    let i = Int::from_term(t).unwrap_or_else(Int::zero);
    let limbs = i.to_twos(n.div_ceil(8) + 1);
    let mut out = Vec::with_capacity(n);
    for l in limbs {
        out.extend_from_slice(&l.to_le_bytes());
    }
    out.truncate(n.max(8));
    out.resize(n.max(8), if i.neg { 0xFF } else { 0 });
    out
}

/// Builds an integer from `nbits` little-endian bytes (two's complement when `neg`).
pub fn from_twos_complement_le<A: TermAlloc + ?Sized>(
    a: &mut A,
    le: &[u8],
    nbits: u64,
    neg: bool,
) -> Eterm {
    let mut limbs = vec![0u64; le.len().div_ceil(8) + 1];
    for (i, &b) in le.iter().enumerate() {
        limbs[i / 8] |= (b as u64) << (8 * (i % 8));
    }
    // Mask to nbits.
    let full = (nbits / 64) as usize;
    let rem = nbits % 64;
    for (i, l) in limbs.iter_mut().enumerate() {
        if i > full || (i == full && rem == 0) {
            *l = 0;
        } else if i == full {
            *l &= (1u64 << rem) - 1;
        }
    }
    let v = if neg {
        // value = raw - 2^nbits
        let raw = Int {
            neg: false,
            mag: limbs,
        }
        .norm();
        raw.sub(&Int::from_i64(1).shl(nbits))
    } else {
        Int {
            neg: false,
            mag: limbs,
        }
        .norm()
    };
    v.to_term(a)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(s: &str) -> Int {
        Int::parse(s, 10).unwrap()
    }

    #[test]
    fn arithmetic_and_division() {
        let a = int("123456789012345678901234567890123456789");
        let b = int("-987654321098765432109876543210");
        assert_eq!(
            a.mul(&b).to_string_radix(10),
            "-121932631137021795226185032733744855963362292333223746380111126352690"
        );
        let (q, r) = a.divrem(&b).unwrap();
        assert_eq!(q.to_string_radix(10), "-124999998");
        assert_eq!(r.to_string_radix(10), "850308642085030864208626543209");
        assert_eq!(q.mul(&b).add(&r), a);
        assert_eq!(a.sub(&a), Int::zero());
        assert_eq!(int("-5").shr(1).to_i64(), Some(-3));
        assert_eq!(
            int("1").shl(100).to_string_radix(16),
            "10000000000000000000000000"
        );
        assert_eq!(int("-1").bitop(&int("255"), b'&').to_i64(), Some(255));
        assert_eq!(int("12").bnot().to_i64(), Some(-13));
    }

    #[test]
    fn knuth_division_random() {
        let mut seed = 0x1234_5678_9abc_def0u64;
        let mut rnd = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for _ in 0..500 {
            let la = (rnd() % 6 + 1) as usize;
            let lb = (rnd() % 4 + 1) as usize;
            let a = Int {
                neg: rnd() % 2 == 0,
                mag: (0..la).map(|_| rnd()).collect(),
            }
            .norm();
            let mut bm: Vec<u64> = (0..lb).map(|_| rnd() >> (rnd() % 64)).collect();
            if bm.iter().all(|&x| x == 0) {
                bm[0] = 1;
            }
            let b = Int {
                neg: rnd() % 2 == 0,
                mag: bm,
            }
            .norm();
            let (q, r) = a.divrem(&b).unwrap();
            assert_eq!(q.mul(&b).add(&r), a);
            assert_eq!(cmp_mag(&r.mag, &b.mag), Ordering::Less);
        }
    }

    #[test]
    fn float_comparison_exact() {
        let mut f = crate::heap::HeapFrag::new();
        let big = int("9007199254740993").to_term(&mut f); // 2^53 + 1
        assert_eq!(cmp_int_float(big, 9007199254740992.0), Ordering::Greater);
        assert_eq!(cmp_int_float(Eterm::small(3), 3.5), Ordering::Less);
        assert_eq!(cmp_int_float(Eterm::small(-3), -3.0), Ordering::Equal);
    }
}
