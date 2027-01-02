//! Arbitrary-precision integers (`HDR_BIGNUM_POS` / `HDR_BIGNUM_NEG`, little-endian `u64`
//! limbs) — arithmetic, division (Knuth D), two's-complement bitwise ops, shifts,
//! conversions and mixed int/float comparison.

mod soft_rt;
pub(crate) use soft_rt::{arithmetic, parse_binary, parse_list, to_binary, to_list, Conversion, Operation};

use crate::bif::{BifResult, Exc};
use crate::heap::{self, TermAlloc};
use crate::term::Eterm;
use beamc_core::abi;
use core::cmp::Ordering;
#[cfg(any(target_arch = "wasm32", test))]
use core::mem::MaybeUninit;

/// The most 64-bit limbs an integer may have: OTP's `BIG_ARITY_MAX` on 64-bit
/// (`erl_term.h`). An operation whose integer result needs more raises `system_limit`, as
/// `big_norm` (`big.c`) makes OTP do; `binary_to_term` raises `badarg` instead and a binary
/// match fails. No integer term with more limbs exists.
pub const BIG_ARITY_MAX: usize = (1 << 16) - 1;
// One limit for literals and runtime integers: the compiler refuses a larger literal
// (`beamc_core::beam::etf::MAX_BIG_BYTES`, AGENTS.md 1.7).
const _: () = assert!(BIG_ARITY_MAX == beamc_core::beam::etf::BIG_ARITY_MAX);

/// Whether a magnitude (high zero limbs allowed) fits in `BIG_ARITY_MAX` limbs.
pub fn fits(mag: &[u64]) -> bool {
    mag.get(BIG_ARITY_MAX..)
        .is_none_or(|high| high.iter().all(|&l| l == 0))
}

/// The integer of sign and magnitude, or `system_limit` when it has more than
/// `BIG_ARITY_MAX` limbs.
fn checked_bignum<A: TermAlloc + ?Sized>(a: &mut A, neg: bool, mag: &[u64]) -> BifResult {
    if fits(mag) {
        Ok(heap::make_bignum(a, neg, mag))
    } else {
        Err(Exc::system_limit())
    }
}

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
    /// `None` if `t` is no integer, or one that the scope has no room to copy, and ends.
    pub fn from_term(t: Eterm) -> Option<Self> {
        if let Some(v) = t.as_small() {
            return Some(Self::from_i64(v));
        }
        if t.is_bignum() && (t.arity() <= crate::scope::WIDE || crate::scope::has_room_for::<u64>(t.arity())) {
            crate::work::copy(t.arity());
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
    /// `to_term`, or `system_limit` when the integer has more than `BIG_ARITY_MAX` limbs.
    pub fn to_term_checked<A: TermAlloc + ?Sized>(&self, a: &mut A) -> BifResult {
        checked_bignum(a, self.neg, &self.mag)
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
        cmp_signed((self.neg, &self.mag), (o.neg, &o.mag))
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
        // (It has to be right: the smaller is taken from the larger.)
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
        let Some(words) = usize::try_from(n / 64).ok().filter(|w| *w < self.mag.len()) else {
            return if self.neg {
                Int::from_i64(-1)
            } else {
                Int::zero()
            };
        };
        let bits = (n % 64) as u32;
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
    /// The nearest float, ties to even, rounded once as OTP's `big_to_double` does
    /// (`erts/emulator/beam/big.c:2412-2529`); `None` when that is not finite (2^1024 or
    /// more after rounding).
    pub fn to_f64(&self) -> Option<f64> {
        use crate::float_round::{round, Width};
        let f = f64::from_bits(round(self.neg, &self.mag, 0, Width::F64));
        f.is_finite().then_some(f)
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
    pub fn to_string_radix(self, radix: u32) -> String {
        if self.is_zero() {
            return "0".into();
        }
        if !may_take(4 * self.mag.len(), self.mag.len()) {
            return "0".into();
        }
        let mut text = RadixText::new(self, radix);
        while text.row() {}
        text.finish().map_or("0".into(), |text| String::from_utf8(text).expect("ASCII digits"))
    }
    /// The integer of an optionally signed text of digits in `radix`, as OTP 29's
    /// `binary_to_integer/2` (`erlang:big_binary_to_int/2`, `erlang.erl`): after the sign and
    /// the leading zeros, more digits than [`text_size_exceeds`] allows is `system_limit`
    /// whatever they are, then a bad digit anywhere is `badarg`, then an integer of more than
    /// `BIG_ARITY_MAX` limbs is `system_limit` (rejected before computing when
    /// [`digits_exceed_limit`]; `to_term_checked` raises it for the few texts just past it).
    pub fn parse(s: &[u8], radix: u32) -> Result<Int, Exc> {
        let (neg, body) = match s.first() {
            Some(b'-') => (true, &s[1..]),
            Some(b'+') => (false, &s[1..]),
            _ => (false, s),
        };
        if body.is_empty() {
            return Err(Exc::badarg());
        }
        let Some(start) = body.iter().position(|&c| c != b'0') else {
            return Ok(Int::zero());
        };
        let digits = &body[start..];
        let size = digits.len() as u64;
        if text_size_exceeds(size, radix) {
            return Err(Exc::system_limit());
        }
        if !digits.iter().all(|&c| char::from(c).is_digit(radix)) {
            return Err(Exc::badarg());
        }
        if digits_exceed_limit(size, radix) {
            return Err(Exc::system_limit());
        }
        // Groups of `per` digits, each one multiply-add on the limbs in place.
        let (chunk, per) = radix_chunk(u64::from(radix));
        let mut mag = Vec::new();
        let first = match digits.len() % per {
            0 => per,
            n => n,
        };
        let mut rest = digits;
        let mut take = first;
        while !rest.is_empty() {
            let (group, tail) = rest.split_at(take);
            let mut value = 0u64;
            for &c in group {
                value = value * u64::from(radix) + u64::from(char::from(c).to_digit(radix).unwrap_or(0));
            }
            // Only the first group can be shorter than `per`, and it meets no limbs yet.
            let mut carry = u128::from(value);
            for limb in mag.iter_mut() {
                let v = u128::from(*limb) * u128::from(chunk) + carry;
                *limb = v as u64;
                carry = v >> 64;
            }
            if carry != 0 {
                mag.push(carry as u64);
            }
            rest = tail;
            take = per;
        }
        Ok(Int { neg, mag }.norm())
    }
}

/// OTP 29's limits on the size of an integer's text before it looks at the digits
/// (`erlang:big_binary_to_int/2`, `erlang.erl`): more than 4194304 digits after the sign and
/// the leading zeros (too many even in base 2), or more than 1262611 in a base of 10 or more,
/// is `system_limit` even when some are not digits.
pub(crate) fn text_size_exceeds(size: u64, radix: u32) -> bool {
    size > 4_194_304 || (radix >= 10 && size > 1_262_611)
}

/// How many digits of `radix` OTP 29 reads as a small before it parses the text as a bignum
/// (`digits_per_small/2`, `erlang.erl`, and `digits_per_small_lookup`, `big.c`, 64-bit).
pub(crate) fn digits_per_small(radix: u32) -> u64 {
    const DIGITS: [u8; 35] = [
        59, 37, 29, 25, 22, 21, 19, 18, 17, 17, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 13, 13, 12,
        12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11,
    ];
    u64::from(DIGITS[radix as usize - 2])
}

/// `floor(log2(radix) * 2^32)` for radix 2..=36.
const LOG2_RADIX_32: [u64; 35] = [
    4294967296, 6807362105, 8589934592, 9972605231, 11102329401, 12057497578, 12884901888,
    13614724211, 14267572527, 14858145664, 15397296697, 15893267570, 16352464874, 16779967337,
    17179869184, 17555519226, 17909691507, 18244709746, 18562539823, 18864859684, 19153112960,
    19428550662, 19692263993, 19945210462, 20188234866, 20422086317, 20647432170, 20864869498,
    21074934633, 21278111131, 21474836480, 21665507770, 21850486522, 22030102809, 22204658803,
];

/// Whether `n` significant digits in `radix` (the first non-zero) make an integer of more
/// than `BIG_ARITY_MAX` limbs whatever they are: it is at least `radix^(n - 1)`, which is at
/// least `2^(64 * BIG_ARITY_MAX)` when `(n - 1) * log2(radix)` is, with `log2(radix)` taken
/// from below in 32.32 fixed point. The bound is within one digit of exact: in base 10,
/// 1262593 digits always fit and 1262594 never do.
pub(crate) fn digits_exceed_limit(n: u64, radix: u32) -> bool {
    u128::from(n.saturating_sub(1)) * u128::from(LOG2_RADIX_32[radix as usize - 2])
        >= (64 * BIG_ARITY_MAX as u128) << 32
}

fn radix_chunk(radix: u64) -> (u64, usize) {
    let mut chunk = radix;
    let mut digits = 1;
    while let Some(next) = chunk.checked_mul(radix) {
        chunk = next;
        digits += 1;
    }
    (chunk, digits)
}

/// Compares two integers, each told by whether it is negative and its magnitude.
fn cmp_signed(a: (bool, &[u64]), b: (bool, &[u64])) -> Ordering {
    match (a.0, b.0) {
        (false, true) => Ordering::Greater,
        (true, false) => Ordering::Less,
        (false, false) => cmp_mag_counted(a.1, b.1),
        (true, true) => cmp_mag_counted(b.1, a.1),
    }
}

/// [`cmp_mag`] as work of the scope: where it ends, they differ (`term::cmp_walk`).
fn cmp_mag_counted(a: &[u64], b: &[u64]) -> Ordering {
    if a.len() == b.len() && !crate::scope::pass_wide(a.len()) {
        return Ordering::Less;
    }
    cmp_mag(a, b)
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
    let mut r = Vec::new();
    add_mag_into(&mut r, a, b);
    r
}

/// `a - b` with `a >= b`.
fn sub_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut r = Vec::new();
    sub_mag_into(&mut r, a, b);
    r
}

/// Whether the process may do `rounds` times `each` steps on limbs without giving up its turn: those of a
/// scope with a limit are charged for them (`scope::pass`), and do no more than take a tenth of a second,
/// for nothing ends them meanwhile. (The product can be more than a `usize` counts.)
fn may_take(rounds: usize, each: usize) -> bool {
    const MOST: u64 = 1 << 26;
    let steps = rounds as u64 * each as u64;
    steps <= 1 << 16 || crate::scope::pass(if steps > MOST { usize::MAX } else { steps as usize / 4 })
}

/// Whether the scope goes on with a calculation with numbers of `limbs` limbs in all: it goes through them, and
/// makes as many, or twice that where a buffer that is used again grows. (The result can be small, and then tells
/// nobody of the work.)
#[inline]
fn may_use(limbs: usize) -> bool {
    limbs <= crate::scope::WIDE || crate::scope::pass(limbs) && crate::scope::has_room_for::<[u64; 2]>(limbs)
}

/// The text of an integer in some radix, made a machine word of digits at a time from the last.
pub(crate) struct RadixText {
    neg: bool,
    mag: Vec<u64>,
    radix: u64,
    /// `radix` to the power of `per`, the most digits a word has room for.
    chunk: u64,
    per: usize,
    /// The digits so far in words of `per`, the last ones first.
    parts: Vec<u64>,
}

impl RadixText {
    pub(crate) fn new(int: Int, radix: u32) -> Self {
        let (chunk, per) = radix_chunk(u64::from(radix));
        Self { neg: int.neg, mag: int.mag, radix: u64::from(radix), chunk, per, parts: Vec::new() }
    }

    /// Limbs the next [`RadixText::row`] goes through.
    pub(crate) fn limbs(&self) -> usize {
        self.mag.len()
    }

    /// Takes the next digits off the integer; false when there are none.
    pub(crate) fn row(&mut self) -> bool {
        if self.mag.is_empty() {
            return false;
        }
        let mut rem = 0u128;
        for x in self.mag.iter_mut().rev() {
            let cur = (rem << 64) | *x as u128;
            *x = (cur / self.chunk as u128) as u64;
            rem = cur % self.chunk as u128;
        }
        trim(&mut self.mag);
        crate::scope::keep(&mut self.parts, rem as u64);
        true
    }

    /// The text, once there are no digits left.
    pub(crate) fn finish(self) -> Result<Vec<u8>, crate::term::Refused> {
        if self.parts.is_empty() {
            return Ok(b"0".to_vec());
        }
        let digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
        let mut text = crate::scope::Out::default();
        text.grow(self.parts.len() * self.per + 1);
        if self.neg {
            text.push(b'-');
        }
        let mut buf = [0; 64];
        for (i, &part) in self.parts.iter().rev().enumerate() {
            let (mut v, mut start) = (part, buf.len());
            while v > 0 || i > 0 && buf.len() - start < self.per {
                start -= 1;
                buf[start] = digits[(v % self.radix) as usize];
                v /= self.radix;
            }
            text.extend_from_slice(&buf[start..]);
        }
        text.into_vec()
    }
}

fn mul_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut r = Vec::new();
    if !may_take(a.len(), b.len()) {
        return r;
    }
    mul_mag_into(&mut r, a, b);
    r
}

/// Knuth algorithm D. Returns (quotient, remainder) magnitudes.
fn divrem_mag(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let (mut q, mut r) = (Vec::new(), Vec::new());
    let (mut u, mut v) = (Vec::new(), Vec::new());
    if !may_take(a.len().saturating_sub(b.len()), b.len()) {
        return (q, r);
    }
    divrem_mag_into(&mut q, Some(&mut r), &mut u, &mut v, a, b);
    (q, r)
}

// ------------------------------------------------------------------------------------------
// Magnitude kernels writing into caller-owned buffers (Track 9C): the term-level operations
// below run them on per-thread scratch vectors, so an arithmetic BIF on bignums allocates
// nothing but its result on the process heap. All outputs are trimmed (no zero top limb).
// ------------------------------------------------------------------------------------------

// Keep the native iterator kernels. Wasm writes directly into reserved slices.

/// `out = a + b`.
#[cfg(not(target_arch = "wasm32"))]
fn add_mag_into(out: &mut Vec<u64>, a: &[u64], b: &[u64]) {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    out.clear();
    out.reserve(a.len() + 1);
    let mut carry = false;
    out.extend(a[..b.len()].iter().zip(b).map(|(&x, &y)| {
        let (s1, c1) = x.overflowing_add(y);
        let (s2, c2) = s1.overflowing_add(carry as u64);
        carry = c1 | c2;
        s2
    }));
    out.extend(a[b.len()..].iter().map(|&x| {
        let (s, c) = x.overflowing_add(carry as u64);
        carry = c;
        s
    }));
    if carry {
        out.push(1);
    }
    trim(out);
}

/// `out = a + b`.
#[cfg(target_arch = "wasm32")]
fn add_mag_into(out: &mut Vec<u64>, a: &[u64], b: &[u64]) {
    WasmMagnitude::Add(a, b).write_vec(out);
}

#[cfg(any(target_arch = "wasm32", test))]
fn add_mag_into_slice(out: &mut [MaybeUninit<u64>], a: &[u64], b: &[u64]) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let (common, tail) = out[..a.len()].split_at_mut(b.len());
    let mut carry = 0;
    for ((slot, &x), &y) in common.iter_mut().zip(a).zip(b) {
        let sum = x.wrapping_add(y);
        let generate = u64::from(sum < x);
        let propagate = u64::from(sum == u64::MAX);
        slot.write(sum.wrapping_add(carry));
        carry = generate | (propagate & carry);
    }
    for (slot, &x) in tail.iter_mut().zip(&a[b.len()..]) {
        slot.write(x.wrapping_add(carry));
        carry &= u64::from(x == u64::MAX);
    }
    if carry != 0 {
        out[a.len()].write(carry);
    }
    a.len() + carry as usize
}

/// `out = a - b` with `a >= b`.
#[cfg(not(target_arch = "wasm32"))]
fn sub_mag_into(out: &mut Vec<u64>, a: &[u64], b: &[u64]) {
    debug_assert!(cmp_mag(a, b) != Ordering::Less);
    out.clear();
    out.reserve(a.len());
    let mut borrow = false;
    out.extend(a[..b.len()].iter().zip(b).map(|(&x, &y)| {
        let (d1, b1) = x.overflowing_sub(y);
        let (d2, b2) = d1.overflowing_sub(borrow as u64);
        borrow = b1 | b2;
        d2
    }));
    out.extend(a[b.len()..].iter().map(|&x| {
        let (d, b1) = x.overflowing_sub(borrow as u64);
        borrow = b1;
        d
    }));
    trim(out);
}

/// `out = a - b` with `a >= b`.
#[cfg(target_arch = "wasm32")]
fn sub_mag_into(out: &mut Vec<u64>, a: &[u64], b: &[u64]) {
    WasmMagnitude::Sub(a, b).write_vec(out);
}

#[cfg(any(target_arch = "wasm32", test))]
fn sub_mag_into_slice(out: &mut [MaybeUninit<u64>], a: &[u64], b: &[u64]) -> usize {
    debug_assert!(cmp_mag(a, b) != Ordering::Less);
    let (common, tail) = out[..a.len()].split_at_mut(b.len());
    let mut borrow = 0;
    for ((slot, &x), &y) in common.iter_mut().zip(a).zip(b) {
        let diff = x.wrapping_sub(y);
        let generate = u64::from(x < y);
        let propagate = u64::from(diff == 0);
        slot.write(diff.wrapping_sub(borrow));
        borrow = generate | (propagate & borrow);
    }
    for (slot, &x) in tail.iter_mut().zip(&a[b.len()..]) {
        slot.write(x.wrapping_sub(borrow));
        borrow &= u64::from(x == 0);
    }
    debug_assert_eq!(borrow, 0);
    a.len()
}

#[cfg(any(target_arch = "wasm32", test))]
#[inline(always)]
fn mul_u64_wide(a: u64, b: u64) -> (u64, u64) {
    let a0 = u64::from(a as u32);
    let a1 = a >> 32;
    let b0 = u64::from(b as u32);
    let b1 = b >> 32;
    let low = a0 * b0;
    let cross = a1 * b0 + (low >> 32);
    let middle = a0 * b1 + u64::from(cross as u32);
    let high = a1 * b1 + (cross >> 32) + (middle >> 32);
    ((middle << 32) | u64::from(low as u32), high)
}

/// `out = a * m` for one limb `m`.
#[cfg(not(target_arch = "wasm32"))]
fn mul_small_into(out: &mut Vec<u64>, a: &[u64], m: u64) {
    out.clear();
    if a.is_empty() || m == 0 {
        return;
    }
    out.reserve(a.len() + 1);
    let mut carry = 0u64;
    out.extend(a.iter().map(|&x| {
        let t = x as u128 * m as u128 + carry as u128;
        carry = (t >> 64) as u64;
        t as u64
    }));
    if carry != 0 {
        out.push(carry);
    }
    trim(out);
}

/// `out = a * m` for one limb `m`.
#[cfg(target_arch = "wasm32")]
fn mul_small_into(out: &mut Vec<u64>, a: &[u64], m: u64) {
    WasmMagnitude::MulSmall(a, m).write_vec(out);
}

#[cfg(any(target_arch = "wasm32", test))]
fn mul_small_into_slice(out: &mut [MaybeUninit<u64>], a: &[u64], m: u64) -> usize {
    if a.is_empty() || m == 0 {
        return 0;
    }
    let limbs = &mut out[..a.len()];
    let carry = if m <= u64::from(u32::MAX) {
        let mut carry = 0;
        let mut previous_high = 0;
        for (slot, &x) in limbs.iter_mut().zip(a) {
            let lo = u64::from(x as u32) * m;
            // Both summands together still fit in a u64 for a u32 multiplier.
            let lo_hi = (lo >> 32) + (x >> 32) * m;
            let low = u64::from(lo as u32) | (lo_hi << 32);
            let sum = low.wrapping_add(previous_high);
            let generate = u64::from(sum < low);
            let propagate = u64::from(sum == u64::MAX);
            slot.write(sum.wrapping_add(carry));
            carry = generate | (propagate & carry);
            previous_high = lo_hi >> 32;
        }
        previous_high + carry
    } else {
        let mut carry = 0;
        for (slot, &x) in limbs.iter_mut().zip(a) {
            let (lo, hi) = mul_u64_wide(x, m);
            let (sum, overflow) = lo.overflowing_add(carry);
            slot.write(sum);
            carry = hi + u64::from(overflow);
        }
        carry
    };
    if carry != 0 {
        out[a.len()].write(carry);
    }
    a.len() + usize::from(carry != 0)
}

/// `out = a * b` (schoolbook; one-limb operands take [`mul_small_into`]).
#[cfg(not(target_arch = "wasm32"))]
fn mul_mag_into(out: &mut Vec<u64>, a: &[u64], b: &[u64]) {
    if a.is_empty() || b.is_empty() {
        out.clear();
        return;
    }
    if b.len() == 1 {
        return mul_small_into(out, a, b[0]);
    }
    if a.len() == 1 {
        return mul_small_into(out, b, a[0]);
    }
    out.clear();
    out.resize(a.len() + b.len(), 0);
    for (i, &x) in a.iter().enumerate() {
        if x == 0 {
            continue;
        }
        let mut carry = 0u64;
        for (j, &y) in b.iter().enumerate() {
            let t = x as u128 * y as u128 + out[i + j] as u128 + carry as u128;
            out[i + j] = t as u64;
            carry = (t >> 64) as u64;
        }
        // Row `i` is the first to reach limb `i + b.len()`.
        out[i + b.len()] = carry;
    }
    trim(out);
}

#[cfg(target_arch = "wasm32")]
fn mul_mag_into(out: &mut Vec<u64>, a: &[u64], b: &[u64]) {
    WasmMagnitude::product(a, b).write_vec(out);
}

#[cfg(any(target_arch = "wasm32", test))]
enum WasmMagnitude<'a> {
    Add(&'a [u64], &'a [u64]),
    Sub(&'a [u64], &'a [u64]),
    MulSmall(&'a [u64], u64),
    Mul(&'a [u64], &'a [u64]),
}

#[cfg(any(target_arch = "wasm32", test))]
impl<'a> WasmMagnitude<'a> {
    fn product(a: &'a [u64], b: &'a [u64]) -> Self {
        match (a, b) {
            ([], _) | (_, []) => Self::MulSmall(&[], 0),
            (a, [m]) | ([m], a) => Self::MulSmall(a, *m),
            _ => Self::Mul(a, b),
        }
    }

    fn max_limbs(&self) -> usize {
        match *self {
            Self::Add(a, b) => a.len().max(b.len()) + 1,
            Self::Sub(a, _) => a.len(),
            Self::MulSmall(a, _) => a.len() + 1,
            Self::Mul(a, b) => a.len() + b.len(),
        }
    }

    // Returns the length of the initialized prefix, which can still end in zeros.
    fn write(&self, out: &mut [MaybeUninit<u64>]) -> usize {
        match *self {
            Self::Add(a, b) => add_mag_into_slice(out, a, b),
            Self::Sub(a, b) => sub_mag_into_slice(out, a, b),
            Self::MulSmall(a, m) => mul_small_into_slice(out, a, m),
            Self::Mul(a, b) => {
                let first_row = &mut out[..=b.len()];
                let written = mul_small_into_slice(first_row, b, a[0]);
                for slot in &mut first_row[written..] {
                    slot.write(0);
                }
                for (i, &x) in a.iter().enumerate().skip(1) {
                    if x == 0 {
                        // Earlier rows initialized the overlap. Only the new carry
                        // slot needs a write to extend the initialized prefix.
                        out[i + b.len()].write(0);
                        continue;
                    }
                    let mut carry = 0;
                    for (slot, &y) in out[i..i + b.len()].iter_mut().zip(b) {
                        let (lo, hi) = mul_u64_wide(x, y);
                        // SAFETY: row i - 1 initialized all limbs through i + b.len() - 1.
                        let (lo, c1) = lo.overflowing_add(unsafe { slot.assume_init() });
                        let (sum, c2) = lo.overflowing_add(carry);
                        slot.write(sum);
                        carry = hi + u64::from(c1) + u64::from(c2);
                    }
                    out[i + b.len()].write(carry);
                }
                a.len() + b.len()
            }
        }
    }

    fn write_vec(&self, out: &mut Vec<u64>) {
        out.clear();
        out.reserve(self.max_limbs());
        let len = self.write(out.spare_capacity_mut());
        // SAFETY: write initialized exactly the reported prefix of spare capacity.
        unsafe { out.set_len(len) };
        trim(out);
    }

    fn into_term(self, a: &mut (impl TermAlloc + ?Sized), neg: bool) -> BifResult {
        if let Some(mut slot) = a.reserve_bignum(self.max_limbs()) {
            let len = self.write(slot.limbs());
            // SAFETY: write initialized every limb in the reported prefix.
            let written =
                unsafe { &*(&slot.limbs()[..len] as *const [MaybeUninit<u64>] as *const [u64]) };
            if !fits(written) {
                // Dropping the unfinished slot leaves the heap unchanged.
                return Err(Exc::system_limit());
            }
            // SAFETY: write initialized every limb in the reported prefix.
            return Ok(unsafe { slot.finish(neg, len) });
        }
        with_scratch(|s| {
            self.write_vec(&mut s.r);
            checked_bignum(a, neg, &s.r)
        })
    }
}

/// `v = src << s` (`s < 64`), with one extra top limb when `extra`.
fn shl_into(v: &mut Vec<u64>, src: &[u64], s: u32, extra: bool) {
    v.clear();
    v.reserve(src.len() + 1);
    let top = src.last().copied().unwrap_or(0);
    if s == 0 {
        v.extend_from_slice(src);
        if extra {
            v.push(0);
        }
        return;
    }
    if let Some(&first) = src.first() {
        v.push(first << s);
        v.extend(src.windows(2).map(|w| (w[1] << s) | (w[0] >> (64 - s))));
    }
    if extra {
        v.push(top >> (64 - s));
    }
}

/// Knuth algorithm D: `q = a div b`, and `r = a rem b` when asked; `u`, `v` are scratch.
/// `b` must be non-zero.
fn divrem_mag_into(
    q: &mut Vec<u64>,
    r: Option<&mut Vec<u64>>,
    u: &mut Vec<u64>,
    v: &mut Vec<u64>,
    a: &[u64],
    b: &[u64],
) {
    debug_assert!(!b.is_empty());
    q.clear();
    if cmp_mag(a, b) == Ordering::Less {
        if let Some(r) = r {
            r.clear();
            r.extend_from_slice(a);
        }
        return;
    }
    if b.len() == 1 {
        let d = b[0] as u128;
        q.resize(a.len(), 0);
        let mut rem = 0u128;
        for i in (0..a.len()).rev() {
            let cur = (rem << 64) | a[i] as u128;
            q[i] = (cur / d) as u64;
            rem = cur % d;
        }
        trim(q);
        if let Some(r) = r {
            r.clear();
            if rem != 0 {
                r.push(rem as u64);
            }
        }
        return;
    }
    let s = b[b.len() - 1].leading_zeros();
    shl_into(v, b, s, false);
    shl_into(u, a, s, true);
    let n = v.len();
    let m = a.len() - n;
    q.resize(m + 1, 0);
    for j in (0..=m).rev() {
        let mut qhat = estimate_digit(u, v, j);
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
    trim(q);
    if let Some(r) = r {
        // Unnormalize the remainder.
        r.clear();
        r.extend((0..n).map(|i| {
            if s == 0 {
                u[i]
            } else {
                (u[i] >> s) | (u[i + 1] << (64 - s))
            }
        }));
        trim(r);
    }
}

fn estimate_digit(u: &[u64], v: &[u64], j: usize) -> u128 {
    let n = v.len();
    let base: u128 = 1 << 64;
    let num = (u128::from(u[j + n]) << 64) | u128::from(u[j + n - 1]);
    let divisor = u128::from(v[n - 1]);
    let mut qhat = num / divisor;
    let mut rhat = num % divisor;
    while qhat >= base || qhat * u128::from(v[n - 2]) > (rhat << 64 | u128::from(u[j + n - 2])) {
        qhat -= 1;
        rhat += divisor;
        if rhat >= base {
            break;
        }
    }
    qhat
}

fn bit_len(x: &[u64]) -> usize {
    match x.last() {
        Some(&t) => x.len() * 64 - t.leading_zeros() as usize,
        None => 0,
    }
}

/// Bits `k..k + 128` of `x` (zero above the top).
fn bits_from(x: &[u64], k: usize) -> u128 {
    let (i, sh) = (k / 64, (k % 64) as u32);
    let limb = |j: usize| x.get(j).copied().unwrap_or(0) as u128;
    let lo = limb(i) | (limb(i + 1) << 64);
    if sh == 0 {
        lo
    } else {
        (lo >> sh) | (limb(i + 2) << (128 - sh))
    }
}

/// `a div b` when the quotient is below 2^62 and `b` has at least two limbs: the quotient
/// is estimated from the top bits (off by at most a few units) and fixed against
/// `q * b <= a < (q + 1) * b` — one multiplication pass, no normalized copies of `a` and
/// `b` as in Knuth D (pidigits divides numbers of nearly equal size for one digit).
/// `None` = not applicable. `p`, `t` are scratch.
pub(crate) fn div_small_quotient(p: &mut Vec<u64>, t: &mut Vec<u64>, a: &[u64], b: &[u64]) -> Option<u64> {
    let (al, bl) = (bit_len(a), bit_len(b));
    if b.len() < 2 || al < bl {
        return (al < bl).then_some(0);
    }
    if al - bl > 61 {
        return None;
    }
    let k = bl - 64;
    let bt = (bits_from(b, k) as u64) as u128; // top 64 bits of b, >= 2^63
    let at = bits_from(a, k); // < 2^126
    let mut q = (at / bt) as u64;
    mul_small_into(p, b, q);
    while cmp_mag(p, a) == Ordering::Greater {
        sub_mag_into(t, p, b);
        core::mem::swap(p, t);
        q -= 1;
    }
    loop {
        add_mag_into(t, p, b);
        if cmp_mag(t, a) == Ordering::Greater {
            return Some(q);
        }
        core::mem::swap(p, t);
        q += 1;
    }
}

// ------------------------------------------------------------------------------------------
// Zero-copy term arithmetic (Track 9C)
// ------------------------------------------------------------------------------------------

/// Sign and borrowed magnitude of an integer term (a small is held inline). Valid while
/// the term is (no GC in between, which BIFs never run).
#[derive(Clone, Copy)]
struct IntRef {
    neg: bool,
    small: u64,
    big: &'static [u64],
}

impl IntRef {
    #[inline]
    fn of(t: Eterm) -> Option<IntRef> {
        if let Some(v) = t.as_small() {
            return Some(IntRef {
                neg: v < 0,
                small: v.unsigned_abs(),
                big: &[],
            });
        }
        if t.is_bignum() {
            return Some(IntRef {
                neg: t.subtag() == abi::HDR_BIGNUM_NEG,
                small: 0,
                big: t.payload(),
            });
        }
        None
    }

    #[inline]
    fn mag(&self) -> &[u64] {
        if !self.big.is_empty() {
            self.big
        } else if self.small == 0 {
            &[]
        } else {
            core::slice::from_ref(&self.small)
        }
    }
}

#[derive(Default)]
pub(crate) struct Scratch {
    r: Vec<u64>,
    q: Vec<u64>,
    u: Vec<u64>,
    v: Vec<u64>,
}

thread_local! {
    static SCRATCH: core::cell::RefCell<Scratch> = core::cell::RefCell::new(Scratch::default());
}

/// A scope borrows the worker slot, never its cached allocations.
pub(crate) fn swap_scratch(mut scratch: Scratch) -> Scratch {
    SCRATCH.with(|s| {
        if let Ok(mut idle) = s.try_borrow_mut() {
            std::mem::swap(&mut *idle, &mut scratch);
        }
    });
    scratch
}

/// Scratch buffers above this many limbs (8 MiB) are freed after use.
const SCRATCH_KEEP: usize = 1 << 20;

/// Runs `f` on this thread's scratch buffers (fresh ones when nested or during teardown).
fn with_scratch<R>(f: impl FnOnce(&mut Scratch) -> R) -> R {
    let mut f = Some(f);
    let r = SCRATCH.try_with(|c| {
        let mut guard = c.try_borrow_mut().ok()?;
        let s = &mut *guard;
        let r = (f.take().expect("unused"))(s);
        for b in [&mut s.r, &mut s.q, &mut s.u, &mut s.v] {
            if b.capacity() > SCRATCH_KEEP {
                *b = Vec::new();
            }
        }
        Some(r)
    });
    match r {
        Ok(Some(r)) => r,
        _ => (f.take().expect("unused"))(&mut Scratch::default()),
    }
}

/// `x + y` (`x - y` with `sub`) of two integer terms; `badarith` if either is not an integer,
/// `system_limit` past `BIG_ARITY_MAX` limbs.
pub fn add_terms<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm, sub: bool) -> BifResult {
    let (xr, mut yr) = (int_ref(x)?, int_ref(y)?);
    let words = xr.mag().len().max(yr.mag().len());
    if !may_use(words) {
        return Err(Exc::system_limit());
    }
    crate::work::after_pass(words, crate::work::ELEMENTS, words > crate::scope::WIDE);
    yr.neg ^= sub;
    #[cfg(target_arch = "wasm32")]
    {
        let (xa, ya) = (xr.mag(), yr.mag());
        let (op, neg) = if xr.neg == yr.neg {
            (WasmMagnitude::Add(xa, ya), xr.neg)
        } else {
            match cmp_mag(xa, ya) {
                Ordering::Equal => return Ok(Eterm::small(0)),
                Ordering::Greater => (WasmMagnitude::Sub(xa, ya), xr.neg),
                Ordering::Less => (WasmMagnitude::Sub(ya, xa), yr.neg),
            }
        };
        op.into_term(a, neg)
    }
    #[cfg(not(target_arch = "wasm32"))]
    with_scratch(|s| {
        let (xa, ya) = (xr.mag(), yr.mag());
        let neg = if xr.neg == yr.neg {
            add_mag_into(&mut s.r, xa, ya);
            xr.neg
        } else {
            match cmp_mag(xa, ya) {
                Ordering::Equal => return Ok(Eterm::small(0)),
                Ordering::Greater => {
                    sub_mag_into(&mut s.r, xa, ya);
                    xr.neg
                }
                Ordering::Less => {
                    sub_mag_into(&mut s.r, ya, xa);
                    yr.neg
                }
            }
        };
        checked_bignum(a, neg, &s.r)
    })
}

fn int_ref(t: Eterm) -> Result<IntRef, Exc> {
    IntRef::of(t).ok_or_else(Exc::badarith)
}

/// An integer taken apart to calculate with, which goes through all of it: `badarith` if it is none,
/// `system_limit` where the scope ends.
pub(crate) fn operand(t: Eterm) -> Result<Int, Exc> {
    if t.is_bignum() && !may_use(t.arity()) {
        return Err(Exc::system_limit());
    }
    Int::from_term(t).ok_or_else(Exc::badarith)
}

/// Extracts an integer term as `i128` without allocation when it fits in `[i128::MIN, i128::MAX]`
/// (all small ints, all 1-limb bignums, and 2-limb bignums within `i128` range).
#[inline]
pub fn term_to_i128(t: Eterm) -> Option<i128> {
    if let Some(v) = t.as_small() {
        return Some(v as i128);
    }
    if !t.is_bignum() {
        return None;
    }
    let neg = t.subtag() == abi::HDR_BIGNUM_NEG;
    let mag = t.payload();
    let u = match mag.len() {
        0 => 0u128,
        1 => mag[0] as u128,
        2 => (mag[0] as u128) | ((mag[1] as u128) << 64),
        _ => return None,
    };
    if neg {
        if u <= (1u128 << 127) {
            Some((u as i128).wrapping_neg())
        } else {
            None
        }
    } else if u <= i128::MAX as u128 {
        Some(u as i128)
    } else {
        None
    }
}

/// Bitwise `band` (`b'&'`), `bor` (`b'|'`), or `bxor` (`b'^'`) of two integer terms;
/// `badarith` if either is not an integer, `system_limit` past `BIG_ARITY_MAX` limbs.
///
/// Fast path: any pair fitting in `i128` (small ints, 1-limb bignums, and 2-limb bignums
/// in `[i128::MIN, i128::MAX]`) executes directly in two's-complement `i128` with zero
/// heap allocation. Because infinite sign-extension repeats bit 127 on both operands,
/// `xi & yi`, `xi | yi`, and `xi ^ yi` are exact for all `i128` values with no overflow.
#[inline]
pub fn bitop_terms<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm, op: u8) -> BifResult {
    if let (Some(xi), Some(yi)) = (term_to_i128(x), term_to_i128(y)) {
        let r = match op {
            b'&' => xi & yi,
            b'|' => xi | yi,
            _ => xi ^ yi,
        };
        return Ok(heap::make_int_i128(a, r));
    }
    let (xr, yr) = (int_ref(x)?, int_ref(y)?);
    let (xa, ya) = (xr.mag(), yr.mag());
    let n = xa.len().max(ya.len()) + 1;
    if !may_use(n) {
        return Err(Exc::system_limit());
    }
    crate::work::after_pass(n, crate::work::ELEMENTS, n > crate::scope::WIDE);
    let of = |x, y| match op {
        b'&' => x & y,
        b'|' => x | y,
        _ => x ^ y,
    };
    let neg = of(u64::from(xr.neg), u64::from(yr.neg)) != 0;
    with_scratch(|s| {
        s.r.clear();
        s.r.extend(twos(neg, twos(xr.neg, limbs(xa)).zip(twos(yr.neg, limbs(ya))).map(|(x, y)| of(x, y))).take(n));
        trim(&mut s.r);
        checked_bignum(a, neg, &s.r)
    })
}

/// `mag`, and zeros without end.
fn limbs(mag: &[u64]) -> impl Iterator<Item = u64> + '_ {
    mag.iter().copied().chain(core::iter::repeat(0))
}

/// The two's complement of what has the magnitude `limbs`, the lowest first, if it is negative; and the
/// magnitude of what has the two's complement `limbs`.
fn twos(neg: bool, limbs: impl Iterator<Item = u64>) -> impl Iterator<Item = u64> {
    let (flip, mut carry) = (if neg { u64::MAX } else { 0 }, neg);
    limbs.map(move |limb| {
        let (sum, over) = (limb ^ flip).overflowing_add(u64::from(carry));
        carry = over;
        sum
    })
}

/// Bitwise `bnot` (`-x - 1`) of an integer term; `badarith` if not an integer,
/// `system_limit` past `BIG_ARITY_MAX` limbs.
#[inline]
pub fn bnot_term<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm) -> BifResult {
    if let Some(xi) = term_to_i128(x) {
        return Ok(heap::make_int_i128(a, !xi));
    }
    bitop_terms(a, x, Eterm::small(-1), b'^')
}

/// Zero-allocation fast path for shifting an `i128` integer by `n` bits (`n >= 0` left,
/// `n < 0` arithmetic floor right). Returns `None` if a left shift overflows `i128`.
#[inline]
pub fn shift_i128_fast<A: TermAlloc + ?Sized>(a: &mut A, xi: i128, n: i64) -> Option<Eterm> {
    if n >= 0 {
        if xi == 0 {
            return Some(Eterm::small(0));
        }
        if n < 128 {
            let s = n as u32;
            let shifted = xi.wrapping_shl(s);
            if shifted >> s == xi {
                return Some(heap::make_int_i128(a, shifted));
            }
        }
        None
    } else {
        let shift = n.unsigned_abs();
        if shift >= 127 {
            Some(Eterm::small(if xi < 0 { -1 } else { 0 }))
        } else {
            Some(heap::make_int_i128(a, xi >> (shift as u32)))
        }
    }
}

/// `x * y` of two integer terms; `badarith` if either is not an integer, `system_limit`
/// past `BIG_ARITY_MAX` limbs.
pub fn mul_terms<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    let (xr, yr) = (int_ref(x)?, int_ref(y)?);
    let (xa, ya) = (xr.mag(), yr.mag());
    if xa.is_empty() || ya.is_empty() {
        return Ok(Eterm::small(0));
    }
    if product_exceeds_limit(xa.len(), ya.len()) {
        return Err(Exc::system_limit());
    }
    let neg = xr.neg != yr.neg;
    // Fast stack paths for 1-limb and 2-limb operands (zero scratch TLS / Vec traffic).
    if xa.len() == 1 && ya.len() == 1 {
        let p = (xa[0] as u128) * (ya[0] as u128);
        return Ok(heap::make_bignum(a, neg, &[p as u64, (p >> 64) as u64]));
    }
    if xa.len() <= 2 && ya.len() <= 2 {
        let mut buf = [0u64; 4];
        for (i, &xv) in xa.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &yv) in ya.iter().enumerate() {
                let prod = (xv as u128) * (yv as u128) + (buf[i + j] as u128) + carry;
                buf[i + j] = prod as u64;
                carry = prod >> 64;
            }
            buf[i + ya.len()] = carry as u64;
        }
        return Ok(heap::make_bignum(a, neg, &buf[..xa.len() + ya.len()]));
    }
    if !(may_use(xa.len() + ya.len()) && may_take(xa.len(), ya.len())) {
        return Err(Exc::system_limit());
    }
    #[cfg(target_arch = "wasm32")]
    {
        WasmMagnitude::product(xa, ya).into_term(a, neg)
    }
    #[cfg(not(target_arch = "wasm32"))]
    with_scratch(|s| {
        mul_mag_into(&mut s.r, xa, ya);
        checked_bignum(a, neg, &s.r)
    })
}

/// Whether a product of non-zero magnitudes of `x` and `y` limbs has more than
/// `BIG_ARITY_MAX` limbs whatever their values: it has at least `x + y - 1`.
pub(crate) fn product_exceeds_limit(x: usize, y: usize) -> bool {
    x + y - 1 > BIG_ARITY_MAX
}

/// Whether `x` limbs (the top one non-zero) shifted left by `n` bits have more than
/// `BIG_ARITY_MAX` limbs whatever their values: they have at least `x + n / 64`.
pub(crate) fn shift_exceeds_limit(x: usize, n: u64) -> bool {
    (x as u64).saturating_add(n / 64) > BIG_ARITY_MAX as u64
}

/// `x div y` (or `x rem y` with `rem`) of two integer terms: `None` if either is not an
/// integer, `Some(None)` on division by zero (and where the scope ends, [`may_take`]). Truncating; the remainder has the sign of `x`.
pub fn divrem_terms<A: TermAlloc + ?Sized>(
    a: &mut A,
    x: Eterm,
    y: Eterm,
    rem: bool,
) -> Option<Option<Eterm>> {
    let (xr, yr) = (IntRef::of(x)?, IntRef::of(y)?);
    let (xa, ya) = (xr.mag(), yr.mag());
    if ya.is_empty() {
        return Some(None);
    }
    // A shorter `x` is the remainder as it is.
    let longer = xa.len().saturating_sub(ya.len());
    if (rem || xa.len() >= ya.len()) && !(may_use(4 * xa.len()) && may_take(longer, ya.len())) {
        return Some(None);
    }
    Some(Some(with_scratch(|s| {
        let Scratch { r, q, u, v } = s;
        if rem {
            divrem_mag_into(q, Some(r), u, v, xa, ya);
            heap::make_bignum(a, xr.neg, r)
        } else if let Some(d) = div_small_quotient(u, v, xa, ya) {
            heap::make_bignum(a, xr.neg != yr.neg, &[d])
        } else {
            divrem_mag_into(q, None, u, v, xa, ya);
            heap::make_bignum(a, xr.neg != yr.neg, q)
        }
    })))
}

// ------------------------------------------------------------------------------------------
// Term-level helpers
// ------------------------------------------------------------------------------------------

pub fn cmp_int_terms(a: Eterm, b: Eterm) -> Ordering {
    match (IntRef::of(a), IntRef::of(b)) {
        (Some(x), Some(y)) => cmp_signed((x.neg, x.mag()), (y.neg, y.mag())),
        _ => Ordering::Equal,
    }
}

/// Exact comparison of an integer term with a float.
pub fn cmp_int_float(i: Eterm, f: f64) -> Ordering {
    if f.is_nan() {
        return if f.is_sign_negative() {
            Ordering::Greater
        } else {
            Ordering::Less
        };
    }
    if let Some(v) = i.as_small() {
        if v.unsigned_abs() <= 1 << 53 {
            return (v as f64).partial_cmp(&f).unwrap_or(Ordering::Equal);
        }
    }
    let Some(x) = IntRef::of(i) else {
        return Ordering::Equal;
    };
    let t = Int::from_f64_trunc(f);
    match cmp_signed((x.neg, x.mag()), (t.neg, &t.mag)) {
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
    // Of more than 16 limbs it is at least 2^1024.
    if t.is_bignum() && t.payload().len() > 16 {
        return None;
    }
    Int::from_term(t)?.to_f64()
}

pub fn to_string_radix(t: Eterm, radix: u32) -> String {
    Int::from_term(t)
        .map(|i| i.to_string_radix(radix))
        .unwrap_or_default()
}

/// Builds an integer from `nbits` little-endian bytes (two's complement when `neg`);
/// `None` when it has more than `BIG_ARITY_MAX` limbs, or the scope has no room for it.
pub fn from_twos_complement_le<A: TermAlloc + ?Sized>(
    a: &mut A,
    le: &[u8],
    nbits: u64,
    neg: bool,
) -> Option<Eterm> {
    if le.len() > crate::scope::WIDE_BYTES && !crate::scope::has_room(le.len() + 16) {
        return None;
    }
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
    if neg {
        // 2^nbits less what is there, which is not 0: the others of the bits, and one more.
        let mut carry = true;
        for (i, l) in limbs.iter_mut().enumerate().take(full + usize::from(rem > 0)) {
            let bits = if i == full { (1u64 << rem) - 1 } else { u64::MAX };
            (*l, carry) = (!*l & bits).overflowing_add(u64::from(carry));
        }
    }
    let v = Int { neg, mag: limbs }.norm();
    fits(&v.mag).then(|| v.to_term(a))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `2^a + 2^b + ... + small`, negated when `neg`.
    fn pow2_sum(exps: &[u64], small: u64, neg: bool) -> Int {
        let mut n = Int::from_u128(u128::from(small), false);
        for &e in exps {
            n = n.add(&Int::from_u128(1, false).shl(e));
        }
        if neg {
            n.negated()
        } else {
            n
        }
    }

    /// Expected bits from OTP 29: `<<B:64>> = <<(float(N))/float>>` in `erl` (`badarg` where
    /// `None`). `float/1` rounds the integer once, to nearest, ties to even.
    #[test]
    fn integer_to_float_rounds_once_to_nearest_even() {
        let cases: &[(&str, Int, Option<u64>)] = &[
            // 2^117 + 2^64 + 1: just above half an ulp (2^65), rounds up. Rounding each
            // limb on its own lost the 2^64 + 1 and gave 2^117.
            ("above half", pow2_sum(&[117, 64], 1, false), Some(0x4740000000000001)),
            ("tie, even mantissa", pow2_sum(&[117, 64], 0, false), Some(0x4740000000000000)),
            ("tie, odd mantissa", pow2_sum(&[117, 65, 64], 0, false), Some(0x4740000000000002)),
            ("negative", pow2_sum(&[117, 64], 1, true), Some(0xc740000000000001)),
            ("sticky bit in a far limb", pow2_sum(&[600, 547], 1, false), Some(0x6570000000000001)),
            ("two limbs, tie, even", pow2_sum(&[64, 11], 0, false), Some(0x43f0000000000000)),
            ("two limbs, tie, odd", pow2_sum(&[64, 12, 11], 0, false), Some(0x43f0000000000002)),
            ("carry into the next power", Int::from_u128(1, false).shl(200).sub(&Int::from_i64(1)), Some(0x4c70000000000000)),
            ("largest finite", Int::from_u128(1, false).shl(1024).sub(&Int::from_u128(1, false).shl(971)), Some(0x7fefffffffffffff)),
            ("just below the carry to 2^1024", Int::from_u128(1, false).shl(1024).sub(&Int::from_u128(1, false).shl(970)).sub(&Int::from_i64(1)), Some(0x7fefffffffffffff)),
            ("rounds to 2^1024", Int::from_u128(1, false).shl(1024).sub(&Int::from_u128(1, false).shl(970)), None),
            ("rounds to -2^1024", Int::from_u128(1, false).shl(1024).sub(&Int::from_u128(1, false).shl(970)).negated(), None),
            ("1025 bits", Int::from_u128(1, false).shl(1024), None),
        ];
        for (name, n, bits) in cases {
            assert_eq!(n.to_f64().map(f64::to_bits), *bits, "{name}");
        }
    }

    #[test]
    fn limb_products_match_wide_arithmetic_at_split_boundaries() {
        let split = 1u64 << 32;
        let values = [0, 1, split - 1, split, split + 1, u64::MAX - 1, u64::MAX];
        for a in values {
            for b in values {
                let expected = u128::from(a) * u128::from(b);
                assert_eq!(
                    mul_u64_wide(a, b),
                    (expected as u64, (expected >> 64) as u64)
                );
            }
        }
    }

    #[test]
    fn magnitude_kernels_preserve_carry_and_borrow_through_reused_buffers() {
        for (add, sub, mul) in [
            (
                add_mag_into as fn(&mut Vec<u64>, &[u64], &[u64]),
                sub_mag_into as fn(&mut Vec<u64>, &[u64], &[u64]),
                mul_small_into as fn(&mut Vec<u64>, &[u64], u64),
            ),
            (
                |out, a, b| WasmMagnitude::Add(a, b).write_vec(out),
                |out, a, b| WasmMagnitude::Sub(a, b).write_vec(out),
                |out, a, m| WasmMagnitude::MulSmall(a, m).write_vec(out),
            ),
        ] {
            let mut out = vec![42; 12];
            add(&mut out, &[u64::MAX; 3], &[1]);
            assert_eq!(out, [0, 0, 0, 1]);
            sub(&mut out, &[0, 0, 0, 1], &[1]);
            assert_eq!(out, [u64::MAX; 3]);
            for multiplier in [u64::from(u32::MAX), 1 << 32, u64::MAX] {
                mul(&mut out, &[u64::MAX; 3], multiplier);
                assert_eq!(
                    out,
                    [
                        multiplier.wrapping_neg(),
                        u64::MAX,
                        u64::MAX,
                        multiplier - 1
                    ]
                );
            }
        }
        let mut out = vec![42; 12];
        mul_mag_into(&mut out, &[u64::MAX; 2], &[u64::MAX; 2]);
        assert_eq!(out, [1, 0, u64::MAX - 1, u64::MAX]);
    }

    #[test]
    fn wasm_magnitude_kernels_match_u128() {
        fn reference(
            length: usize,
            mut step: impl FnMut(usize, u64) -> (u64, u64),
        ) -> Vec<u64> {
            let mut out = Vec::with_capacity(length + 1);
            let mut carry = 0;
            for i in 0..length {
                let (limb, next) = step(i, carry);
                out.push(limb);
                carry = next;
            }
            if carry != 0 {
                out.push(carry);
            }
            trim(&mut out);
            out
        }

        fn check(a: &[u64], b: &[u64], out: &mut Vec<u64>, random_multiplier: u64) {
            let (a, b) = if cmp_mag(a, b) == Ordering::Less {
                (b, a)
            } else {
                (a, b)
            };
            let expected = reference(a.len(), |i, carry| {
                let sum = u128::from(a[i])
                    + u128::from(b.get(i).copied().unwrap_or(0))
                    + u128::from(carry);
                (sum as u64, (sum >> 64) as u64)
            });
            WasmMagnitude::Add(b, a).write_vec(out);
            assert_eq!(*out, expected, "add, lengths {}, {}", a.len(), b.len());

            let expected = reference(a.len(), |i, borrow| {
                let difference = (1u128 << 64) + u128::from(a[i])
                    - u128::from(b.get(i).copied().unwrap_or(0))
                    - u128::from(borrow);
                (difference as u64, u64::from(difference >> 64 == 0))
            });
            WasmMagnitude::Sub(a, b).write_vec(out);
            assert_eq!(*out, expected, "sub, lengths {}, {}", a.len(), b.len());

            for m in [
                0,
                1,
                u64::from(u32::MAX),
                1 << 32,
                u64::MAX,
                random_multiplier,
            ] {
                let expected = reference(a.len(), |i, carry| {
                    let product = u128::from(a[i]) * u128::from(m) + u128::from(carry);
                    (product as u64, (product >> 64) as u64)
                });
                WasmMagnitude::MulSmall(a, m).write_vec(out);
                assert_eq!(*out, expected, "mul, length {}, multiplier {m}", a.len());
            }
        }

        let mut seed = 0x29c1_8b03_548d_bdf1u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut out = vec![0xfeed; 64];
        for len in 0..=33 {
            let a: Vec<_> = (0..len).map(|_| next()).collect();
            for other_len in 0..=33 {
                let b: Vec<_> = (0..other_len).map(|_| next()).collect();
                check(&a, &b, &mut out, next());
            }
        }
        for _ in 0..64 {
            let a: Vec<_> = (0..next() % 1024).map(|_| next()).collect();
            let b: Vec<_> = (0..next() % 1024).map(|_| next()).collect();
            check(&a, &b, &mut out, next());
        }

        let zeros = vec![0; 1024];
        let ones = vec![u64::MAX; 1024];
        check(&zeros, &zeros, &mut out, 0);
        check(&ones, &[1], &mut out, 1);
        let mut borrow_chain = zeros;
        borrow_chain.push(1);
        check(&borrow_chain, &[1], &mut out, 1);
        // Carry is generated inside the common prefix, then propagated through it.
        let mut carry_chain = vec![0; 1024];
        carry_chain[0] = 1;
        check(&ones, &carry_chain, &mut out, 1);
    }

    #[test]
    fn wasm_magnitude_commits_only_live_young_heap_words() {
        use crate::process::{Entry, Process, MIN_HEAP_SIZE};

        let mut p = Process::new(
            1,
            Entry::Rust(None),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let top = p.ctx.heap_top();
        let limit = p.ctx.heap_limit();
        let small = WasmMagnitude::Sub(&[7, 1], &[0, 1])
            .into_term(&mut p, false)
            .unwrap();
        assert_eq!(small.as_small(), Some(7));
        assert_eq!(p.ctx.heap_top(), top);
        let minimum = crate::term::MIN_SMALL.unsigned_abs();
        let small = WasmMagnitude::Sub(&[minimum, 1], &[0, 1])
            .into_term(&mut p, true)
            .unwrap();
        assert_eq!(small.as_small(), Some(crate::term::MIN_SMALL));
        assert_eq!(p.ctx.heap_top(), top);

        let boxed = WasmMagnitude::Sub(&[0, 1], &[1])
            .into_term(&mut p, true)
            .unwrap();
        assert_eq!(boxed.boxed_ptr(), top);
        assert_eq!(val(boxed), Int::from_u128(u128::from(u64::MAX), true));
        assert_eq!(p.ctx.heap_top(), top.wrapping_add(2));
        assert_eq!(p.ctx.heap_limit(), limit);

        // Even if the reservation's upper bound cannot fit, the trimmed result can.
        let filler = vec![Eterm::NIL; p.heap_free() - 3];
        heap::make_tuple(&mut p, &filler);
        assert_eq!(p.heap_free(), 2);
        let boxed = WasmMagnitude::Add(&[u64::MAX - 1], &[1])
            .into_term(&mut p, false)
            .unwrap();
        assert_eq!(p.ctx.heap_top(), limit);
        assert_eq!(val(boxed), Int::from_u128(u128::from(u64::MAX), false));

        // A subsequent result goes to overflow and remains valid after collection.
        let overflow = WasmMagnitude::product(&[0, 1], &[0, 1])
            .into_term(&mut p, false)
            .unwrap();
        assert_ne!(overflow.boxed_ptr(), limit);
        assert_eq!(p.ctx.heap_top(), p.ctx.heap_limit());
        p.roots.push(overflow);
        crate::gc::collect(&mut p, 1, true);
        let moved = p.roots[0];
        assert_ne!(moved, overflow);
        assert_eq!(moved.payload(), &[0, 0, 1]);
        assert!(p.heap_free() >= 1);
    }

    fn int(s: &str) -> Int {
        Int::parse(s.as_bytes(), 10).unwrap()
    }

    /// What [`bitop_terms`] has to answer, from whole numbers in two's complement.
    fn bitop(x: &Int, y: &Int, op: u8) -> Int {
        let n = x.mag.len().max(y.mag.len()) + 1;
        let twos = |v: &Int| {
            let mut limbs = v.mag.clone();
            limbs.resize(n, 0);
            if v.neg {
                negate(&mut limbs);
            }
            limbs
        };
        fn negate(limbs: &mut [u64]) {
            let mut carry = true;
            for limb in limbs {
                (*limb, carry) = (!*limb).overflowing_add(u64::from(carry));
            }
        }
        let (a, b) = (twos(x), twos(y));
        let mut mag: Vec<u64> = (0..n)
            .map(|i| match op {
                b'&' => a[i] & b[i],
                b'|' => a[i] | b[i],
                _ => a[i] ^ b[i],
            })
            .collect();
        let neg = mag[n - 1] >> 63 == 1;
        if neg {
            negate(&mut mag);
        }
        Int { neg, mag }.norm()
    }

    #[test]
    fn arithmetic_right_shift_larger_than_the_address_space() {
        let shift = (1u64 << 32) * 64;
        let positive = Int::from_i64(123);
        let negative = Int::from_i64(-123);
        assert!(positive.shr(shift).is_zero());
        assert_eq!(negative.shr(shift).to_string_radix(10), "-1");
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
        assert_eq!(q.mul(&b).add(&r), a);
        assert_eq!(q.to_string_radix(10), "-124999998");
        assert_eq!(r.to_string_radix(10), "850308642085030864208626543209");
        assert_eq!(a.sub(&a), Int::zero());
        assert_eq!(int("-5").shr(1).to_i64(), Some(-3));
        assert_eq!(
            int("1").shl(100).to_string_radix(16),
            "10000000000000000000000000"
        );
        assert_eq!(bitop(&int("-1"), &int("255"), b'&').to_i64(), Some(255));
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

    fn i128_term(f: &mut crate::heap::HeapFrag, v: i128) -> Eterm {
        heap::make_int_i128(f, v)
    }

    fn val(t: Eterm) -> Int {
        Int::from_term(t).expect("integer")
    }

    /// Term-level kernels vs exact `i128` arithmetic, around every small/bignum and limb
    /// boundary (results must also come back normalized: small when they fit).
    #[test]
    fn term_ops_match_i128() {
        let mut f = crate::heap::HeapFrag::new();
        let edges: Vec<i128> = {
            let mut v = vec![0, 1, -1, 2, -2, 3, 10, -10, 255, 1 << 32];
            for b in [
                crate::term::MAX_SMALL as i128,
                crate::term::MIN_SMALL as i128,
                i64::MAX as i128,
                i64::MIN as i128,
                u64::MAX as i128,
                1i128 << 64,
                (1i128 << 100) - 1,
                -(1i128 << 100),
                i128::MAX >> 2,
                i128::MIN >> 2,
            ] {
                v.extend([b - 1, b, b + 1]);
            }
            v
        };
        for &x in &edges {
            for &y in &edges {
                let (tx, ty) = (i128_term(&mut f, x), i128_term(&mut f, y));
                let sum = add_terms(&mut f, tx, ty, false).unwrap();
                assert_eq!(val(sum), Int::from_u128(x.wrapping_add(y).unsigned_abs(), x + y < 0));
                let diff = add_terms(&mut f, tx, ty, true).unwrap();
                assert_eq!(val(diff), Int::from_u128((x - y).unsigned_abs(), x - y < 0));
                if let Some(p) = x.checked_mul(y) {
                    let prod = mul_terms(&mut f, tx, ty).unwrap();
                    assert_eq!(val(prod), Int::from_u128(p.unsigned_abs(), p < 0), "{x} * {y}");
                }
                for t in [sum, diff] {
                    let v = val(t);
                    assert_eq!(t.is_small(), v.to_i64().is_some_and(|i| Eterm::from_small(i).is_some()));
                }
                if y == 0 {
                    assert_eq!(divrem_terms(&mut f, tx, ty, false), Some(None));
                    assert_eq!(divrem_terms(&mut f, tx, ty, true), Some(None));
                } else {
                    let q = divrem_terms(&mut f, tx, ty, false).unwrap().unwrap();
                    let r = divrem_terms(&mut f, tx, ty, true).unwrap().unwrap();
                    assert_eq!(val(q), Int::from_u128((x / y).unsigned_abs(), x / y < 0), "{x} div {y}");
                    assert_eq!(val(r), Int::from_u128((x % y).unsigned_abs(), x % y < 0), "{x} rem {y}");
                }
            }
        }
        assert_eq!(
            add_terms(&mut f, Eterm::NIL, Eterm::small(1), false),
            Err(Exc::badarith())
        );
        assert_eq!(
            mul_terms(&mut f, Eterm::small(1), Eterm::NIL),
            Err(Exc::badarith())
        );
    }

    /// Multi-limb operands (random, with all-ones limbs for carry chains): ring identities
    /// and the division identity on the term-level kernels.
    #[test]
    fn term_ops_big_identities() {
        let mut f = crate::heap::HeapFrag::new();
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut rnd = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for round in 0..400 {
            let big = |rnd: &mut dyn FnMut() -> u64| {
                let n = (rnd() % 12 + 1) as usize;
                let mag: Vec<u64> = (0..n)
                    .map(|_| match rnd() % 4 {
                        0 => u64::MAX,
                        1 => 0,
                        _ => rnd(),
                    })
                    .collect();
                Int { neg: rnd().is_multiple_of(2), mag }.norm()
            };
            let (a, b, c) = (big(&mut rnd), big(&mut rnd), big(&mut rnd));
            let (ta, tb, tc) = (a.to_term(&mut f), b.to_term(&mut f), c.to_term(&mut f));
            let ab = add_terms(&mut f, ta, tb, false).unwrap();
            assert_eq!(val(add_terms(&mut f, ab, tb, true).unwrap()), a, "round {round}");
            let bc = add_terms(&mut f, tb, tc, false).unwrap();
            let lhs = mul_terms(&mut f, ta, bc).unwrap();
            let rhs = {
                let x = mul_terms(&mut f, ta, tb).unwrap();
                let y = mul_terms(&mut f, ta, tc).unwrap();
                add_terms(&mut f, x, y, false).unwrap()
            };
            assert_eq!(val(lhs), val(rhs));
            assert_eq!(val(mul_terms(&mut f, ta, tb).unwrap()), a.mul(&b));
            if !b.is_zero() {
                let q = val(divrem_terms(&mut f, ta, tb, false).unwrap().unwrap());
                let r = val(divrem_terms(&mut f, ta, tb, true).unwrap().unwrap());
                assert_eq!(q.mul(&b).add(&r), a);
                assert_eq!(cmp_mag(&r.mag, &b.mag), Ordering::Less);
                assert!(r.is_zero() || r.neg == a.neg);
                let ab = val(mul_terms(&mut f, ta, tb).unwrap()).to_term(&mut f);
                assert_eq!(val(divrem_terms(&mut f, ab, tb, false).unwrap().unwrap()), a);
            }
        }
    }

    /// The top-bits quotient estimate agrees with Knuth D on near-equal sizes, including
    /// all-ones/power-of-two limbs where the estimate is off by one or two.
    #[test]
    fn small_quotient_division_matches_knuth() {
        let mut seed = 0x2545_F491_4F6C_DD1Du64;
        let mut rnd = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let (mut p, mut t) = (Vec::new(), Vec::new());
        let mut hits = 0;
        for _ in 0..20_000 {
            let n = (rnd() % 8 + 2) as usize;
            let limb = |r: u64, x: u64| match r % 5 {
                0 => u64::MAX,
                1 => 0,
                2 => 1 << (x % 64),
                _ => x,
            };
            let mut b: Vec<u64> = (0..n).map(|_| limb(rnd(), rnd())).collect();
            if *b.last().unwrap() == 0 {
                *b.last_mut().unwrap() = 1 + rnd() % 7;
            }
            // a = b * q + r with a small q and r < b (or a little off either way).
            let q0 = rnd() % 1000;
            let mut a = mul_mag(&b, &[q0]);
            let r: Vec<u64> = (0..n).map(|_| limb(rnd(), rnd())).collect();
            let mut r = r;
            trim(&mut r);
            a = add_mag(&a, &r);
            let (kq, _) = divrem_mag(&a, &b);
            match div_small_quotient(&mut p, &mut t, &a, &b) {
                Some(q) => {
                    hits += 1;
                    assert_eq!(kq, if q == 0 { vec![] } else { vec![q] }, "a={a:?} b={b:?}");
                }
                None => assert!(kq.len() > 1 || bit_len(&a) - bit_len(&b) > 61),
            }
        }
        assert!(hits > 15_000);
    }

    #[test]
    fn float_comparison_exact() {
        let mut f = crate::heap::HeapFrag::new();
        let big = int("9007199254740993").to_term(&mut f); // 2^53 + 1
        assert_eq!(cmp_int_float(big, 9007199254740992.0), Ordering::Greater);
        assert_eq!(cmp_int_float(Eterm::small(3), 3.5), Ordering::Less);
        assert_eq!(cmp_int_float(Eterm::small(-3), -3.0), Ordering::Equal);
    }

    /// Differential verification of the zero-allocation `i128` / 1–2 limb stack fast paths
    /// (`bitop_terms`, `bnot_term`, `mul_terms`, `shift_i128_fast`, `term_to_i128`) against
    /// generic `Int` across all small/64-bit/128-bit/overflow boundary values.
    #[test]
    fn i128_fast_paths_match_generic_int_on_all_boundaries() {
        use crate::term::{MAX_SMALL, MIN_SMALL};
        let mut f = crate::heap::HeapFrag::new();
        let val = |t: Eterm| Int::from_term(t).unwrap();

        let edge_ints: Vec<Int> = vec![
            Int::zero(),
            Int::from_i64(1),
            Int::from_i64(-1),
            Int::from_i64(MIN_SMALL),
            Int::from_i64(MAX_SMALL),
            Int::from_i64(MIN_SMALL - 1),
            Int::from_i64(MAX_SMALL + 1),
            Int::from_i64(i64::MIN),
            Int::from_i64(i64::MAX),
            Int::from_u128(u64::MAX as u128, false),
            Int::from_u128(u64::MAX as u128, true),
            Int::from_u128(1u128 << 64, false),
            Int::from_u128(1u128 << 64, true),
            Int::from_u128((1u128 << 64) + 1, false),
            Int::from_u128((1u128 << 64) + 1, true),
            Int::from_u128(0x0000_0100_0000_01b3, false), // FNV-1a 64-bit prime
            Int::from_u128(0xcbf2_9ce4_8422_2325, false), // FNV-1a 64-bit offset basis
            Int::from_u128(1u128 << 120, false),
            Int::from_u128(1u128 << 120, true),
            Int::from_u128(i128::MAX as u128, false),
            Int::from_u128((i128::MAX - 1) as u128, false),
            Int::from_u128(1u128 << 127, true),  // i128::MIN
            Int::from_u128((1u128 << 127) - 1, true), // i128::MIN + 1
            // Overflow i128 boundaries (must fall back cleanly to generic Int):
            Int::from_u128(1u128 << 127, false),
            Int::from_u128((1u128 << 127) + 1, false),
            Int::from_u128((1u128 << 127) + 1, true),
            Int::from_u128(u128::MAX, false),
            Int::from_u128(u128::MAX, true),
            Int { neg: false, mag: vec![0, 0, 1] }, // +2^128
            Int { neg: true, mag: vec![0, 0, 1] },  // -2^128
            Int { neg: false, mag: vec![u64::MAX, u64::MAX, 1] },
            Int { neg: true, mag: vec![u64::MAX, u64::MAX, 1] },
            Int { neg: false, mag: vec![1, 0, 0, 1] }, // 4 limbs
            Int { neg: true, mag: vec![1, 0, 0, 1] },
        ];

        let terms: Vec<Eterm> = edge_ints.iter().map(|i| i.to_term(&mut f)).collect();

        // 1. Verify term_to_i128 exactness and boundary cutoffs.
        for (i, &t) in edge_ints.iter().zip(terms.iter()) {
            match term_to_i128(t) {
                Some(v) => assert_eq!(val(heap::make_int_i128(&mut f, v)), *i),
                None => {
                    // Must genuinely be outside [i128::MIN, i128::MAX].
                    let lo = Int::from_u128(1u128 << 127, true);
                    let hi = Int::from_u128(i128::MAX as u128, false);
                    assert!(
                        i.cmp_int(&lo) == Ordering::Less || i.cmp_int(&hi) == Ordering::Greater,
                        "unexpected None from term_to_i128 for {i:?}"
                    );
                }
            }
        }
        assert_eq!(term_to_i128(Eterm::NIL), None);

        // 2. Exhaustive pairwise bitop_terms (&, |, ^) and mul_terms vs generic Int.
        for (ia, &ta) in edge_ints.iter().zip(terms.iter()) {
            assert_eq!(
                val(bnot_term(&mut f, ta).unwrap()),
                ia.clone().negated().sub(&Int::from_i64(1)),
                "bnot mismatch for {ia:?}"
            );
            for (ib, &tb) in edge_ints.iter().zip(terms.iter()) {
                for op in *b"&|^" {
                    assert_eq!(
                        val(bitop_terms(&mut f, ta, tb, op).unwrap()),
                        bitop(ia, ib, op),
                        "bitop({}) mismatch for {ia:?} and {ib:?}",
                        op as char
                    );
                }
                assert_eq!(
                    val(mul_terms(&mut f, ta, tb).unwrap()),
                    ia.mul(ib),
                    "mul mismatch for {ia:?} and {ib:?}"
                );
            }
        }

        // 3. Exhaustive bsl / bsr shifts across small, 64-bit, 127-bit, 128-bit boundaries.
        let shifts: &[i64] = &[
            0, 1, 2, 7, 58, 59, 60, 63, 64, 65, 126, 127, 128, 129, 200,
            -1, -2, -7, -58, -59, -60, -63, -64, -65, -126, -127, -128, -129, -200,
        ];
        for (ia, &ta) in edge_ints.iter().zip(terms.iter()) {
            for &s in shifts {
                let ts = Eterm::small(s);
                let got_bsl = val(crate::bif::bsl(&mut f, ta, ts).unwrap());
                let exp_bsl = if s >= 0 { ia.shl(s as u64) } else { ia.shr(s.unsigned_abs()) };
                assert_eq!(got_bsl, exp_bsl, "bsl({ia:?}, {s}) mismatch");

                let got_bsr = val(crate::bif::bsr(&mut f, ta, ts).unwrap());
                let exp_bsr = if s >= 0 { ia.shr(s as u64) } else { ia.shl(s.unsigned_abs()) };
                assert_eq!(got_bsr, exp_bsr, "bsr({ia:?}, {s}) mismatch");
            }
        }

        // 4. Non-integer rejection.
        assert_eq!(
            bitop_terms(&mut f, Eterm::NIL, Eterm::small(1), b'&'),
            Err(Exc::badarith())
        );
        assert_eq!(
            bitop_terms(&mut f, Eterm::small(1), Eterm::NIL, b'^'),
            Err(Exc::badarith())
        );
        assert_eq!(bnot_term(&mut f, Eterm::NIL), Err(Exc::badarith()));
        assert_eq!(
            mul_terms(&mut f, Eterm::NIL, Eterm::small(2)),
            Err(Exc::badarith())
        );
    }

    /// No integer has more than `BIG_ARITY_MAX` limbs: every operation whose result would
    /// need more is `system_limit` (a binary's integer is `None`), whether rejected before it
    /// computes or after, and a result of exactly `BIG_ARITY_MAX` limbs is built.
    #[test]
    fn results_past_big_arity_max_are_system_limit() {
        use crate::process::{Entry, Process};

        let limit = Err(Exc::system_limit());
        let limbs = |r: BifResult| r.map(|t| Int::from_term(t).unwrap().mag.len());
        let mut f = crate::heap::HeapFrag::new();
        let max = Int {
            neg: false,
            mag: vec![u64::MAX; BIG_ARITY_MAX],
        };
        let (tmax, tneg) = (max.to_term(&mut f), max.clone().negated().to_term(&mut f));
        let one = Eterm::small(1);
        assert_eq!(add_terms(&mut f, tmax, one, false), limit);
        assert_eq!(add_terms(&mut f, tneg, one, true), limit);
        assert_eq!(limbs(add_terms(&mut f, tmax, one, true)), Ok(BIG_ARITY_MAX));
        assert_eq!(limbs(add_terms(&mut f, tmax, tneg, false)), Ok(0));
        assert_eq!(mul_terms(&mut f, tmax, Eterm::small(2)), limit);
        assert_eq!(mul_terms(&mut f, tmax, tmax), limit);
        // 32768 limbs each: not rejected before multiplying, the product has 65536.
        let half = Int::from_i64(1).shl(64 * BIG_ARITY_MAX as u64 / 2);
        let th = half.to_term(&mut f);
        assert_eq!(mul_terms(&mut f, th, th), limit);
        let th1 = half.shr(1).to_term(&mut f);
        assert_eq!(limbs(mul_terms(&mut f, th, th1)), Ok(BIG_ARITY_MAX));
        assert_eq!(bnot_term(&mut f, tmax), limit);
        assert_eq!(limbs(bnot_term(&mut f, tneg)), Ok(BIG_ARITY_MAX));
        assert_eq!(bitop_terms(&mut f, tmax, Eterm::small(-1), b'^'), limit);
        assert_eq!(bitop_terms(&mut f, tneg, Eterm::small(-2), b'&'), limit);
        assert_eq!(
            limbs(bitop_terms(&mut f, tneg, tneg, b'&')),
            Ok(BIG_ARITY_MAX)
        );
        let bits = 64 * BIG_ARITY_MAX as i64;
        assert_eq!(crate::bif::bsl(&mut f, one, Eterm::small(bits)), limit);
        assert_eq!(crate::bif::bsr(&mut f, one, Eterm::small(-bits)), limit);
        assert_eq!(
            limbs(crate::bif::bsl(&mut f, one, Eterm::small(bits - 1))),
            Ok(BIG_ARITY_MAX)
        );
        assert_eq!(
            crate::bif::bsl(&mut f, Eterm::small(0), Eterm::small(1 << 40)),
            Ok(Eterm::small(0))
        );

        // A binary's integer: 65535 limbs and a byte.
        let mut le = vec![0u8; 8 * BIG_ARITY_MAX + 1];
        le[8 * BIG_ARITY_MAX] = 1;
        let n = le.len() as u64 * 8;
        assert_eq!(from_twos_complement_le(&mut f, &le, n, false), None);
        le[8 * BIG_ARITY_MAX] = 0;
        le[0] = 5;
        assert_eq!(
            from_twos_complement_le(&mut f, &le, n, false),
            Some(Eterm::small(5))
        );
        // All ones, signed: -1.
        let ones = vec![0xff; 8 * BIG_ARITY_MAX + 1];
        assert_eq!(
            from_twos_complement_le(&mut f, &ones, n, true),
            Some(Eterm::small(-1))
        );

        // What is there less a power of two, for every length of a few words.
        for bits in 1..200u64 {
            for fill in [0, 0xA5, 0xFF] {
                let mut le = vec![fill; bits.div_ceil(8) as usize + 1];
                let top = bits - 1;
                le[(top / 8) as usize] |= 1 << (top % 8);
                let there = from_twos_complement_le(&mut f, &le, bits, false).and_then(Int::from_term).unwrap();
                let less = there.sub(&Int::from_i64(1).shl(bits));
                let told = from_twos_complement_le(&mut f, &le, bits, true).and_then(Int::from_term);
                assert_eq!(told, Some(less), "{bits} bits of {fill:x}");
            }
        }

        // Text: leading zeros do not count; a bad digit is `badarg` below OTP's text size
        // limits and `system_limit` above them.
        let digits = 16 * BIG_ARITY_MAX;
        let over = format!("1{}", "0".repeat(digits));
        assert_eq!(Int::parse(over.as_bytes(), 16), limit.map(|_| Int::zero()));
        assert_eq!(
            Int::parse(format!("-{over}").as_bytes(), 16),
            limit.map(|_| Int::zero())
        );
        assert_eq!(Int::parse(format!("{over}x").as_bytes(), 16), Err(Exc::badarg()));
        assert_eq!(
            Int::parse(format!("{}1", "0".repeat(digits)).as_bytes(), 16),
            Ok(Int::from_i64(1))
        );
        let garbage = |n: usize| format!("1{}", "x".repeat(n - 1));
        assert_eq!(Int::parse(garbage(1_262_612).as_bytes(), 10), limit.map(|_| Int::zero()));
        assert_eq!(Int::parse(garbage(1_262_611).as_bytes(), 10), Err(Exc::badarg()));
        assert_eq!(Int::parse(garbage(1_262_612).as_bytes(), 9), Err(Exc::badarg()));
        assert_eq!(Int::parse(garbage(4_194_305).as_bytes(), 2), limit.map(|_| Int::zero()));
        assert_eq!(Int::parse(&[b'1', 0xff, 0xfe], 10), Err(Exc::badarg()));
        assert!(!digits_exceed_limit(digits as u64, 16));
        assert!(digits_exceed_limit(digits as u64 + 1, 16));
        assert!(!digits_exceed_limit(4_194_240, 2));
        assert!(digits_exceed_limit(4_194_241, 2));
        // Decimal: 10^1262593 - 1 < 2^4194240 <= 10^1262593.
        assert!(!digits_exceed_limit(1_262_593, 10));
        assert!(digits_exceed_limit(1_262_594, 10));
        // Groups of digits, a partial one first.
        let computed = Int::parse("f".repeat(16 * 40 + 3).as_bytes(), 16).unwrap();
        assert_eq!(computed.mag[..40], [u64::MAX; 40]);
        assert_eq!(computed.mag[40..], [0xfff]);
        assert_eq!(
            Int::parse(b"-0000123456789012345678901234567890", 10),
            Ok(Int {
                neg: true,
                mag: vec![0xc373_e0ee_4e3f_0ad2, 0x1_8ee9_0ff6]
            }
            .norm())
        );

        // The Wasm kernels writing in place leave the heap as it was when the sum is too big.
        let mut p = Process::new(
            1,
            Entry::Rust(None),
            4 * BIG_ARITY_MAX,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let top = p.ctx.heap_top();
        assert_eq!(
            WasmMagnitude::Add(&max.mag, &[1]).into_term(&mut p, false),
            limit
        );
        assert_eq!(p.ctx.heap_top(), top);
        let product = WasmMagnitude::Mul(&half.mag, &half.mag).into_term(&mut p, true);
        assert_eq!(product, limit);
        assert_eq!(p.ctx.heap_top(), top);
        assert_eq!(
            limbs(WasmMagnitude::Sub(&max.mag, &[1]).into_term(&mut p, false)),
            Ok(BIG_ARITY_MAX)
        );
    }

    /// The resumable paths (`erlang:'*'/2`, `bsl`, `bsr`) end in `system_limit` past
    /// `BIG_ARITY_MAX` limbs, rejected before computing or after (`list_to_integer` is in the
    /// `big_limit` e2e fixture).
    #[test]
    fn resumable_results_past_big_arity_max_are_system_limit() {
        use crate::process::{Entry, Process, MIN_HEAP_SIZE};

        let mut p = Process::new(
            1,
            Entry::Rust(None),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let run = |p: &mut Process, mut step: Box<dyn FnMut(&mut Process) -> BifResult>| loop {
            p.ctx.reds_left.set(abi::CONTEXT_REDS);
            match step(p) {
                Err(e) if e.is_trap() => continue,
                r => return r.map(|t| Int::from_term(t).unwrap().mag.len()),
            }
        };
        let max = Int {
            neg: false,
            mag: vec![u64::MAX; BIG_ARITY_MAX],
        }
        .to_term(&mut p);
        let half = Int::from_i64(1)
            .shl(64 * BIG_ARITY_MAX as u64 / 2)
            .to_term(&mut p);
        let limit = Err(Exc::system_limit());
        assert_eq!(
            run(
                &mut p,
                Box::new(move |p| arithmetic(p, max, Eterm::small(3), Operation::Mul))
            ),
            limit
        );
        assert_eq!(
            run(
                &mut p,
                Box::new(move |p| arithmetic(p, half, half, Operation::Mul))
            ),
            limit
        );
        assert_eq!(
            run(
                &mut p,
                Box::new(move |p| arithmetic(p, max, Eterm::small(-1), Operation::ShiftRight))
            ),
            limit
        );
        let w = 64 * BIG_ARITY_MAX as i64;
        assert_eq!(
            run(
                &mut p,
                Box::new(move |p| arithmetic(
                    p,
                    Eterm::small(3),
                    Eterm::small(w - 2),
                    Operation::ShiftLeft
                ))
            ),
            Ok(BIG_ARITY_MAX)
        );
        assert_eq!(
            run(
                &mut p,
                Box::new(move |p| arithmetic(
                    p,
                    Eterm::small(3),
                    Eterm::small(w - 1),
                    Operation::ShiftLeft
                ))
            ),
            limit
        );
    }
}
